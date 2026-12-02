import ResetSpan.SharpLowerAsymptotic

/-! Quantitative Rayleigh estimates at the two ends of a physical contact. -/

noncomputable section
open Polynomial Filter Set
open scoped Topology
namespace ResetSpan.Quadrature

/-- Centering at the unsigned mean removes the constant part of the sinc factor.
The remaining covariance is bounded by the frequency times the unsigned variance. -/
theorem sinc_centered_covariance {ν ξ : ℝ} (hν : 0 ≤ ν) (P : ℝ[X])
    (hm : gammaMoment 1 (X*P^2) = ξ*gammaMoment 1 (P^2))
    (hv : gammaMoment 1 ((X-C ξ)^2*P^2) = ξ*gammaMoment 1 (P^2)) :
    |sincMoment ν (X*P^2) - ξ*sincMoment ν (P^2)| ≤ ν*ξ*gammaMoment 1 (P^2) := by
  let Q := X*P^2 - ξ • P^2
  let V := (X-C ξ)^2*P^2
  let c := Real.sinc (ν*ξ)
  have hc : gammaMoment 1 Q = 0 := by simp [Q,hm]
  have hb (x : ℝ) : |(Real.sinc (ν*x)-c)*Q.eval x| ≤ ν*V.eval x := by
    have h := abs_sinc_sub_le (ν*x) (ν*ξ)
    rw [← mul_sub,abs_mul,abs_of_nonneg hν] at h
    have hq : Q.eval x = (x-ξ)*(P.eval x)^2 := by simp [Q]; ring
    rw [abs_mul _ (Q.eval x),hq,abs_mul (x-ξ) ((P.eval x)^2),abs_of_nonneg (sq_nonneg (P.eval x))]
    calc
      _ ≤ (ν*|x-ξ|) * (|x-ξ| *(P.eval x)^2) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = ν*V.eval x := by simp [V]; rw [show ν*|x-ξ| *(|x-ξ| *P.eval x^2) = ν*|x-ξ| ^2*P.eval x^2 by ring,sq_abs]; ring
  have hi := sinc_integral_le ν Q (c • Q + ν • V) (by
    intro x _; simp only [eval_add,eval_smul,smul_eq_mul]; nlinarith only [(abs_le.mp (hb x)).2])
  have lo := le_sinc_integral ν Q (c • Q - ν • V) (by
    intro x _; simp only [eval_sub,eval_smul,smul_eq_mul]; nlinarith only [(abs_le.mp (hb x)).1])
  simp only [map_add,map_sub,map_smul,smul_eq_mul,hc,mul_zero,zero_add,zero_sub,
    show gammaMoment 1 V = _ from hv] at lo hi
  rw [show sincMoment ν (X*P^2) - ξ*sincMoment ν (P^2) = sincMoment ν Q from
    (sinc_sub_smul ν ξ _ _).symm]
  exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩

end ResetSpan.Quadrature

namespace ResetSpan
open Quadrature

/-- For any ordinary Laguerre zero with positive weighted square norm, the
physical interval meets its relative frequency-size neighborhood. -/
theorem contact_root_relative_bounds {u l b ξ δ : ℝ} {n : ℕ}
    (hr : ContactRayleighBounds u l b n) (hn : 0<n) (hξ : 0<ξ)
    (hz : (HardEdge.laguerrePolyOne n).IsRoot ξ) (hδ : 0<δ)
    (hs : δ ≤ Real.sinc (contactFrequency u * ξ) - contactFrequency u*Real.sqrt ξ) :
    l ≤ (1+contactFrequency u/δ)*ξ ∧ (1-contactFrequency u/δ)*ξ ≤ b := by
  obtain ⟨hu, _, hr⟩ := hr
  obtain ⟨P,hp,hd,hm,hv,_⟩ := HardEdge.laguerrePolyOne_mean_variance hn hz
  obtain ⟨hpos,hlo,hhi⟩ := hr P hp (by omega)
  let ν := contactFrequency u
  let G := gammaMoment 1 (P^2)
  let S := sincMoment ν (P^2)
  let T := sincMoment ν (X*P^2)
  have hG : 0<G := gamma_square_pos 1 P hp
  have hν : 0≤ν := (contactFrequency_pos hu).le
  have hms : gammaMoment 1 (X*P^2) = ξ*G := by rw [gamma_shift]; exact hm
  have hc : |T-ξ*S| ≤ ν*ξ*G := sinc_centered_covariance hν P hms hv
  have hdens := (abs_le.mp (sinc_concentration hν hξ P hv).1).1
  have hS : δ*G ≤ S := by
    have := mul_le_mul_of_nonneg_right hs hG.le
    dsimp [ν,G,S] at *
    linarith only [this,hdens]
  have hSp : 0<S := (mul_pos hδ hG).trans_le hS
  have he : contactMoment hu (X*P^2) / contactMoment hu (P^2) = T/S := by
    rw [contactMoment_eq_sinc hu, contactMoment_eq_sinc hu]; exact mul_div_mul_left _ _ (inv_ne_zero hu.ne')
  rw [he] at hlo hhi
  have he' : ν*ξ*G ≤ (ν/δ)*ξ*S := by
    calc
      _ = (ν/δ)*ξ*(δ*G) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hS (by positivity)
  constructor
  · exact hlo.trans ((div_le_iff₀ hSp).2 (by nlinarith only [(abs_le.mp hc).2,he']))
  · exact ((le_div_iff₀ hSp).2 (by nlinarith only [(abs_le.mp hc).1,he'])).trans hhi

/-- A single positive constant works for every root and every physical interval
of sufficiently large degree whose frequency has the normalization margin. -/
theorem eventual_contact_root_relative_bounds :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop, ∀ u l b : ℝ,
      ContactRayleighBounds u l b n → (n:ℝ)*contactFrequency u ≤ 18/25 →
      ∀ ξ : ℝ, 0<ξ → (HardEdge.laguerrePolyOne n).IsRoot ξ →
        l ≤ (1+K/n)*ξ ∧ (1-K/n)*ξ ≤ b := by
  obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn (s:=Icc (0:ℝ) 3)
    (nonempty_Icc.mpr (by norm_num)) Real.continuous_sinc.continuousOn
  let δ := Real.sinc v / 2
  have hδ : 0<δ := div_pos (Real.sinc_pos (by rw [abs_of_nonneg hv.1]; exact hv.2.trans_lt Real.pi_gt_three)) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (4/δ^2)
  refine ⟨δ⁻¹,inv_pos.mpr hδ,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n hn hn' u l b hr hfreq ξ hξ hz
  have hnpos : (0:ℝ)<n := by exact_mod_cast hn'
  let ν := contactFrequency u
  have hν' : 0<ν := contactFrequency_pos hr.choose
  have hrmax := (HardEdge.largestLaguerreZero_isGreatest n hn').2 hz
  have hξmax : ξ ≤ 4*(n:ℝ) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
    simpa only [Nat.cast_succ] using hrmax.trans (HardEdge.largestLaguerreZero_spec k).2.2.1.le
  have harg : ν*ξ ∈ Icc (0:ℝ) 3 := ⟨by positivity,by
    have := mul_le_mul_of_nonneg_left hξmax hν'.le
    dsimp [ν] at *
    linarith only [this,hfreq]⟩
  have hdn : 4≤δ^2*(n:ℝ) := by
    have hnR : (N:ℝ)≤n := by exact_mod_cast hn
    have := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp (hN.trans_le hnR)
    linarith only [this]
  have hνn : ν*(n:ℝ)≤1 := by dsimp [ν]; linarith only [hfreq]
  have hν4 : 4*ν≤δ^2 := by
    apply le_of_mul_le_mul_right _ hnpos
    nlinarith only [hdn,hνn]
  have hsmall : ν*Real.sqrt ξ ≤ δ := by
    have H := mul_le_mul_of_nonneg_left (show ν*ξ≤4 by linarith only [harg.2]) hν'.le
    have he : (ν*Real.sqrt ξ)^2=ν^2*ξ := by rw [mul_pow,Real.sq_sqrt hξ.le]
    apply le_of_sq_le_sq _ hδ.le
    nlinarith only [he,H,hν4]
  have hsinc := hmin harg
  have h := contact_root_relative_bounds hr hn' hξ hz hδ (by
    change δ ≤ Real.sinc (ν*ξ)-ν*Real.sqrt ξ
    change Real.sinc v ≤ Real.sinc (ν*ξ) at hsinc
    dsimp [δ] at *; linarith only [hsmall,hsinc])
  have hc : ν/δ ≤ δ⁻¹/(n:ℝ) := by
    rw [div_le_div_iff₀ hδ hnpos,inv_mul_cancel₀ hδ.ne']; exact hνn
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (by linarith only [hc] : 1+ν/δ≤1+δ⁻¹/(n:ℝ)) hξ.le),
    (mul_le_mul_of_nonneg_right (by linarith only [hc] : 1-δ⁻¹/(n:ℝ)≤1-ν/δ) hξ.le).trans h.2⟩

end ResetSpan
