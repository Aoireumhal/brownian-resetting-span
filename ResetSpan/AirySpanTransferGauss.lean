import ResetSpan.SincGaussian
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

noncomputable section
open Polynomial Set Filter Finset
open scoped Topology Asymptotics
namespace ResetSpan.Quadrature
open HardEdge

/-- Logarithmic padding of the ordinary Gauss rule. -/
def airyPadding (m : ℕ) : ℕ := Nat.log 2 (m^2)+1

theorem airy_padding_log_bound {m : ℕ} (hm : 3≤m) :
    (airyPadding m:ℝ)≤(1+2/Real.log 2)*Real.log (m:ℝ) := by
  let j := Nat.log 2 (m^2)
  have hp : (0:ℝ)<m := by exact_mod_cast (by omega : 0<m)
  have hl : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have he : (2:ℝ)^j≤(m:ℝ)^2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero 2 (by omega : m≠0))
  have hlog : (j:ℝ)*Real.log 2≤2*Real.log (m:ℝ) := by
    have hh := Real.log_le_log (by positivity : 0<(2:ℝ)^j) he
    rwa [Real.log_pow,Real.log_pow,Nat.cast_ofNat] at hh
  have hl1 : 1≤Real.log (m:ℝ) :=
    (Real.le_log_iff_exp_le hp).mpr (Real.exp_one_lt_three.le.trans (by exact_mod_cast hm))
  have hj : (j:ℝ)≤(2/Real.log 2)*Real.log (m:ℝ) := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hl).mpr hlog
  change ((j+1:ℕ):ℝ)≤_
  push_cast
  linarith only [hj,hl1]

theorem airy_padding_eventually_small : ∀ᶠ m : ℕ in atTop, 24*airyPadding m+1≤m := by
  let A := (25:ℝ)*(1+2/Real.log 2)
  have ht := (isLittleO_log_rpow_atTop (r:=1) zero_lt_one).tendsto_div_nhds_zero
  simp only [Real.rpow_one] at ht
  have h := (ht.comp tendsto_natCast_atTop_atTop).const_mul A
  simp only [mul_zero] at h
  filter_upwards [h.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1)),
    eventually_ge_atTop (3:ℕ)] with m hlim hm
  have hm' : (0:ℝ)<m := by exact_mod_cast (by omega : 0<m)
  have hLog : A*Real.log (m:ℝ)/(m:ℝ)<1 := by simpa only [Function.comp_apply,mul_div_assoc] using hlim
  have hb := mul_le_mul_of_nonneg_left (airy_padding_log_bound hm) (by norm_num : (0:ℝ)≤25)
  have hz : 25*(airyPadding m:ℝ)≤(m:ℝ) :=
    hb.trans (by simpa only [A,mul_assoc] using ((div_lt_one hm').mp hLog).le)
  have hz' : 25*airyPadding m≤m := by exact_mod_cast hz
  have hp : 0<airyPadding m := by unfold airyPadding; omega
  omega

theorem airy_padding_factorial {m : ℕ} (hm : 0<m) :
    2*(3:ℝ)^airyPadding m/((airyPadding m+1).factorial:ℝ)
      ≤ 2*Real.exp 6/(m:ℝ)^2 := by
  let K := airyPadding m
  have hK : (m:ℝ)^2≤(2:ℝ)^K := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1<(2:ℕ)) (m^2)).le
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  have hf : (K.factorial:ℝ)≤((K+1).factorial:ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ K)
  have hs : (6:ℝ)^K/(K.factorial:ℝ) ≤ Real.exp 6 :=
    Real.pow_div_factorial_le_exp 6 (by norm_num) K
  change 2*(3:ℝ)^K/((K+1).factorial:ℝ)≤_
  calc
    _ ≤ 2*(3:ℝ)^K/(K.factorial:ℝ) := div_le_div_of_nonneg_left (by positivity) (by positivity) hf
    _ = (2*((6:ℝ)^K/(K.factorial:ℝ)))/(2:ℝ)^K := by
      rw [show (6:ℝ)^K=(2:ℝ)^K*3^K by rw [←mul_pow]; norm_num]
      field_simp
    _ ≤ 2*Real.exp 6/(2:ℝ)^K :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hK

/-- The Gaussian sinc restriction has (O(m^{-2})) relative error with only
(O(log m)) additional degrees. The bound is uniform in the frequencies
used in the physical construction. -/
theorem eventual_sinc_gauss_quantitative :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ m : ℕ in atTop,
      ∃ (s : Finset ℝ) (w : ℝ → ℝ),
        (∀ x∈s, 0<w x ∧ 0<x ∧ smallestLaguerreZero (m+airyPadding m) ≤ x ∧
          x ≤ largestLaguerreZero (m+airyPadding m)) ∧
        (∀ F : ℝ[X], F.natDegree<2*m → gammaMoment 1 F = ∑ x∈s,w x*F.eval x) ∧
        ∀ ν : ℝ, 0<ν → ν≤(18/25)/(m:ℝ) →
          (∀ x∈s,c≤Real.sinc (ν*x)) ∧ ∀ F : ℝ[X], F.natDegree<2*m →
          (∀ y : ℝ,0<y→0≤F.eval y) →
          |sincMoment ν F-∑ x∈s,w x*Real.sinc (ν*x)*F.eval x|≤
            (2*Real.exp 6/(m:ℝ)^2)*gammaMoment 1 F := by
  obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn (s:=Icc (0:ℝ) 3)
    (nonempty_Icc.mpr (by norm_num)) Real.continuous_sinc.continuousOn
  refine ⟨Real.sinc v, Real.sinc_pos (by rw [abs_of_nonneg hv.1]; exact hv.2.trans_lt Real.pi_gt_three),?_⟩
  have hshift : Tendsto (fun m : ℕ => m+airyPadding m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_right _ _) tendsto_id
  have hsmall := hshift.eventually eventually_smallestLaguerreZero_spec
  filter_upwards [airy_padding_eventually_small,hsmall] with m hm hsmin
  let K := airyPadding m
  have hm0 : 0<m := by omega
  have hn : 0<m+K := by omega
  obtain ⟨s,w,_,hsw,hroots,hex⟩ := gammaMoment_one_gauss hn
  let U := 4*((m+K:ℕ):ℝ)
  have hu : largestLaguerreZero (m+K) ≤ U := by
    obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    dsimp [U]; rw [he,Nat.cast_succ]
    exact (largestLaguerreZero_spec n).2.2.1.le
  have hsup (x : ℝ) (hx : x∈s) := (largestLaguerreZero_isGreatest (m+K) hn).2 ((hroots x).mp hx)
  have hW (x : ℝ) (hx : x∈s) : 0≤w x ∧ 0<x ∧ x≤U :=
    ⟨(hsw x hx).2.le,(hsw x hx).1,(hsup x hx).trans hu⟩
  refine ⟨s,w,fun x hx => ⟨(hsw x hx).2,(hsw x hx).1,
    hsmin.2 ⟨(hsw x hx).1,(hroots x).mp hx⟩,hsup x hx⟩,fun F hF => hex F (by omega),?_⟩
  intro ν hν hmax
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm0
  have hprod : ν*U≤3 := by
    apply le_trans (mul_le_mul_of_nonneg_right hmax (by dsimp [U]; positivity))
    dsimp [U]
    push_cast
    field_simp
    have h' : (24:ℝ)*K+1≤m := by exact_mod_cast hm
    linarith
  refine ⟨fun x hx => hmin ⟨(mul_pos hν (hsw x hx).1).le,
    (mul_le_mul_of_nonneg_left ((hsup x hx).trans hu) hν.le).trans hprod⟩,?_⟩
  intro F hF hpos
  have hG : 0≤gammaMoment 1 F := by
    rw [hex F (by omega)]
    exact sum_nonneg fun x hx => mul_nonneg (hsw x hx).2.le (hpos x (hsw x hx).1)
  apply (abs_sinc_gauss_error (K:=K) hν hW hex F (by omega) hpos).trans
  apply mul_le_mul_of_nonneg_right _ hG
  have hB : (ν*U)^K ≤ (3:ℝ)^K := pow_le_pow_left₀
    (mul_nonneg hν.le (by dsimp [U]; positivity)) hprod K
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num))
    (by positivity)).trans (airy_padding_factorial hm0)




/-- Rescale the verified (O(1/n)) error for the hard-edge root. -/
theorem eventual_ordinary_hard_error :
    ∃ kL : ℝ,0≤kL ∧ ∀ᶠ n : ℕ in atTop,
      |smallestLaguerreZero n-(firstBesselJ1Zero^2/4)/(n:ℝ)|≤kL/(n:ℝ)^2 := by
  let K : ℝ := 20*(∑' k : ℕ, (16:ℝ)^k/k.factorial)
  have hK : 0≤K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [scaledLaguerreFirstZero_error,eventually_gt_atTop (0:ℕ)] with n h hn
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  change |scaledLaguerreFirstZero n-firstBesselJ1Zero^2/4|≤K/(n:ℝ) at h
  rw [smallestLaguerreZero,←sub_div,abs_div,abs_of_pos hp]
  exact (div_le_div_of_nonneg_right h hp.le).trans_eq (by rw [div_div,pow_two])

end ResetSpan.Quadrature
