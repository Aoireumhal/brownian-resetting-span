import ResetSpan.Sampling
import ResetSpan.Wave
import ResetSpan.GaussPack
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
open Set MeasureTheory Polynomial
namespace ResetSpan.Quadrature

def waveDensity (C τ : ℝ) (p : ℝ[X]) (x : ℝ) :=
  Real.exp (-x)*wave C τ x*p.eval x

private theorem wave_cont (C τ : ℝ) (p : ℝ[X]) : Continuous (waveDensity C τ p) := by
  unfold waveDensity wave
  fun_prop

theorem wave_integrable {C τ : ℝ} (hc : 1≤C) (ht : 0<τ) (p : ℝ[X]) :
    IntegrableOn (waveDensity C τ p) (Ioi 0) := by
  apply (gamma_integrable 1 p).norm.mono' (wave_cont C τ p).aestronglyMeasurable
  filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with x hx
  change 0 < x at hx
  change ‖waveDensity C τ p x‖ ≤ ‖gammaDensity 1 p x‖
  simp only [waveDensity,gammaDensity,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),pow_one,abs_of_pos hx]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (wave_abs_le hc ht hx.le) (Real.exp_pos _).le) (abs_nonneg _)

/-- Signed sine moments with the exponentially small distant reset atom removed. -/
def moment {C τ : ℝ} (hc : 1≤C) (ht : 0<τ) (p₀ b : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := (∫ x in Ioi 0, waveDensity C τ p x) - p₀*b^2*Real.exp (-b)*p.eval b
  map_add' p q := by
    have he : waveDensity C τ (p+q) = waveDensity C τ p+waveDensity C τ q := by
      funext x; simp only [waveDensity,Pi.add_apply,eval_add,mul_add]
    simp only [he,Pi.add_apply]
    rw [integral_add (wave_integrable hc ht p) (wave_integrable hc ht q),eval_add]
    ring
  map_smul' c p := by
    have he (x) : waveDensity C τ (c • p) x=c*waveDensity C τ p x := by
      simp [waveDensity,smul_eq_C_mul]; ring
    simp_rw [he]
    simp only [integral_const_mul,smul_eq_C_mul,eval_mul,eval_C,RingHom.id_apply,smul_eq_mul]
    ring

theorem split_half {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) {L : ℝ} (hL : 0≤L) :
    (∫ x in Ioi 0, f x)=(∫ x in Ioo 0 L, f x)+(∫ x in Ioi L, f x) := by
  rw [← integral_Ioc_eq_integral_Ioo,← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hL)),Ioc_union_Ioi_eq_Ioi hL]

private theorem sample_nonneg (k : ℕ) (p : ℝ[X]) : 0≤sampleNorm k p := by
  apply setIntegral_nonneg measurableSet_Icc
  intro x hx
  exact mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith [hx.1])) (Real.exp_pos _).le

/-- Applies to both the signed density and the positive reference density. -/
theorem estimate_tail {k : ℕ} (hk : 0<k) (p : ℝ[X]) (hd : p.natDegree≤2*k)
    {L : ℝ} (hL : 200*(k:ℝ)≤L) (f : ℝ → ℝ) (hfi : IntegrableOn f (Ioi L))
    (habs : ∀ x, L<x → |f x|≤Real.exp (-x)*x*|p.eval x|) :
    |∫ x in Ioi L, f x| ≤ (∫ x in Ioi L, 4*Real.exp (-(1/2)*x))*sampleNorm k p := by
  have hn := sample_nonneg k p
  have hdecay := integrableOn_exp_mul_Ioi (a := -(1/2:ℝ)) (by norm_num) L
  have hi : IntegrableOn (fun x => (4*Real.exp (-(1/2)*x))*sampleNorm k p) (Ioi L) :=
    (hdecay.const_mul 4).mul_const _
  have hab (x : ℝ) (hx : x∈Ioi L) : |f x| ≤ (4*Real.exp (-(1/2)*x))*sampleNorm k p := by
    have hxy : 200*(k:ℝ)≤x := hL.trans hx.le
    have hx0 : 0≤x := le_trans (by positivity) hxy
    have h := mul_le_mul_of_nonneg_left (polynomial_tail hk p hd x hxy) (mul_nonneg (Real.exp_pos (-x)).le hx0)
    have he : Real.exp (-x)*x*(Real.exp (x/4)*sampleNorm k p) =
        (x*Real.exp (-(3/4)*x))*sampleNorm k p := by
      rw [show -(3/4)*x = -x + x/4 by ring,Real.exp_add]
      ring
    exact (habs x hx).trans (h.trans (he ▸ mul_le_mul_of_nonneg_right (exp_tail_one hx0) hn))
  have hh := setIntegral_mono_on hfi.norm hi measurableSet_Ioi hab
  have hnrm := norm_integral_le_integral_norm (μ := volume.restrict (Ioi L)) f
  rw [integral_mul_const] at hh
  exact (show |∫ x in Ioi L, f x| ≤ ∫ x in Ioi L, ‖f x‖ from hnrm).trans hh

theorem moment_error {C τ : ℝ} (hc : 1≤C) (ht : 0<τ) {p₀ b L : ℝ} (hp₀ : 0≤p₀) (hp₁ : p₀≤1)
    {k : ℕ} (hk : 0<k) (hL : 200*(k:ℝ)≤L) (hb : L≤b) (p : ℝ[X]) (hd : p.natDegree≤2*k) :
    |moment hc ht p₀ b p-(∫ x in Ioo 0 L, waveDensity C τ p x)| ≤ 0.01*sampleNorm k p := by
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  have h200 : 200≤L := by linarith
  have h0 : 0≤L := by linarith
  have b0 : 0≤b := h0.trans hb
  have hi := wave_integrable hc ht p
  have htail := estimate_tail hk p hd hL (waveDensity C τ p) (hi.mono_set (Ioi_subset_Ioi h0)) (fun x hx => by
    simp only [waveDensity,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (wave_abs_le hc ht (h0.trans hx.le)) (Real.exp_pos _).le) (abs_nonneg _))
  have hn := sample_nonneg k p
  have hanchor : |p₀*b^2*Real.exp (-b)*p.eval b|≤(b^2*Real.exp (-(3/4)*b))*sampleNorm k p := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤p₀*b^2*Real.exp (-b))]
    calc
      _ ≤ (1*b^2*Real.exp (-b))*(Real.exp (b/4)*sampleNorm k p) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp₁ (sq_nonneg _)) (Real.exp_pos _).le)
          (polynomial_tail hk p hd b (hL.trans hb)) (abs_nonneg _) (by positivity)
      _ = _ := by rw [show -(3/4)*b= -b+b/4 by ring,Real.exp_add]; ring
  change |((∫ x in Ioi 0, waveDensity C τ p x) - _) - _| ≤ _
  rw [split_half hi h0,show ∀ a c d : ℝ, a+c-d-a = c-d from fun a c d => by ring]
  exact (abs_sub _ _).trans ((add_le_add htail hanchor).trans (by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (tail_budget h200 hb) hn))
end ResetSpan.Quadrature
