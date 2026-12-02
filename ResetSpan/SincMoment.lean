import ResetSpan.SpanContacts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Estimates for the signed sinc factor in a Brownian contact moment. -/

noncomputable section
open Set MeasureTheory Polynomial Filter
namespace ResetSpan.Quadrature

theorem sinc_eq_integral (y : ℝ) : Real.sinc y = ∫ t in (0:ℝ)..1, Real.cos (t*y) := by
  by_cases h : y = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero h, intervalIntegral.integral_comp_mul_right _ h,
    integral_cos]
  simp [div_eq_mul_inv,mul_comm]

theorem abs_sinc_sub_le (u v : ℝ) : |Real.sinc u - Real.sinc v| ≤ |u-v| := by
  rw [sinc_eq_integral u,sinc_eq_integral v,← intervalIntegral.integral_sub]
  · have h := @intervalIntegral.norm_integral_le_of_norm_le_const ℝ _ _ 0 1 |u-v|
      (fun t : ℝ => Real.cos (t*u)-Real.cos (t*v)) (by
        intro t ht
        rw [Set.uIoc_of_le (by norm_num)] at ht
        rw [Real.norm_eq_abs]
        apply (Real.abs_cos_sub_cos_le _ _).trans
        rw [← mul_sub,abs_mul,abs_of_nonneg ht.1.le]
        exact mul_le_of_le_one_left (abs_nonneg _) ht.2)
    simpa using h
  all_goals apply Continuous.intervalIntegrable; fun_prop

def sincMoment (ν : ℝ) (P : ℝ[X]) : ℝ :=
  ∫ x in Ioi (0:ℝ), Real.sinc (ν*x)*gammaDensity 1 P x

theorem sincDensity_integrable (ν : ℝ) (P : ℝ[X]) :
    IntegrableOn (fun x => Real.sinc (ν*x)*gammaDensity 1 P x) (Ioi (0:ℝ)) := by
  apply (gamma_integrable 1 P).bdd_mul (c:=1)
  · exact ((Real.continuous_sinc.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · exact Eventually.of_forall fun x => Real.abs_sinc_le_one _

theorem sinc_integral_le (ν : ℝ) (P Q : ℝ[X])
    (h : ∀ x : ℝ, 0 < x → Real.sinc (ν*x)*P.eval x ≤ Q.eval x) :
    sincMoment ν P ≤ gammaMoment 1 Q := by
  apply integral_mono_ae (sincDensity_integrable ..) (gamma_integrable ..)
  filter_upwards [self_mem_ae_restrict (μ:=volume) measurableSet_Ioi] with x hx
  unfold gammaDensity
  rw [pow_one,mul_left_comm (Real.sinc _) _ _]
  exact mul_le_mul_of_nonneg_left (h x hx) (mul_nonneg (Real.exp_pos _).le (le_of_lt hx))

theorem le_sinc_integral (ν : ℝ) (P Q : ℝ[X])
    (h : ∀ x : ℝ, 0 < x → Q.eval x ≤ Real.sinc (ν*x)*P.eval x) :
    gammaMoment 1 Q ≤ sincMoment ν P := by
  apply integral_mono_ae (gamma_integrable ..) (sincDensity_integrable ..)
  filter_upwards [self_mem_ae_restrict (μ:=volume) measurableSet_Ioi] with x hx
  unfold gammaDensity
  rw [pow_one,mul_left_comm (Real.sinc _) _ _]
  exact mul_le_mul_of_nonneg_left (h x hx) (mul_nonneg (Real.exp_pos _).le (le_of_lt hx))

/-- Testing the signed form on a square costs at most the frequency times its first moment. -/
theorem sinc_square_lower {ν : ℝ} (hν : 0 ≤ ν) (P : ℝ[X]) :
    gammaMoment 1 (P^2) - ν*gammaMoment 1 (X*P^2) ≤ sincMoment ν (P^2) := by
  have h := le_sinc_integral ν (P^2) (P^2 - ν • (X*P^2)) (by
    intro x hx
    have ht := abs_le.mp (abs_sinc_sub_le (ν*x) 0)
    simp only [Real.sinc_zero,sub_zero,abs_of_nonneg (mul_nonneg hν hx.le)] at ht
    simp only [eval_sub,eval_smul,eval_mul,eval_X,eval_pow,smul_eq_mul]
    nlinarith only [mul_nonneg (show 0≤Real.sinc (ν*x) - (1-ν*x) by linarith [ht.1])
      (sq_nonneg (P.eval x))])
  simpa only [map_sub,map_smul,smul_eq_mul] using h

theorem sinc_X_square_le (ν : ℝ) (P : ℝ[X]) :
    sincMoment ν (X*P^2) ≤ gammaMoment 1 (X*P^2) := by
  apply sinc_integral_le
  intro x hx
  rw [eval_mul,eval_X,eval_pow]
  exact mul_le_of_le_one_left (mul_nonneg hx.le (sq_nonneg _)) (Real.sinc_le_one _)

end ResetSpan.Quadrature

namespace ResetSpan
open Quadrature
theorem contactMoment_eq_sinc {u : ℝ} (hu : 0<u) (P : ℝ[X]) :
    contactMoment hu P = u⁻¹ * sincMoment (contactFrequency u) P := by
  rw [contactMoment_integral,sincMoment]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := hx
  have hν := contactFrequency_pos hu
  change waveDensity _ _ _ _ = Real.sinc (contactFrequency u*x)*gammaDensity 1 P x
  rw [Real.sinc_of_ne_zero (mul_pos hν hx').ne']
  unfold waveDensity wave gammaDensity
  rw [pow_one]
  field_simp

end ResetSpan
