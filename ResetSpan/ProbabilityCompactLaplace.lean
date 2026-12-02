import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! Laplace transforms of probability measures on the compact normalized interval. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped unitInterval Topology ENNReal
namespace ResetSpan

theorem compact_interval_integrable {E : Type*} [NormedAddCommGroup E] (f : I → E)
    (hf : Continuous f) {μ : Measure I} [IsFiniteMeasure μ] : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

def compactLaplace (μ : ProbabilityMeasure I) (z : ℂ) : ℂ :=
  complexMGF (fun x : I => -4*(x:ℝ)) μ z

theorem scaled_exp_set (μ : ProbabilityMeasure I) :
    integrableExpSet (fun x : I => -4*(x:ℝ)) μ = univ :=
  eq_univ_of_forall fun _ => compact_interval_integrable _ (by fun_prop)

theorem compactLaplace_differentiable (μ : ProbabilityMeasure I) : Differentiable ℂ (compactLaplace μ) :=
  fun z => (analyticAt_complexMGF (X := fun x : I => -4*(x:ℝ)) (μ := (μ : Measure I)) (z := z) (by rw [scaled_exp_set,interior_univ]; trivial)).differentiableAt

theorem compactLaplace_real (μ : ProbabilityMeasure I) (t : ℝ) :
    (compactLaplace μ t).re = ∫ x : I, Real.exp (-4*t*x) ∂μ := by
  rw [compactLaplace,complexMGF_ofReal,Complex.ofReal_re,mgf]
  congr 1; ext; ring_nf

theorem compactLaplace_zero (μ : ProbabilityMeasure I) : compactLaplace μ 0=1 := by
  simp [compactLaplace,complexMGF]
theorem compactLaplace_pos (μ : ProbabilityMeasure I) (t : ℝ) : 0<(compactLaplace μ t).re := by
  rw [compactLaplace_real]
  apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) (compact_interval_integrable _ (by fun_prop))).2
  simp [Function.support,Real.exp_ne_zero]
theorem compactLaplace_left (μ : ProbabilityMeasure I) {z : ℂ} (hz : z.re≤0) :
    ‖compactLaplace μ z‖ ≤ Real.exp (-4*z.re) := by
  unfold compactLaplace complexMGF
  apply le_trans (norm_integral_le_of_norm_le_const (C:=Real.exp (-4*z.re)) (ae_of_all _ fun x => ?_))
  · simp
  · rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonpos_left x.2.2 hz]

end ResetSpan
