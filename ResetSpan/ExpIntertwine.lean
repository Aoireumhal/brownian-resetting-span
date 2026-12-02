import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! Evaluation of an operator exponential by an eigenfunctional and its first jet. -/

namespace ResetSpan

private theorem zero_rate_constant {f : ℝ → ℝ} (hf : ∀ x, HasDerivAt f 0 x) (a : ℝ) :
    f a = f 0 :=
  is_const_of_deriv_eq_zero (fun x => (hf x).differentiableAt) (fun x => (hf x).deriv) a 0

/-- The operator exponential acts on an eigenfunctional and a generalized
eigenfunctional as the exponential of the corresponding size-two Jordan block. -/
theorem exp_intertwine_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (R : E →L[ℝ] E) (L D : E →L[ℝ] ℝ) (t : ℝ)
    (hL : ∀ w, L (R w) = t * L w) (hD : ∀ w, D (R w) = L w + t * D w)
    (a : ℝ) (v : E) :
    L (NormedSpace.exp (a • R) v) = Real.exp (a * t) * L v ∧
    D (NormedSpace.exp (a • R) v) = Real.exp (a * t) * (D v + a * L v) := by
  let u (s : ℝ) := NormedSpace.exp (s • R) v
  have hu (s : ℝ) : HasDerivAt u (R (u s)) s := by
    simpa [u] using (hasDerivAt_exp_smul_const' R s).clm_apply (hasDerivAt_const s v)
  have hu0 : u 0 = v := by simp [u]
  have hval (s : ℝ) : HasDerivAt (fun b => L (u b)) (t * L (u s)) s := by
    simpa [Function.comp_def, hL] using L.hasFDerivAt.comp_hasDerivAt s (hu s)
  have hjet (s : ℝ) : HasDerivAt (fun b => D (u b)) (L (u s) + t * D (u s)) s := by
    simpa [Function.comp_def, hD] using D.hasFDerivAt.comp_hasDerivAt s (hu s)
  let e (s : ℝ) := Real.exp (-(s * t))
  have he (s : ℝ) : HasDerivAt e (-(e s * t)) s := by
    simpa [e] using (((hasDerivAt_id s).mul_const t).neg.exp)
  have hfirst (s : ℝ) : e s * L (u s) = L v := by
    have hz (b : ℝ) : HasDerivAt (fun c => e c * L (u c)) 0 b := by
      convert (he b).mul (hval b) using 1 <;> ring
    simpa [e, hu0] using zero_rate_constant hz s
  have hsecond (s : ℝ) : e s * D (u s) - s * L v = D v := by
    have hz (b : ℝ) : HasDerivAt (fun c => e c * D (u c) - c * L v) 0 b := by
      convert ((he b).mul (hjet b)).sub ((hasDerivAt_id b).mul_const (L v)) using 1
      · funext c
        dsimp
      · rw [← hfirst b]
        ring
    simpa [e, hu0] using zero_rate_constant hz s
  have hcancel : Real.exp (a * t) * e a = 1 := by
    simp [e, ← Real.exp_add]
  change L (u a) = _ ∧ D (u a) = _
  constructor
  · rw [← hfirst a, ← mul_assoc, hcancel, one_mul]
  · calc
      D (u a) = Real.exp (a * t) * (e a * D (u a)) := by
        rw [← mul_assoc, hcancel, one_mul]
      _ = Real.exp (a * t) * (D v + a * L v) := by
        rw [← hsecond a]
        ring

end ResetSpan
