import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-! A nonsingular integral representation of the beta law for normalized Laguerre roots. -/

noncomputable section
open MeasureTheory Set
open scoped Interval
namespace ResetSpan.HardEdge

/-- The beta `(1/2,3/2)` integral in angular coordinates `x = sin² t`.
The angle ranges from zero to π, covering each point of the open unit interval twice. -/
def laguerreBulkIntegral (f : ℝ → ℝ) : ℝ :=
  ∫ t in 0..Real.pi, (2/Real.pi) * Real.cos t^2 * f (Real.sin t^2)

private def evenSinIntegral (k : ℕ) : ℝ :=
  ∫ t in 0..Real.pi, Real.sin t^(2*k)

private theorem evenSinIntegral_succ (k : ℕ) :
    evenSinIntegral (k+1) = ((2*(k:ℝ)+1)/(2*(k:ℝ)+2)) * evenSinIntegral k := by
  unfold evenSinIntegral
  rw [Nat.mul_add, show 2 * 1 = 2 by decide, integral_sin_pow]
  simp [Real.sin_pi, Real.sin_zero, Nat.cast_mul, Nat.cast_ofNat]

private theorem evenSinIntegral_eq (k : ℕ) :
    evenSinIntegral k = Real.pi * (k.centralBinom : ℝ) / 4^k := by
  induction k with
  | zero => simp [evenSinIntegral]
  | succ k ih =>
    rw [evenSinIntegral_succ, ih, pow_succ]
    have hc := congrArg (fun m : ℕ => (m : ℝ)) (Nat.succ_mul_centralBinom_succ k)
    push_cast at hc
    field_simp
    linear_combination -2 * hc

theorem laguerreBulkIntegral_monomial (k : ℕ) :
    laguerreBulkIntegral (fun x => x^k) = (catalan k : ℝ) / 4^k := by
  have hfun (t : ℝ) : Real.cos t^2 * (Real.sin t^2)^k =
      Real.sin t^(2*k) - Real.sin t^(2*(k+1)) := by
    rw [← pow_mul, Nat.mul_add, pow_add]
    change Real.cos t^2 * Real.sin t^(2*k) =
      Real.sin t^(2*k) - Real.sin t^(2*k) * Real.sin t^2
    linear_combination Real.sin t^(2*k) * (Real.sin_sq_add_cos_sq t)
  have hc : (catalan k : ℝ) = (k.centralBinom : ℝ) / ((k:ℝ)+1) := by
    rw [catalan_eq_centralBinom_div, Nat.cast_div_charZero (Nat.succ_dvd_centralBinom k),
      Nat.cast_add, Nat.cast_one]
  unfold laguerreBulkIntegral
  simp_rw [mul_assoc, hfun, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  change 2 / Real.pi * (evenSinIntegral k - evenSinIntegral (k+1)) = _
  rw [evenSinIntegral_succ, evenSinIntegral_eq, hc]
  have hpi := Real.pi_pos.ne'
  field_simp
  ring

end ResetSpan.HardEdge
