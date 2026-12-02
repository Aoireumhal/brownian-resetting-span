import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Tactic.Ring

/-! The order-one Bessel function used in the hard-edge scaling, with mathlib's normalization. -/

namespace ResetSpan

theorem besselJ_one_series (t : ℝ) :
    Complex.besselJ 1 (t : ℂ) = ((t / 2 * ∑' k : ℕ, (-(t^2/4))^k /
      ((k.factorial : ℝ) * ((k+1).factorial : ℝ)) : ℝ) : ℂ) := by
  rw [Complex.besselJ_def]
  simp only [Complex.cpow_one, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_tsum]
  congr 1
  unfold Complex.regularizedHGFun Complex.regularizedHGFunSeries
  rw [← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq]
  apply tsum_congr
  intro k
  simp only [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton, smul_eq_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.ofReal_natCast]
  rw [show (1:ℂ) + 1 + k = ((k+1:ℕ):ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial]
  rw [show ((t : ℂ)/2)^2 = (t:ℂ)^2/4 by ring]
  ring

end ResetSpan
