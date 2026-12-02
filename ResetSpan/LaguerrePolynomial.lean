import ResetSpan.HardEdge
import ResetSpan.BesselSeries
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Basic

/-! Identification of the hard-edge series with the classical binomial
formula for the Laguerre polynomial of parameter one. -/

noncomputable section
open Finset Filter Set
open scoped Topology
namespace ResetSpan.HardEdge

/-- The explicit binomial expansion of the generalized Laguerre polynomial of parameter one. -/
def laguerreOne (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (n+1), ((n+1).choose (k+1) : ℝ) * (-x)^k / k.factorial

theorem weight_eq_descFactorial {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    weight n k = (n.descFactorial k : ℝ) / (n:ℝ)^k := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold weight
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hfactor (i : ℕ) (hi : i ∈ range k) :
      max 0 (1-(i:ℝ)/n) = ((n-i:ℕ):ℝ)/n := by
    have hin : i ≤ n := (mem_range.mp hi).le.trans hk
    rw [Nat.cast_sub hin, max_eq_right (sub_nonneg.mpr ((div_le_one hp).mpr (by exact_mod_cast hin)))]
    field_simp
  rw [prod_congr rfl hfactor, prod_div_distrib]
  simp

theorem laguerreScaled_eq {n : ℕ} (hn : 0 < n) (x : ℝ) :
    laguerreScaled n x = laguerreOne n (x/n)/(n+1) := by
  unfold laguerreScaled laguerreOne
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  rw [weight_eq_descFactorial hn (Nat.le_of_lt_succ (mem_range.mp hk)),
    Nat.descFactorial_eq_factorial_mul_choose, term, Nat.factorial_succ]
  push_cast
  have hbin : ((n:ℝ)+1)*(n.choose k:ℝ) = ((n+1).choose (k+1):ℝ)*((k:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have hnf : 0 < (n:ℝ) := by exact_mod_cast hn
  have hkf : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [← neg_div, div_pow]
  field_simp
  linear_combination ((-x)^k) * hbin

theorem besselJ1_eq_mathlib (t : ℝ) : (besselJ1 t : ℂ) = Complex.besselJ 1 (t:ℂ) :=
  (ResetSpan.besselJ_one_series t).symm

end ResetSpan.HardEdge
