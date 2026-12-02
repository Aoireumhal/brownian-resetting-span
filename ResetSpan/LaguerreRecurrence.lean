import ResetSpan.LaguerrePolynomial
import Mathlib.Algebra.Polynomial.Coeff

/-! Polynomial realization and the three-term recurrence in the parameter-one convention. -/

noncomputable section
open Finset Polynomial
open scoped Polynomial
namespace ResetSpan.HardEdge

def laguerrePolyOne (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n+1), monomial k ((-1:ℝ)^k * ((n+1).choose (k+1):ℝ) / k.factorial)

theorem coeff_laguerrePolyOne (n k : ℕ) :
    (laguerrePolyOne n).coeff k = (-1:ℝ)^k * ((n+1).choose (k+1):ℝ) / k.factorial := by
  classical
  unfold laguerrePolyOne
  rw [finsetSum_coeff]
  by_cases hk : k ∈ range (n+1)
  · rw [sum_eq_single k]
    · simp
    · intro b _ h
      simp [coeff_monomial, h]
    · exact fun h => (h hk).elim
  · have hlt : n+1 < k+1 := by simpa using Nat.succ_lt_succ (Nat.lt_of_not_ge (by simpa using hk))
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp only [Nat.cast_zero, mul_zero, zero_div]
    apply sum_eq_zero
    intro b hb
    simp [coeff_monomial, (ne_of_mem_of_not_mem hb hk)]

theorem natDegree_laguerrePolyOne (n : ℕ) : (laguerrePolyOne n).natDegree = n := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_laguerrePolyOne, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · apply le_natDegree_of_ne_zero
    rw [coeff_laguerrePolyOne, Nat.choose_self]
    positivity

theorem eval_laguerrePolyOne (n : ℕ) (x : ℝ) :
    (laguerrePolyOne n).eval x = laguerreOne n x := by
  unfold laguerrePolyOne laguerreOne
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro k _
  rw [eval_monomial, neg_eq_neg_one_mul x, mul_pow]
  ring

private theorem binomial_diff (n k : ℕ) :
    ((n+2:ℕ):ℝ) * (((n+3).choose (k+2):ℝ) - 2*((n+2).choose (k+2):ℝ)
      + ((n+1).choose (k+2):ℝ)) = (k+1) * ((n+2).choose (k+1):ℝ) := by
  have h : (((n+2:ℕ):ℝ) * ((n+1).choose k : ℝ)) =
      ((n+2).choose (k+1):ℝ) * ((k:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (n+1) k
  have h1 := Nat.choose_succ_succ (n+2) (k+1)
  have h2 := Nat.choose_succ_succ (n+1) (k+1)
  have h3 := Nat.choose_succ_succ (n+1) k
  rw [h1,h2,h3]
  rw [h3] at h
  push_cast at *
  linear_combination h

theorem laguerrePolyOne_recurrence (n : ℕ) :
    C ((n:ℝ)+2) * laguerrePolyOne (n+2) =
      C (2*((n:ℝ)+2)) * laguerrePolyOne (n+1) -
      X * laguerrePolyOne (n+1) - C ((n:ℝ)+2) * laguerrePolyOne n := by
  ext k
  simp only [coeff_C_mul,coeff_sub]
  cases k with
  | zero =>
    simp only [coeff_X_mul_zero, coeff_laguerrePolyOne, pow_zero, one_mul, Nat.zero_add, Nat.choose_one_right,
      Nat.factorial_zero,Nat.cast_one,div_one,Nat.cast_add,sub_zero]
    ring
  | succ k =>
    rw [coeff_X_mul]
    simp only [coeff_laguerrePolyOne,Nat.factorial_succ k,pow_succ]
    have hk : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hb := binomial_diff n k
    push_cast at *
    field_simp
    linear_combination -hb

end ResetSpan.HardEdge
