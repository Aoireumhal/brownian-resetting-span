import ResetSpan.HardEdgeOrthogonality
import ResetSpan.LaguerreLargestZero
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-! The power sums of Laguerre zeros from the differential equation. -/

noncomputable section
open Finset Polynomial Filter Set
open scoped Polynomial Topology
namespace ResetSpan.HardEdge

def laguerreBulkRoots (n : ℕ) : Finset ℝ :=
  Classical.choose (exists_roots_laguerrePolyOne n)

theorem laguerreBulkRoots_spec (n : ℕ) :
    (laguerreBulkRoots n).card = n ∧
      (∀ x ∈ laguerreBulkRoots n, 0 < x) ∧
      ∀ x : ℝ, x ∈ laguerreBulkRoots n ↔ IsRoot (laguerrePolyOne n) x :=
  Classical.choose_spec (exists_roots_laguerrePolyOne n)

theorem laguerreBulkRoots_normalized_mem (n : ℕ) {x : ℝ} (hx : x ∈ laguerreBulkRoots n) :
    x / (4 * (n : ℝ)) ∈ Icc (0 : ℝ) 1 := by
  have hpos := (laguerreBulkRoots_spec n).2.1 x hx
  have hn : 0 < n := by
    rw [← (laguerreBulkRoots_spec n).1]
    exact Finset.card_pos.mpr ⟨x, hx⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hr : signedLaguerre (k+1) x = 0 := by
    simp [signedLaguerre, show (laguerrePolyOne (k+1)).eval x = 0 from
      (laguerreBulkRoots_spec _).2.2 x |>.mp hx]
  have hu := (largestLaguerreZero_spec k).1.2 hr
  have hb := (largestLaguerreZero_spec k).2.2.1
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by push_cast; linarith)⟩

private theorem choose_step (n k : ℕ) :
    ((n+1).choose (k+2) : ℝ) * (k+2) =
      ((n+1).choose (k+1) : ℝ) * ((n:ℝ)-k) := by
  by_cases h : k ≤ n
  · have hh : (n+1).choose (k+1) * (n-k) = (n+1).choose (k+2) * (k+2) := by
      simpa only [Nat.add_sub_add_right] using (Nat.choose_succ_right_eq (n+1) (k+1)).symm
    have hc := congrArg (fun m : ℕ => (m : ℝ)) hh.symm
    push_cast [Nat.cast_sub h] at hc
    exact hc
  · rw [Nat.choose_eq_zero_of_lt (show n+1 < k+2 by omega),
        Nat.choose_eq_zero_of_lt (show n+1 < k+1 by omega)]
    simp

private theorem laguerreODE (n : ℕ) :
    X * derivative (derivative (laguerrePolyOne n)) +
      (C 2 - X) * derivative (laguerrePolyOne n) +
      C (n:ℝ) * laguerrePolyOne n = 0 := by
  ext k
  simp only [sub_mul, coeff_add, coeff_sub, coeff_C_mul, coeff_zero]
  have hcoef (j : ℕ) : ((j : ℝ)+1)*((j : ℝ)+2)*(laguerrePolyOne n).coeff (j+1) +
      ((n:ℝ)-(j:ℝ))*(laguerrePolyOne n).coeff j = 0 := by
    have hstep := choose_step n j
    have hf : (j.factorial : ℝ) ≠ 0 := by positivity
    have hg : (j:ℝ) + 1 ≠ 0 := by positivity
    rw [coeff_laguerrePolyOne, coeff_laguerrePolyOne, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    simp only [Nat.add_assoc] at *
    linear_combination -(-1:ℝ)^j*hstep
  cases k with
  | zero =>
    simp only [coeff_X_mul_zero, coeff_derivative]
    simpa using hcoef 0
  | succ k =>
    rw [coeff_X_mul, coeff_X_mul]
    simp only [coeff_derivative, Nat.cast_add, Nat.cast_one]
    have hm := hcoef (k+1)
    push_cast at hm
    linear_combination hm

private theorem laguerrePolyOne_factor (n : ℕ) :
    laguerrePolyOne n = C (laguerrePolyOne n).leadingCoeff * Quadrature.nodes (laguerreBulkRoots n) := by
  classical
  let p := laguerrePolyOne n
  have hp : p ≠ 0 := by
    intro h
    have hh := congrArg (fun q : ℝ[X] => q.coeff n) h
    change (laguerrePolyOne n).coeff n = (0 : ℝ[X]).coeff n at hh
    rw [coeff_laguerrePolyOne, Nat.choose_self, coeff_zero] at hh
    exact (by positivity : (-1 : ℝ)^n * 1 / n.factorial ≠ 0) hh
  have hr := roots_eq_of_natDegree_le_card_of_ne_zero
    (fun x hx => ((laguerreBulkRoots_spec n).2.2 x).mp hx)
    (by rw [natDegree_laguerrePolyOne, (laguerreBulkRoots_spec n).1]) hp
  have hs : p.Splits := splits_iff_card_roots.mpr
    (by rw [hr, Finset.card_val, (laguerreBulkRoots_spec n).1, natDegree_laguerrePolyOne])
  change p = C p.leadingCoeff * Quadrature.nodes (laguerreBulkRoots n)
  rw [Quadrature.nodes, Finset.prod_eq_multiset_prod, ← hr, ← hs.eq_prod_roots]

private theorem eval_derivative_nodes_away (s : Finset ℝ) (x : ℝ) (hx : x ∉ s) :
    (derivative (Quadrature.nodes s)).eval x =
      (∏ y ∈ s, (x-y)) * (∑ y ∈ s, (x-y)⁻¹) := by
  classical
  unfold Quadrature.nodes
  simp only [derivative_prod_finset, derivative_X_sub_C, mul_one, eval_finsetSum,
    eval_prod, eval_sub, eval_X, eval_C, mul_sum]
  apply sum_congr rfl
  intro y hy
  rw [← prod_erase_mul s (fun z => x-z) hy, mul_assoc, mul_inv_cancel₀, mul_one]
  exact sub_ne_zero.mpr (fun h => hx (h.symm ▸ hy))

private theorem laguerreRootInteraction (n : ℕ) (x : ℝ) (hx : x ∈ laguerreBulkRoots n) :
    x = 2 + 2 * x * ∑ y ∈ (laguerreBulkRoots n).erase x, (x-y)⁻¹ := by
  classical
  let s := laguerreBulkRoots n
  let q := Quadrature.nodes (s.erase x)
  let a := (laguerrePolyOne n).leadingCoeff
  have hp : laguerrePolyOne n = C a * ((X - C x) * q) := by
    rw [laguerrePolyOne_factor n]
    congr 1
    exact (mul_prod_erase s (fun y => X - C y) hx).symm
  have hq : q.eval x = ∏ y ∈ s.erase x, (x-y) := by simp [q, Quadrature.nodes, eval_prod]
  have hqne : q.eval x ≠ 0 := by
    rw [hq]
    exact prod_ne_zero_iff.mpr (fun y hy => sub_ne_zero.mpr (Ne.symm (mem_erase.mp hy).1))
  have ha : a ≠ 0 := by
    simp only [a, leadingCoeff, natDegree_laguerrePolyOne, coeff_laguerrePolyOne, Nat.choose_self]
    positivity
  have he := congrArg (eval x) (laguerreODE n)
  simp only [hp, derivative_C, derivative_zero, derivative_mul, derivative_X_sub_C, one_mul,
    derivative_add, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self,
    zero_mul, add_zero, eval_zero] at he
  have hd := eval_derivative_nodes_away (s.erase x) x (notMem_erase x s)
  change (derivative q).eval x = _ at hd
  rw [← hq] at hd
  rw [hd] at he
  apply (mul_right_cancel₀ (mul_ne_zero ha hqne) : _ → x = _)
  linear_combination -he

private theorem sum_power_pair (s : Finset ℝ) (k : ℕ) :
    2 * (∑ x ∈ s, ∑ y ∈ s, x^(k+1)/(x-y)) =
      (∑ j ∈ range (k+1), (∑ x ∈ s, x^j) * (∑ x ∈ s, x^(k-j))) -
      (k+1) * (∑ x ∈ s, x^k) := by
  classical
  have hswap : (∑ x ∈ s, ∑ y ∈ s, x^(k+1)/(x-y)) =
      -(∑ x ∈ s, ∑ y ∈ s, y^(k+1)/(x-y)) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [← div_neg, neg_sub]
  have hpair (x y : ℝ) :
      x^(k+1)/(x-y) - y^(k+1)/(x-y) =
        (∑ j ∈ range (k+1), x^j * y^(k-j)) - (if x=y then (k+1)*x^k else 0) := by
    by_cases h : x=y
    · subst y
      simp only [sub_self, div_zero]
      rw [sum_congr rfl (g := fun _ => x^k)]
      · simp
      · intro j hj
        rw [← pow_add, Nat.add_sub_of_le (by exact Nat.le_of_lt_succ (mem_range.mp hj))]
    · rw [← sub_div, ite_eq_right h, sub_zero, div_eq_iff (sub_ne_zero.mpr h)]
      exact (geom_sum₂_mul x y (k+1)).symm
  have hsum : (∑ x ∈ s, ∑ y ∈ s, ∑ j ∈ range (k+1), x^j * y^(k-j)) =
      (∑ j ∈ range (k+1), (∑ x ∈ s, x^j) * (∑ y ∈ s, y^(k-j))) := by
    calc
      _ = ∑ x ∈ s, ∑ j ∈ range (k+1), ∑ y ∈ s, x^j * y^(k-j) :=
        sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ j ∈ range (k+1), ∑ x ∈ s, ∑ y ∈ s, x^j * y^(k-j) := Finset.sum_comm
      _ = _ := by simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hdiag : (∑ x ∈ s, ∑ y ∈ s, if x=y then (k+1:ℝ)*x^k else 0) =
      (k+1) * ∑ x ∈ s, x^k := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    simp [hx]
  have hh := Finset.sum_congr rfl (fun x (_ : x ∈ s) =>
    Finset.sum_congr rfl (fun y (_ : y ∈ s) => hpair x y))
  simp only [sum_sub_distrib] at hh
  rw [hsum, hdiag] at hh
  linear_combination hh + hswap

private def laguerrePowerSum (n k : ℕ) : ℝ := ∑ x ∈ laguerreBulkRoots n, x^k

private theorem laguerrePowerSum_succ (n k : ℕ) :
    laguerrePowerSum n (k+1) =
      (∑ j ∈ range (k+1), laguerrePowerSum n j * laguerrePowerSum n (k-j)) +
      (1-(k:ℝ))*laguerrePowerSum n k := by
  classical
  let s := laguerreBulkRoots n
  have hroot (x : ℝ) (hx : x ∈ s) :
      x^(k+1) = 2*x^k + 2 * ∑ y ∈ s, x^(k+1)/(x-y) := by
    have he := laguerreRootInteraction n x hx
    have hsum : (∑ y ∈ s.erase x, (x-y)⁻¹) = ∑ y ∈ s, (x-y)⁻¹ := by
      simpa using (Finset.sum_erase_add s (fun y => (x-y)⁻¹) hx)
    rw [hsum] at he
    simp only [div_eq_mul_inv, ← mul_sum, pow_succ]
    linear_combination x^k * he
  have h := Finset.sum_congr rfl hroot
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [sum_power_pair s k] at h
  unfold laguerrePowerSum
  linear_combination h

private def laguerreMoment (n k : ℕ) : ℝ := laguerrePowerSum n k / (n:ℝ)^(k+1)

private theorem laguerreMoment_succ {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    laguerreMoment n (k+1) =
      (∑ j ∈ range (k+1), laguerreMoment n j * laguerreMoment n (k-j)) +
      ((1-(k:ℝ))/(n:ℝ))*laguerreMoment n k := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  unfold laguerreMoment
  rw [laguerrePowerSum_succ, add_div, sum_div]
  congr 1
  · apply sum_congr rfl
    intro j hj
    rw [div_mul_div_comm, ← pow_add]
    rw [show j+1+(k-j+1)=k+1+1 by have := Finset.mem_range.mp hj; omega]
  · rw [div_mul_div_comm, ← pow_succ']

theorem tendsto_laguerreMoment (k : ℕ) :
    Tendsto (fun n => laguerreMoment n k) atTop (𝓝 (catalan k : ℝ)) := by
  induction k using Nat.caseStrongRecOn with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [laguerreMoment, laguerrePowerSum, (laguerreBulkRoots_spec n).1, hn]
  | ind k ih =>
    have hs : Tendsto (fun n => ∑ j ∈ range (k+1), laguerreMoment n j * laguerreMoment n (k-j))
        atTop (𝓝 (∑ j ∈ range (k+1), (catalan j : ℝ) * (catalan (k-j) : ℝ))) := by
      apply tendsto_finsetSum
      intro j hj
      exact (ih j (Nat.le_of_lt_succ (mem_range.mp hj))).mul (ih (k-j) (Nat.sub_le _ _))
    have he : Tendsto (fun n : ℕ => (1-(k:ℝ))/(n:ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1-(k:ℝ))
    have h := hs.add (he.mul (ih k le_rfl))
    have ht : (∑ j ∈ range (k+1), (catalan j : ℝ) * (catalan (k-j) : ℝ)) +
        0 * (catalan k : ℝ) = (catalan (k+1) : ℝ) := by
      rw [catalan_succ', Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => catalan x * catalan y) k]
      push_cast
      ring
    rw [ht] at h
    exact h.congr' (by filter_upwards [eventually_ne_atTop 0] with n hn using (laguerreMoment_succ hn k).symm)

def laguerreBulkAverage (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ x ∈ laguerreBulkRoots n, f (x / (4 * (n : ℝ)))) / (n : ℝ)

theorem tendsto_laguerreBulk_monomial (k : ℕ) :
    Tendsto (fun n => laguerreBulkAverage n (fun x => x^k)) atTop
      (𝓝 ((catalan k : ℝ)/4^k)) := by
  apply ((tendsto_laguerreMoment k).div_const _).congr
  intro n
  unfold laguerreMoment laguerrePowerSum laguerreBulkAverage
  simp_rw [div_pow, ← sum_div]
  rw [div_div, div_div, mul_pow, pow_succ']
  congr 1
  ring

end ResetSpan.HardEdge
