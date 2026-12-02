import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Set
open scoped BigOperators Topology

namespace ResetSpan
variable {ι : Type*} [Fintype ι]

def laplace (p a : ι → ℝ) (q : ℝ) : ℝ := ∑ i, p i * Real.exp (-a i*q)
def meanTime (p a : ι → ℝ) (q : ℝ) : ℝ := (1-laplace p a q)/(q^2*laplace p a q)
def contact (p a : ι → ℝ) (C q : ℝ) : ℝ := (1+C*q^2)*laplace p a q-1

/-- The explicit k-th derivative of a quadratic times a discrete Laplace transform. -/
def jetTerm (p a C : ℝ) (k : ℕ) (q : ℝ) : ℝ :=
  p * (-a)^k / a^2 * Real.exp (-a*q) * (a^2 + C*((a*q-(k:ℝ))^2-(k:ℝ)))

def jet (p a : ι → ℝ) (C : ℝ) (k : ℕ) (q : ℝ) : ℝ :=
  ∑ i, jetTerm (p i) (a i) C k q

theorem jetTerm_deriv (p a C : ℝ) (k : ℕ) (q : ℝ) :
    HasDerivAt (jetTerm p a C k) (jetTerm p a C (k+1) q) q := by
  have he := ((hasDerivAt_id q).const_mul (-a)).exp
  have hlin := ((hasDerivAt_id q).const_mul a).sub_const (k:ℝ)
  have hpoly := (((hlin.mul hlin).sub_const (k:ℝ))).const_mul C
  have h := (he.const_mul (p * (-a)^k / a^2)).mul (hpoly.const_add (a^2))
  convert h using 1
  · funext x
    simp only [jetTerm,Pi.mul_apply,id_eq,pow_two]
  · simp [jetTerm,pow_succ,Pi.mul_apply] <;> ring

theorem jet_deriv (p a : ι → ℝ) (C : ℝ) (k : ℕ) (q : ℝ) :
    HasDerivAt (jet p a C k) (jet p a C (k+1) q) q :=
  HasDerivAt.fun_sum fun i _ => jetTerm_deriv (p i) (a i) C k q

theorem jet_zero_eq (p a : ι → ℝ) (ha : ∀ i, 0 < a i) (C q : ℝ) :
    jet p a C 0 q = (1+C*q^2)*laplace p a q := by
  simp only [laplace,jet,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [jetTerm, pow_zero, Nat.cast_zero, sub_zero, mul_one]
  field_simp [(ha i).ne']

theorem contact_deriv (p a : ι → ℝ) (ha : ∀ i, 0 < a i) (C q : ℝ) :
    HasDerivAt (contact p a C) (jet p a C 1 q) q := by
  change HasDerivAt (fun x => (1+C*x^2)*laplace p a x-1) _ q
  simpa only [jet_zero_eq p a ha] using (jet_deriv p a C 0 q).sub_const 1

theorem laplace_pos [Nonempty ι] (p a : ι → ℝ) (hp : ∀ i, 0 < p i) (q : ℝ) :
    0 < laplace p a q := Finset.sum_pos (fun i _ => mul_pos (hp i) (Real.exp_pos _)) Finset.univ_nonempty

theorem laplace_lt_one [Nonempty ι] (p a : ι → ℝ) (hp : ∀ i, 0 < p i)
    (ha : ∀ i, 0 < a i) (hs : ∑ i,p i = 1) {q : ℝ} (hq : 0 < q) :
    laplace p a q < 1 := by
  rw [← hs]
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  exact mul_lt_of_lt_one_right (hp i) (Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos (ha i) hq]))

theorem level_nonpos_iff {p a : ι → ℝ} {C q : ℝ} (hq : 0 < q) (hs : 0 < laplace p a q) :
    contact p a C q ≤ 0 ↔ C ≤ meanTime p a q := by
  rw [meanTime,le_div_iff₀ (mul_pos (sq_pos_of_pos hq) hs)]
  unfold contact
  constructor <;> intro h <;> nlinarith

theorem level_zero_iff {p a : ι → ℝ} {C q : ℝ} (hq : 0 < q) (hs : 0 < laplace p a q) :
    contact p a C q = 0 ↔ C = meanTime p a q := by
  rw [meanTime,eq_div_iff (mul_pos (sq_pos_of_pos hq) hs).ne']
  unfold contact
  constructor <;> intro h <;> nlinarith

theorem zero_pair_of_minimum [Nonempty ι] (p a : ι → ℝ) (hp : ∀ i, 0 < p i)
    (ha : ∀ i, 0 < a i) {C q : ℝ} (hmin : ∀ x, 0 < x → C ≤ meanTime p a x)
    (hq : 0 < q) (heq : C = meanTime p a q) :
    contact p a C q = 0 ∧ jet p a C 1 q = 0 := by
  have hz := (level_zero_iff hq (laplace_pos p a hp q)).mpr heq
  have hm : IsMaxOn (contact p a C) (Ioi 0) q := by
    intro x hx
    rw [hz]
    exact (level_nonpos_iff hx (laplace_pos p a hp x)).mpr (hmin x hx)
  exact ⟨hz,(hm.isLocalMax (Ioi_mem_nhds hq)).hasDerivAt_eq_zero (contact_deriv p a ha C q)⟩

end ResetSpan
