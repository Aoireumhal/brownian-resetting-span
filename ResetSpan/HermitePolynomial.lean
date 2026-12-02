import ResetSpan.Hermite
noncomputable section
open Polynomial Set
namespace ResetSpan.Quadrature

private def hermTerm (q : ℝ[X]) (x : ℝ) : ℝ[X] :=
  C (Real.exp x) * ((1+C (1-2*q.derivative.eval x)*(X-C x))*q^2)

private theorem hermTerm_same {q : ℝ[X]} {x : ℝ} (hq : q.eval x=1) :
    (hermTerm q x).eval x=Real.exp x ∧ (hermTerm q x).derivative.eval x=Real.exp x := by
  constructor
  · simp [hermTerm,hq]
  · simp [hermTerm,derivative_mul,derivative_pow,hq]
    <;> ring

private theorem hermTerm_other {q : ℝ[X]} {y : ℝ} (x : ℝ) (hq : q.eval y=0) :
    (hermTerm q x).eval y=0 ∧ (hermTerm q x).derivative.eval y=0 := by
  constructor <;> simp [hermTerm,derivative_mul,derivative_pow,hq]

/-- There is a single low-degree polynomial below exp on the entire positive
half-line and equal to exp at every prescribed positive node. -/
theorem exists_hermite_minorant (s : Finset ℝ) (hs : 0<s.card) (hx : ∀ x∈s,0<x) :
    ∃ H : ℝ[X], H.natDegree<2*s.card ∧ (∀ x∈s,H.eval x=Real.exp x) ∧
       ∀ y, 0<y → H.eval y ≤ Real.exp y := by
  classical
  let q := fun x : ℝ => Lagrange.basis s id x
  let H := ∑ x ∈ s, hermTerm (q x) x
  have hid : InjOn (id : ℝ → ℝ) s := Function.injective_id.injOn
  have hdeg : H.natDegree < 2*s.card := by
    have hle : H.natDegree ≤ 2*s.card-1 := by
      apply natDegree_sum_le_of_forall_le
      intro x hxs
      have hq : (q x).natDegree=s.card-1 := Lagrange.natDegree_basis hid hxs
      unfold hermTerm
      apply (natDegree_C_mul_le _ _).trans
      apply natDegree_mul_le.trans
      have hd : (1+C (1-2*(q x).derivative.eval x)*(X-C x)).natDegree ≤1 :=
        (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
      rw [natDegree_pow,hq]
      omega
    omega
  have hh (z : ℝ) (hz : z∈s) : H.eval z=Real.exp z ∧ H.derivative.eval z=Real.exp z := by
    have hv : (q z).eval z=1 := Lagrange.eval_basis_self hid hz
    have hn (x : ℝ) (h : x≠z) : (q x).eval z=0 := Lagrange.eval_basis_of_ne h hz
    constructor
    · dsimp [H]
      rw [eval_finsetSum,Finset.sum_eq_single_of_mem z hz (fun x _ h => (hermTerm_other x (hn x h)).1)]
      exact (hermTerm_same hv).1
    · dsimp [H]
      rw [map_sum,eval_finsetSum,Finset.sum_eq_single_of_mem z hz (fun x _ h => (hermTerm_other x (hn x h)).2)]
      exact (hermTerm_same hv).2
  exact ⟨H,hdeg,fun x hx => (hh x hx).1,hermite_minorant hs s rfl hx H hdeg hh⟩
end ResetSpan.Quadrature
