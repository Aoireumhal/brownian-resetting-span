import ResetSpan.GaussRoots
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Lagrange
noncomputable section
open Polynomial Set
namespace ResetSpan.Quadrature

private theorem pair_ofFn (L : ℝ[X] →ₗ[ℝ] ℝ) (f : ℝ[X]) {k : ℕ} (v : Fin k → ℝ) :
    L (f * ofFn k v) = ∑ i, v i * L (f*X^(i:ℕ)) := by
  rw [ofFn_eq_sum_monomial,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial,show f*(C (v i)*X^(i:ℕ)) = v i • (f*X^(i:ℕ)) by rw [smul_eq_C_mul]; ring,map_smul]
  rfl

private def gram (L : ℝ[X] →ₗ[ℝ] ℝ) (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] Fin k → ℝ where
  toFun v i := L ((ofFn k v)*X^(i:ℕ))
  map_add' u v := by funext i; simp [add_mul]
  map_smul' c v := by funext i; simp [smul_mul_assoc]

/-- Solve the finite positive-definite Gram system to construct the monic
orthogonal polynomial. Only strict positivity on low-degree squares is used. -/
theorem exists_monic_orthogonal (L : ℝ[X] →ₗ[ℝ] ℝ) {k : ℕ} (hk : 0<k)
    (hpos : ∀ q : ℝ[X], q≠0 → q.natDegree<k → 0<L (q*q)) :
    ∃ p : ℝ[X], p.Monic ∧ p.natDegree=k ∧ ∀ Q : ℝ[X], Q.natDegree<k → L (p*Q)=0 := by
  classical
  have hinj : Function.Injective (gram L k) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hn
    have hpoly : ofFn k v ≠ 0 := fun h => hn (injective_ofFn k (by simpa using h))
    have hpp := hpos _ hpoly (ofFn_natDegree_lt hk v)
    have hz (i : Fin k) : L (ofFn k v*X^(i:ℕ))=0 := congrFun hv i
    rw [pair_ofFn L (ofFn k v) v] at hpp
    simp [hz] at hpp
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp hinj (fun i : Fin k => L (X^k*X^(i:ℕ)))
  let p : ℝ[X] := X^k - ofFn k v
  have hd : (ofFn k v).degree < (X^k : ℝ[X]).degree := by simpa only [degree_X_pow] using ofFn_degree_lt v
  have hm : p.Monic := (monic_X_pow k).sub_of_left hd
  have hpdeg : p.natDegree=k := by
    rw [show p.natDegree=(X^k : ℝ[X]).natDegree from natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hd),natDegree_X_pow]
  have ho (i : Fin k) : L (p*X^(i:ℕ))=0 := by
    have he : L (ofFn k v*X^(i:ℕ))=L (X^k*X^(i:ℕ)) := congrFun hv i
    simp [p,sub_mul,he]
  refine ⟨p,hm,hpdeg,fun Q hQ => ?_⟩
  conv_lhs => enter [2,2]; rw [← ofFn_comp_toFn_eq_id_of_natDegree_lt hQ]
  rw [pair_ofFn]
  simp [ho]

/-- The k nodes exist in the prescribed open interval for every strictly positive
truncated moment functional. The node polynomial annihilates all degrees < k. -/
theorem exists_nodes (L : ℝ[X] →ₗ[ℝ] ℝ) (lo hi : ℝ) {k : ℕ} (hk : 0<k)
    (pos : ∀ f : ℝ[X], f ≠ 0 → f.natDegree < 2*k →
      (∀ z ∈ Ioo lo hi, 0≤f.eval z) → 0<L f) :
    ∃ s : Finset ℝ, s.card=k ∧ (∀ z ∈ s, z∈Ioo lo hi) ∧
      ∀ Q : ℝ[X], Q.natDegree<k → L (nodes s*Q)=0 := by
  classical
  have hpos (q : ℝ[X]) (hn : q ≠ 0) (hd : q.natDegree<k) : 0<L (q*q) :=
    pos _ (mul_ne_zero hn hn) (by rw [natDegree_mul hn hn]; omega)
      (fun z _ => by simp only [eval_mul]; exact mul_self_nonneg _)
  obtain ⟨p,hp,hd,orth⟩ := exists_monic_orthogonal L hk hpos
  obtain ⟨s,hs,hin⟩ := orthogonal_roots L lo hi k pos p hp hd orth
  have hroots := roots_eq_of_natDegree_le_card_of_ne_zero (fun x hx => (hin x hx).2) (by omega) hp.ne_zero
  have hprod : nodes s=p := by
    have hh := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp (by rw [hroots]; simpa [hd] using hs)
    simpa only [hroots,nodes,Finset.prod_eq_multiset_prod] using hh
  exact ⟨s,hs,fun x hx => (hin x hx).1,fun Q hQ => hprod ▸ orth Q hQ⟩
end ResetSpan.Quadrature
