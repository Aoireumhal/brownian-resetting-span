import Mathlib.Analysis.Polynomial.Order
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

noncomputable section
open Polynomial Set
namespace ResetSpan.Quadrature

def nodes (s : Finset ℝ) : ℝ[X] := ∏ x ∈ s, (X-C x)

def oneSign (p : ℝ[X]) (lo hi : ℝ) :=
  (∀ z ∈ Ioo lo hi, 0 ≤ p.eval z) ∨ (∀ z ∈ Ioo lo hi, p.eval z ≤ 0)

private theorem noRoot_sign {p : ℝ[X]} {lo hi : ℝ} (h : ∀ z ∈ Ioo lo hi, p.eval z ≠ 0) :
    oneSign p lo hi := by
  by_contra neg
  simp only [oneSign,not_or,not_forall,not_le] at neg
  obtain ⟨⟨x,hx,hneg⟩,y,hy,hpos⟩ := neg
  obtain ⟨z,hz,he⟩ := isPreconnected_Ioo.intermediate_value hx hy p.continuous.continuousOn
    (show (0:ℝ) ∈ Icc (p.eval x) (p.eval y) from ⟨hneg.le,hpos.le⟩)
  exact h z hz he

private theorem sign_square {p : ℝ[X]} {lo hi : ℝ} (h : oneSign p lo hi) (z : ℝ) :
    oneSign ((X-C z)^2*p) lo hi := by
  rcases h with h|h
  · left; intro y hy
    simpa only [eval_mul,eval_pow] using mul_nonneg (sq_nonneg ((X-C z).eval y)) (h y hy)
  · right; intro y hy
    simpa only [eval_mul,eval_pow] using mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ((X-C z).eval y)) (h y hy)

/-- Choosing each sign-changing interior root once makes the product have one sign.
The recursion toggles a root each time a linear factor is removed. -/
theorem sign_nodes (p : ℝ[X]) (hp : p ≠ 0) (lo hi : ℝ) :
    ∃ s : Finset ℝ, (∀ z ∈ s, z ∈ Ioo lo hi ∧ p.eval z=0) ∧ oneSign (p*nodes s) lo hi := by
  classical
  by_cases hr : ∃ z ∈ Ioo lo hi, p.eval z=0
  · obtain ⟨z,hz,he⟩ := hr
    obtain ⟨q,hq⟩ := (dvd_iff_isRoot.mpr he)
    have hq0 : q ≠ 0 := by rintro rfl; simp [hq] at hp
    have hdeg : q.natDegree < p.natDegree := by rw [hq,natDegree_mul (X_sub_C_ne_zero _) hq0,natDegree_X_sub_C]; omega
    obtain ⟨s,hmem,hs⟩ := sign_nodes q hq0 lo hi
    have hin (v) (hv : v ∈ s) : v ∈ Ioo lo hi ∧ p.eval v=0 := by
      obtain ⟨hm,hh⟩ := hmem v hv
      exact ⟨hm,by simp [hq,hh]⟩
    by_cases hm : z ∈ s
    · refine ⟨s.erase z, fun v hv => hin v (Finset.mem_of_mem_erase hv),?_⟩
      have heq : nodes s = (X-C z)*nodes (s.erase z) := (Finset.mul_prod_erase _ _ hm).symm
      rwa [hq,show (X-C z)*q*nodes (s.erase z) = q*nodes s by rw [heq]; ring]
    · refine ⟨insert z s,?_,?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact ⟨hz,he⟩
        · exact hin v hv
      · have hn : nodes (insert z s) = (X-C z)*nodes s := Finset.prod_insert hm
        rw [hq,hn,show (X-C z)*q*((X-C z)*nodes s) = (X-C z)^2*(q*nodes s) by ring]
        exact sign_square hs z
  · refine ⟨∅,by simp,?_⟩
    simp only [nodes,Finset.prod_empty,mul_one]
    exact noRoot_sign (fun z hz he => hr ⟨z,hz,he⟩)
termination_by p.natDegree

theorem nodes_monic (s : Finset ℝ) : (nodes s).Monic :=
  monic_prod_of_monic _ _ fun x _ => monic_X_sub_C x

theorem nodes_degree (s : Finset ℝ) : (nodes s).natDegree=s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nodes]
  | insert z s hz ih =>
    have he : nodes (insert z s) = (X-C z)*nodes s := Finset.prod_insert hz
    rw [he,natDegree_mul (X_sub_C_ne_zero _) (nodes_monic s).ne_zero,natDegree_X_sub_C,ih,Finset.card_insert_of_notMem hz]
    omega

/-- A strictly positive truncated moment functional forces every k-th orthogonal
polynomial to have k distinct interior roots. -/
theorem orthogonal_roots (L : ℝ[X] →ₗ[ℝ] ℝ) (lo hi : ℝ) (k : ℕ)
    (pos : ∀ f : ℝ[X], f ≠ 0 → f.natDegree < 2*k →
      (∀ z ∈ Ioo lo hi, 0≤f.eval z) → 0<L f)
    (p : ℝ[X]) (hp : p.Monic) (hd : p.natDegree=k)
    (orth : ∀ Q : ℝ[X], Q.natDegree<k → L (p*Q)=0) :
    ∃ s : Finset ℝ, s.card=k ∧ (∀ z ∈ s, z ∈ Ioo lo hi ∧ p.eval z=0) := by
  classical
  obtain ⟨s,hm,hsg⟩ := sign_nodes p hp.ne_zero lo hi
  have hle : s.card ≤ k := by
    have hsub : s ⊆ p.roots.toFinset := fun x hx => Multiset.mem_toFinset.mpr ((p.mem_roots hp.ne_zero).mpr (hm x hx).2)
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (hd ▸ p.card_roots'))
  refine ⟨s,le_antisymm hle ?_,hm⟩
  by_contra! ht
  have dn := nodes_degree s
  have hn := (nodes_monic s).ne_zero
  have he := orth (nodes s) (by omega)
  have hdeg : (p * nodes s).natDegree < 2*k := by rw [natDegree_mul hp.ne_zero hn,hd,dn]; omega
  rcases hsg with h|h
  · exact (pos _ (mul_ne_zero hp.ne_zero hn) hdeg h).ne' he
  · have hh := pos (-(p*nodes s)) (neg_ne_zero.mpr (mul_ne_zero hp.ne_zero hn))
        (by simpa only [natDegree_neg] using hdeg)
        (fun z hz => by simpa using neg_nonneg.mpr (h z hz))
    simp [he] at hh
end ResetSpan.Quadrature
