import ResetSpan.GaussExistence
noncomputable section
open Polynomial Set
namespace ResetSpan.Quadrature

/-- A positive Gaussian quadrature rule for a truncated real linear functional.
The hypothesis refers only to degrees strictly below 2k. -/
theorem positive_gauss (L : ℝ[X] →ₗ[ℝ] ℝ) (lo hi : ℝ) {k : ℕ} (hk : 0<k)
    (pos : ∀ f : ℝ[X], f ≠ 0 → f.natDegree < 2*k →
      (∀ z ∈ Ioo lo hi, 0≤f.eval z) → 0<L f) :
    ∃ (s : Finset ℝ) (w : ℝ → ℝ), s.card=k ∧
      (∀ x ∈ s, x ∈ Ioo lo hi ∧ 0<w x) ∧
      ∀ f : ℝ[X], f.natDegree<2*k → L f = ∑ x ∈ s, w x*f.eval x := by
  classical
  obtain ⟨s,hs,hin,orth⟩ := exists_nodes L lo hi hk pos
  let Q := fun z : ℝ => Lagrange.basis s id z
  let w := fun z : ℝ => L (Q z)
  have idinj : InjOn (id : ℝ → ℝ) s := Function.injective_id.injOn
  have hn := nodes_monic s
  have nd := nodes_degree s
  have hroot (x : ℝ) (hx : x∈s) : (nodes s).eval x = 0 := by
    apply (Polynomial.mem_roots hn.ne_zero).mp
    simpa only [nodes,roots_prod_X_sub_C,Finset.mem_val] using hx
  have hexact (f : ℝ[X]) (hdeg : f.natDegree<2*k) : L f=∑ x ∈ s, w x*f.eval x := by
    let r := f %ₘ nodes s
    let q := f /ₘ nodes s
    have hpoly : r+nodes s*q=f := modByMonic_add_div f (nodes s)
    have hq : q.natDegree<k := by
      dsimp [q]
      rw [natDegree_divByMonic f hn,nd,hs]
      omega
    have hL : L f=L r := by rw [← hpoly,map_add,orth q hq,add_zero]
    have evalR (z : ℝ) (hz : z∈s) : r.eval z=f.eval z := by
      simpa only [eval_add,eval_mul,hroot z hz,zero_mul,add_zero] using congrArg (eval z) hpoly
    have hr : r.degree < s.card := by
      simpa only [← nd,← degree_eq_natDegree hn.ne_zero] using degree_modByMonic_lt f hn
    have hi : r=Lagrange.interpolate s id (fun z => f.eval z) :=
      Lagrange.eq_interpolate_of_eval_eq _ idinj hr evalR
    rw [hL,hi,Lagrange.interpolate_apply,map_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [← smul_eq_C_mul,map_smul]
    change f.eval x * w x = w x*f.eval x
    ring
  have hw (z : ℝ) (hz : z∈s) : 0<w z := by
    have hqn : Q z ≠ 0 := Lagrange.basis_ne_zero idinj hz
    have hd : (Q z).natDegree=k-1 := by simpa only [Q,hs] using Lagrange.natDegree_basis idinj hz
    have hd2 : ((Q z)^2).natDegree < 2*k := by rw [natDegree_pow,hd]; omega
    have hp := pos ((Q z)^2) (pow_ne_zero _ hqn) hd2 (fun x _ => by rw [eval_pow]; exact sq_nonneg _)
    rw [hexact _ hd2,Finset.sum_eq_single z] at hp
    · simpa only [Q,eval_pow,show (Lagrange.basis s id z).eval z=1 from Lagrange.eval_basis_self idinj hz,one_pow,mul_one] using hp
    · intro v hv hne
      have hvv : (Q z).eval v=0 := Lagrange.eval_basis_of_ne hne.symm hv
      simp [hvv]
    · exact fun h => (h hz).elim
  exact ⟨s,w,hs,fun z hz => ⟨hin z hz,hw z hz⟩,hexact⟩
end ResetSpan.Quadrature
