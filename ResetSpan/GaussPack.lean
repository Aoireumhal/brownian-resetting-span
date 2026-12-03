import ResetSpan.HermitePolynomial
import ResetSpan.GammaMoments
noncomputable section
open Polynomial Set MeasureTheory
namespace ResetSpan.Quadrature

theorem gamma_shift (p : ℝ[X]) : gammaMoment 1 (X*p)=gammaMoment 2 p := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp only [gammaDensity,eval_mul,eval_X,pow_one]
  ring

/-- Quantitative Gaussian rule: a lower bound on the smallest node and an
exponential bound on its weights, from three explicit moment inequalities. -/
theorem controlled_gauss (M : ℝ[X] →ₗ[ℝ] ℝ) {k : ℕ} (hk : 0<k) (L : ℝ)
    (pos : ∀ f : ℝ[X], f≠0 → f.natDegree<2*k → (∀ x∈Ioo 0 L,0≤f.eval x) → 0<M f)
    (comp : ∀ f : ℝ[X], f.natDegree<2*k → (∀ x,0<x → 0≤f.eval x) →
      0.595*gammaMoment 1 f ≤ M f ∧ M f ≤ 0.73*gammaMoment 1 f)
    (major : ∀ f : ℝ[X], f.natDegree<2*k → (∀ x,0<x → f.eval x≤Real.exp x) → M f ≤ 0.73*L^2/2) :
    ∃ (s : Finset ℝ) (w : ℝ → ℝ), s.card=k ∧
      (∀ z∈s, 119/(73*(k:ℝ))≤z ∧ z<L ∧ 0<w z) ∧ (∑ z∈s,w z*Real.exp z)≤0.73*L^2/2 ∧
      ∀ f : ℝ[X], f.natDegree<2*k → M f=∑ z∈s,w z*f.eval z := by
  classical
  obtain ⟨s,w,hs,hw,hex⟩ := positive_gauss M 0 L hk pos
  obtain ⟨H,hH,hval,hmin⟩ := exists_hermite_minorant s (hs ▸ hk) (fun z hz => (hw z hz).1.1)
  rw [hs] at hH
  have hmass : (∑ z∈s,w z*Real.exp z)≤0.73*L^2/2 := by
    have hh := major H hH hmin
    rw [hex H hH] at hh
    have he : (∑ z∈s,w z*H.eval z)=∑ z∈s,w z*Real.exp z := Finset.sum_congr rfl (fun z hz => congrArg (w z*·) (hval z hz))
    rwa [he] at hh
  refine ⟨s,w,hs,fun z hz => ⟨?_,(hw z hz).1.2,(hw z hz).2⟩,hmass,hex⟩
  let q := Lagrange.basis s id z
  have hj : InjOn (id : ℝ → ℝ) s := Function.injective_id.injOn
  have hd : q.natDegree=k-1 := by rw [show q.natDegree=s.card-1 from Lagrange.natDegree_basis hj hz,hs]
  have hq : q.eval z=1 := Lagrange.eval_basis_self hj hz
  have hq' (i) (hi : i∈s) (hn : i≠z) : q.eval i=0 := Lagrange.eval_basis_of_ne hn.symm hi
  have hds : (q^2).natDegree<2*k := by rw [natDegree_pow,hd]; omega
  have hdt : (X*q^2).natDegree<2*k := by
    apply natDegree_mul_le.trans_lt
    rw [natDegree_X,natDegree_pow,hd]
    omega
  have hc := (comp (q^2) hds (fun x _ => by rw [eval_pow]; exact sq_nonneg _)).2
  rw [hex _ hds,Finset.sum_eq_single_of_mem z hz] at hc
  · simp only [eval_pow,hq,one_pow,mul_one] at hc
    have hc' := (comp (X*q^2) hdt (fun x hx => by simp only [eval_mul,eval_X,eval_pow]; positivity)).1
    rw [gamma_shift,hex _ hdt,Finset.sum_eq_single_of_mem z hz] at hc'
    · simp only [eval_mul,eval_X,eval_pow,hq,one_pow,mul_one] at hc'
      have hgamma := gamma_lower_node_estimate k q (by omega)
      have hkp : (0:ℝ)<k := by exact_mod_cast hk
      rw [div_le_iff₀ (show 0<73*(k:ℝ) by positivity)]
      apply le_of_mul_le_mul_left (a := w z) _ (hw z hz).2
      nlinarith only [hc,hgamma,mul_le_mul_of_nonneg_left hc' hkp.le]
    · intro i hi hn
      simp [hq' i hi hn]
  · intro i hi hn
    simp [hq' i hi hn]
end ResetSpan.Quadrature
