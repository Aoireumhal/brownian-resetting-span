import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
open Polynomial Set
open scoped RealInnerProductSpace
namespace ResetSpan.Quadrature

private theorem cyclic_eigenweights {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (hd : Module.finrank ℝ E=m)
    (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) (v : E)
    (hc : Submodule.span ℝ (Set.range fun j : Fin m => (A^j.val) v) = ⊤) :
    let b := hA.eigenvectorBasis hd
    Function.Injective (hA.eigenvalues hd) ∧ (∀ i, 0<(b.repr v i)^2) ∧
      ∀ n : ℕ, ⟪v,(A^n) v⟫ = ∑ i,(b.repr v i)^2*(hA.eigenvalues hd i)^n := by
  dsimp
  let b := hA.eigenvectorBasis hd
  let evs := hA.eigenvalues hd
  let e (i : Fin m) : E →ₗ[ℝ] ℝ :=
    (PiLp.projₗ (𝕜:=ℝ) (β:=fun _ : Fin m => ℝ) 2 i).comp b.repr.toLinearEquiv.toLinearMap
  have he (i : Fin m) (x : E) : e i x=b.repr x i := rfl
  have eval_pow (n : ℕ) (i : Fin m) : e i ((A^n) v)=evs i ^ n * e i v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,he,hA.eigenvectorBasis_apply_self_apply hd,← he,ih,pow_succ']
      exact (mul_assoc (evs i) (evs i^n) (e i v)).symm
  have detects (F : E →ₗ[ℝ] ℝ) (hF : ∀ j : Fin m, F ((A^j.val) v)=0) :
      ∀ x, F x=0 := by
    intro x
    have hx : x ∈ Submodule.span ℝ (Set.range fun j : Fin m => (A^j.val) v) := by rw [hc]; trivial
    exact ((Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hF j)) hx : x ∈ F.ker)
  have non (i : Fin m) : e i v ≠ 0 := by
    intro hz
    have h := detects (e i) (fun j => by rw [eval_pow,hz,mul_zero]) (b i)
    simp [he,b,OrthonormalBasis.repr_self] at h
  refine ⟨?_,fun i => sq_pos_of_ne_zero (non i),?_⟩
  · intro i j hij
    by_contra hne
    let F := (e j v) • e i - (e i v) • e j
    have hF (a : Fin m) : F ((A^a.val) v)=0 := by
      simp only [F,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,eval_pow]
      change evs i = evs j at hij
      rw [hij]
      ring
    have hz := detects F hF (b i)
    have hi : e i (b i)=1 := by simp [he,OrthonormalBasis.repr_self]
    have hj : e j (b i)=0 := by simp [he,OrthonormalBasis.repr_self,hne]
    simp [F,hi,hj,non j] at hz
  · intro n
    rw [← b.repr.inner_map_map,PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [← he, ← he, eval_pow]
    simp [RCLike.inner_apply]
    ring


private theorem vec_moment (M : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) {m : ℕ} (v : Fin m → ℝ) :
    M (p * ofFn m v) = ∑ i, v i * M (p * X^i.val) := by
  rw [ofFn_eq_sum_monomial,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial,show p*(C (v i)*X^i.val) = v i • (p*X^i.val) by
    rw [smul_eq_C_mul]; ring,map_smul]
  rfl

private def momentGram (M : ℝ[X] →ₗ[ℝ] ℝ) (m : ℕ) (p : ℝ[X]) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun v i := M (p*ofFn m v*X^i.val)
  map_add' v w := by ext i; simp [mul_add,add_mul]
  map_smul' r v := by ext i; simp

set_option linter.style.haveILetI false in
/-- A positive definite truncated square form gives a Gaussian rule whenever
the shifted quadratic form has its Rayleigh quotients in the specified interval. -/
theorem gaussian_of_rayleigh {m : ℕ} (hm : 0<m) (M : ℝ[X] →ₗ[ℝ] ℝ) {l u : ℝ}
    (pos : ∀ f : ℝ[X], f≠0 → f.natDegree<m → 0<M (f^2))
    (rq : ∀ f : ℝ[X], f≠0 → f.natDegree<m →
      l*M (f^2)<M (X*f^2) ∧ M (X*f^2)<u*M (f^2)) :
    ∃ (s : Finset ℝ) (w : ℝ → ℝ), s.card=m ∧
      (∀ x∈s, x∈Ioo l u ∧ 0<w x) ∧
      ∀ f : ℝ[X], f.natDegree<2*m → M f = ∑ x ∈ s, w x*f.eval x := by
  classical
  let E := Fin m → ℝ
  let p := ofFn (R:=ℝ) m
  have hp (v : E) (hv : v≠0) : 0<M (p v ^ 2) := by
    exact pos _ (fun eq => hv ((injective_ofFn m) (by simpa [p] using eq)))
      (ofFn_natDegree_lt hm v)
  let G := momentGram M m 1
  let H := momentGram M m X
  have hG (v : E) (i : Fin m) : G v i = M (p v * X^i.val) := by simp [G,momentGram,p]
  have hH (v : E) (i : Fin m) : H v i = M (X * p v * X^i.val) := rfl
  have hGinj : Function.Injective G := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hne
    have hpos := hp v hne
    rw [pow_two,vec_moment] at hpos
    have hzero (i : Fin m) : M (p v * X^i.val) = 0 := by rw [←hG]; exact congrFun hv i
    simp [hzero] at hpos
  let GI := LinearEquiv.ofBijective G ⟨hGinj,LinearMap.injective_iff_surjective.mp hGinj⟩
  let A : E →ₗ[ℝ] E := GI.symm.toLinearMap.comp H
  have hGH (v : E) : G (A v) = H v := GI.apply_symm_apply _
  have hA (v w : E) : M (p (A v)*p w)=M (X*p v*p w) := by
    rw [vec_moment,vec_moment]
    apply Finset.sum_congr rfl
    intro i _
    rw [←hG,←hH,hGH]
  let cr : InnerProductSpace.Core ℝ E :=
    { inner := fun v w => M (p v * p w)
      conj_inner_symm := fun v w => by rw [RCLike.conj_to_real,mul_comm]
      re_inner_nonneg := fun v => by
        change 0≤M (p v*p v)
        rw [←pow_two]
        by_cases hv : v=0
        · simp [hv]
        · exact (hp v hv).le
      add_left := fun v w z => by simp [add_mul]
      smul_left := fun r v w => by simp
      definite := fun v h => by
        contrapose! h
        exact (by rw [←pow_two]; exact (hp v h).ne') }
  letI : InnerProductSpace.Core ℝ E := cr
  letI : NormedAddCommGroup E := cr.toNormedAddCommGroup
  letI : SeminormedAddCommGroup E := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜:=ℝ)
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ E)
  have him (v w : E) : ⟪v,w⟫ = M (p v * p w) := rfl
  have hsym : A.IsSymmetric := by
    intro v w
    rw [him,him,hA,mul_comm (p v),hA]
    congr 1
    ring
  have hd : Module.finrank ℝ E=m := by simp [E]
  let v : E := toFn m (1 : ℝ[X])
  have hv : p v=1 := ofFn_comp_toFn_eq_id_of_natDegree_lt (by simpa using hm)
  have hpows : ∀ n : ℕ, n<m → p ((A^n) v) = X^n := by
    intro n
    induction n with
    | zero => intro _; simpa using hv
    | succ n ih =>
      intro hn
      let w : E := toFn m (X^(n+1) : ℝ[X])
      have hw : p w=X^(n+1) := ofFn_comp_toFn_eq_id_of_natDegree_lt (by simpa)
      have eq : A ((A^n) v) = w := by
        apply hGinj
        rw [hGH]
        ext i
        rw [hH,hG,ih (by omega),hw,pow_succ']
      rw [pow_succ',mul_apply_eq_comp,eq,hw]
  have hcyc : Submodule.span ℝ (Set.range fun j : Fin m => (A^j.val) v) = ⊤ := by
    apply top_unique
    intro x _
    have hx : x = ∑ i : Fin m, x i • (A^i.val) v := by
      apply injective_ofFn m
      rw [map_sum,ofFn_eq_sum_monomial]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,hpows i.val i.isLt,smul_eq_C_mul,C_mul_X_pow_eq_monomial]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  obtain ⟨hj,hwt,hmom⟩ := cyclic_eigenweights hd A hsym v hcyc
  let evs := hsym.eigenvalues hd
  let b := hsym.eigenvectorBasis hd
  let s := Finset.univ.image evs
  let w (x : ℝ) : ℝ := if h : x∈Set.range evs then (b.repr v h.choose)^2 else 0
  have hw (i : Fin m) : w (evs i)=(b.repr v i)^2 := by
    have h : evs i ∈ Set.range evs := ⟨i,rfl⟩
    simp only [w,dite_eq_left h]
    rw [show h.choose=i from hj h.choose_spec]
  have hmon (n : ℕ) (hn : n<2*m) : M (X^n) = ∑ i, (b.repr v i)^2 * evs i^n := by
    let j := min n (m-1)
    let k := n-j
    have hjm : j<m := by dsimp [j]; omega
    have hsplit : n=j+k := by dsimp [j,k]; omega
    have move (a c : ℕ) : ⟪(A^a) v,(A^c) v⟫ = ⟪v,(A^(a+c)) v⟫ := by
      induction a generalizing c with
      | zero => simp
      | succ a ih =>
        rw [pow_succ',mul_apply_eq_comp,hsym _ _,←mul_apply_eq_comp,←pow_succ',ih]
        congr 3
        omega
    rw [←hmom,hsplit,←move,him,hpows _ hjm]
    by_cases hk : k<m
    · rw [hpows _ hk,←pow_add]
    · have eq : k=m := by dsimp [j,k] at *; omega
      have hkm : k-1<m := by omega
      have eqM := hA ((A^(k-1)) v) ((A^j) v)
      rw [hpows _ hkm,hpows _ hjm] at eqM
      rw [show k=(k-1)+1 by omega,pow_succ',mul_apply_eq_comp,mul_comm (X^j),eqM]
      congr 1
      rw [pow_add,pow_succ']
      ring
  have hs : s.card=m := by
    change (Finset.univ.image evs).card=m
    rw [Finset.card_image_of_injective _ hj,Finset.card_univ,Fintype.card_fin]
  refine ⟨s,w,hs,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    have hv' : b i≠0 := b.toBasis.ne_zero i
    have hN := hp (b i) hv'
    have hRm := rq (p (b i)) (fun hn => hv' ((injective_ofFn m) (by simpa [p] using hn)))
      (ofFn_natDegree_lt hm _)
    have hEV : M (X*p (b i)^2)=evs i*M (p (b i)^2) := by
      rw [pow_two, ←mul_assoc,←hA,hsym.apply_eigenvectorBasis hd,map_smul,smul_mul_assoc,map_smul]
      rfl
    rw [hEV] at hRm
    exact ⟨⟨lt_of_mul_lt_mul_right hRm.1 hN.le,lt_of_mul_lt_mul_right hRm.2 hN.le⟩,
      hw i ▸ hwt i⟩
  · intro f hf
    have hex (n : Fin (2*m)) : M (X^n.val)=∑ x∈s,w x*(X^n.val : ℝ[X]).eval x := by
      rw [hmon _ n.isLt,Finset.sum_image hj.injOn]
      exact Finset.sum_congr rfl (fun i _ => by
        change _ = w (evs i)*(X^n.val : ℝ[X]).eval (evs i)
        simp only [hw,eval_pow,eval_X])
    have hdecomp : f = ∑ n : Fin (2*m), (toFn (2*m) f n) • X^n.val := by
      nth_rewrite 1 [←ofFn_comp_toFn_eq_id_of_natDegree_lt hf]
      rw [ofFn_eq_sum_monomial]
      exact Finset.sum_congr rfl (fun n _ => by rw [smul_eq_C_mul,C_mul_X_pow_eq_monomial])
    rw [hdecomp,map_sum]
    simp only [map_smul,hex,eval_finsetSum,eval_smul,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun n _ => by ring))

end ResetSpan.Quadrature
