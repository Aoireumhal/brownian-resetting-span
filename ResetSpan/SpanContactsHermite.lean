import ResetSpan.SpanContactsNewton

/-! Injectivity of the paired Newton evaluations at distinct double nodes. -/

noncomputable section
open Polynomial
namespace ResetSpan.Newton

private theorem basis_eval_nonzero {δ : ℝ} (hδ : δ≠0) (j : ℕ) :
    ∀ r≤2*j, (basisPoly δ r).eval ((j:ℝ)*δ)≠0 := by
  intro r
  induction r with
  | zero => simp [basisPoly]
  | succ r ih =>
    intro hr
    rw [basisPoly,eval_mul,eval_sub,eval_X,eval_C]
    apply mul_ne_zero _ (ih (by omega))
    apply sub_ne_zero.mpr
    intro he
    have hn : (r/2 : ℕ)=j := by exact_mod_cast mul_right_cancel₀ hδ he.symm
    omega

private theorem basis_eval_zero (δ : ℝ) (j : ℕ) :
    ∀ r, 2*j+1≤r → (basisPoly δ r).eval ((j:ℝ)*δ)=0 := by
  intro r
  induction r with
  | zero => omega
  | succ r ih =>
    intro hr
    by_cases h : r=2*j
    · have hhalf : r/2=j := by omega
      simp [basisPoly,hhalf]
    · rw [basisPoly,eval_mul,ih (by omega),mul_zero]

private theorem basis_slope_at_first (δ : ℝ) (j : ℕ) :
    (basisPoly δ (2*j+1)).derivative.eval ((j:ℝ)*δ) =
      (basisPoly δ (2*j)).eval ((j:ℝ)*δ) := by
  rw [basisPoly]
  have he : (2*j)/2=j := by omega
  simp [derivative_mul,he]

private theorem basis_slope_zero (δ : ℝ) (j : ℕ) :
    ∀ r, 2*j+2≤r → (basisPoly δ r).derivative.eval ((j:ℝ)*δ)=0 := by
  intro r
  induction r with
  | zero => omega
  | succ r ih =>
    intro hr
    rw [basisPoly,derivative_mul]
    by_cases h : r=2*j+1
    · have hhalf : r/2=j := by omega
      simp [hhalf,basis_eval_zero δ j r (by omega)]
    · simp [basis_eval_zero δ j r (by omega),ih (by omega)]

/-- A vector in the truncated Newton basis is determined by values and
slopes at all of its distinct paired nodes. -/
theorem paired_evaluation_eq_zero {k : ℕ} {δ : ℝ} (hδ : δ≠0) (v : V (2*k))
    (h : ∀ j : Fin k, value (2*k) δ ((j.val:ℝ)*δ) v=0 ∧
      slope (2*k) δ ((j.val:ℝ)*δ) v=0) : v=0 := by
  have hh (j : ℕ) : j≤k → ∀ r : Fin (2*k), r.val<2*j → v r=0 := by
    induction j with
    | zero => intro _ r hlt; omega
    | succ j ih =>
      intro hj r hr
      have hJ : j<k := by omega
      have hp := h ⟨j,hJ⟩
      let r₀ : Fin (2*k) := ⟨2*j,by omega⟩
      let r₁ : Fin (2*k) := ⟨2*j+1,by omega⟩
      have hz₀ : v r₀=0 := by
        have hval := hp.1
        change (∑ i, v i * (basisPoly δ i.val).eval ((j:ℝ)*δ))=0 at hval
        rw [Finset.sum_eq_single_of_mem r₀ (Finset.mem_univ _)] at hval
        · exact (mul_eq_zero.mp hval).resolve_right (basis_eval_nonzero hδ j (2*j) le_rfl)
        · intro i _ hi
          by_cases hlt : i.val < 2*j
          · rw [ih (by omega) i hlt,zero_mul]
          · have hne : i.val ≠ 2*j := fun eq => hi (Fin.ext eq)
            rw [basis_eval_zero δ j i.val (by omega),mul_zero]
      have hz₁ : v r₁=0 := by
        have hsl := hp.2
        change (∑ i, v i * (basisPoly δ i.val).derivative.eval ((j:ℝ)*δ))=0 at hsl
        rw [Finset.sum_eq_single_of_mem r₁ (Finset.mem_univ _)] at hsl
        · apply (mul_eq_zero.mp hsl).resolve_right
          change (basisPoly δ (2*j+1)).derivative.eval ((j:ℝ)*δ)≠0
          rw [basis_slope_at_first]
          exact basis_eval_nonzero hδ j (2*j) le_rfl
        · intro i _ hi
          by_cases hlt : i.val < 2*j
          · rw [ih (by omega) i hlt,zero_mul]
          by_cases heq : i.val = 2*j
          · have he : i=r₀ := Fin.ext heq
            rw [he,hz₀,zero_mul]
          · have hne : i.val ≠ 2*j+1 := fun eq => hi (Fin.ext eq)
            rw [basis_slope_zero δ j i.val (by omega),mul_zero]
      by_cases hr' : r.val < 2*j
      · exact ih (by omega) r hr'
      by_cases hv : r.val=2*j
      · simpa only [show r=r₀ from Fin.ext hv] using hz₀
      · have hv' : r.val=2*j+1 := by omega
        simpa only [show r=r₁ from Fin.ext hv'] using hz₁
  funext r
  exact hh k le_rfl r r.isLt

/-- Prescribing each double contact at nonzero spacing is equivalent to
the smooth residual vanishing. The sign of the spacing is unrestricted. -/
theorem contacts_imply_clusterResidual {ι : Type*} [Fintype ι] {k : ℕ} {δ C q : ℝ}
    (hδ : δ≠0) (p a : ι → ℝ) (ha : ∀ i, 0<a i)
    (h : ∀ j : Fin k, let t := q*(1+(j.val:ℝ)*δ)
      contact p a C t=0 ∧ jet p a C 1 t=0) :
    clusterResidual k C (δ,q,p,a)=0 := by
  apply paired_evaluation_eq_zero hδ
  intro j
  obtain ⟨hv,hd⟩ := clusterResidual_node_evaluation j.isLt δ C q p a ha
  exact ⟨hv.trans (h j).1,hd.trans (by rw [(h j).2,mul_zero])⟩

end ResetSpan.Newton
