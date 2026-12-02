import ResetSpan.SpanContactsNewton

/-! Physical directional derivatives of the zero-spacing cluster residual. -/

noncomputable section
open Polynomial
namespace ResetSpan.Newton

variable {ι : Type*} [Fintype ι]

private def centerAtom (n : ℕ) (rate : ℝ) : V n :=
  Real.exp rate • (NormedSpace.exp (rate • shift n) (unitVec n 0))

private theorem centerAtom_taylor (n : ℕ) (rate : ℝ) :
    centerAtom n rate=taylorVec n (fun x => Real.exp (rate*x)) := by
  funext i
  simp only [centerAtom,taylorVec,Pi.smul_apply,smul_eq_mul,
    exp_shift_coordinate,iteratedDeriv_exp_const_mul,mul_one]
  ring

private theorem centerAtom_deriv (n : ℕ) (rate : ℝ) :
    HasDerivAt (centerAtom n) ((1+shift n : End n) (centerAtom n rate)) rate := by
  have he := (hasDerivAt_exp_smul_const' (shift n) rate).clm_apply (hasDerivAt_const rate (unitVec n 0))
  have hn := (Real.hasDerivAt_exp rate).smul he
  convert hn using 1
  · rfl
  · simp [centerAtom,add_apply,one_apply_eq_self,map_smul,add_comm]

private theorem taylor_sum (n : ℕ) {f : ι → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ⊤ (f i)) :
    taylorVec n (fun x => ∑ i, f i x) = ∑ i, taylorVec n (f i) := by
  funext i
  simp only [taylorVec,Finset.sum_apply]
  rw [iteratedDeriv_fun_sum (fun j _ => ((hf j).of_le (by simp)).contDiffAt),Finset.sum_div]

/-- The endpoint-preserving atom and weight variations generate the ordinary
first-variation Laplace profile. The cluster residual applies exactly the
physical quadratic multiplier to this profile. -/
theorem clusterResidual_atoms_derivative {k : ℕ} (C q : ℝ) (p a dp da : ι → ℝ) :
    HasDerivAt (fun t : ℝ => clusterResidual k C (0,q,(fun i => p i+t*dp i),(fun i => a i+t*da i)))
      (taylorVec (2*k) (fun s => (1+C*q^2*s^2)*
        ∑ i, (dp i-p i*(q*da i)*s)*Real.exp (-(q*a i)*s))) 0 := by
  let n := 2*k
  let M := multiplier n 1 (C*q^2) (shift n)
  let A (i : ι) : ℝ → V n := fun t => (p i+t*dp i) • centerAtom n (-(q*(a i+t*da i)))
  let F (i : ι) (s : ℝ) := (dp i-p i*(q*da i)*s)*Real.exp (-(q*a i)*s)
  have hF (i : ι) : ContDiff ℝ ⊤ (F i) := by unfold F; fun_prop
  have hi (d e : ℝ) : HasDerivAt (fun t : ℝ => d+t*e) e 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const e).const_add d)
  have hA (i : ι) : HasDerivAt (A i) (taylorVec n (F i)) 0 := by
    let rate := -(q*a i)
    have hrate : HasDerivAt (fun t : ℝ => -(q*(a i+t*da i))) (-(q*da i)) 0 :=
      ((hi (a i) (da i)).const_mul q).neg
    have hAt := (centerAtom_deriv n rate).scomp_of_eq 0 hrate (by simp [rate])
    have hh := (hi (p i) (dp i)).smul hAt
    have he : F i = fun s => dp i*Real.exp (rate*s) +
        (-(p i*(q*da i)))*(s*Real.exp (rate*s)) := by
      funext s
      dsimp [F,rate]
      ring
    rw [he,jet_add n _ _ (by fun_prop) (by fun_prop),jet_smul,jet_smul,
      jet_mul_id n _ (by fun_prop),← centerAtom_taylor]
    convert hh using 1
    · rfl
    · simp only [zero_mul,add_zero,smul_smul,mul_neg,Function.comp_apply,rate]
      rw [add_comm]
  have hsum := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => hA i)
  have hm := (M.hasFDerivAt.comp_hasDerivAt 0 hsum).sub_const (unitVec n 0)
  change HasDerivAt _ (taylorVec n (fun s => (1+C*q^2*s^2)*∑ i,F i s)) 0
  have hprod : (fun s => (1+C*q^2*s^2)*∑ i,F i s) =
      fun s => (((1:ℝ)^2)⁻¹+C*q^2*s^2)*∑ i,F i s := by norm_num
  rw [hprod,jet_denominator n 1 (C*q^2) _ (by fun_prop),taylor_sum n hF]
  apply hm.congr_of_eventuallyEq
  refine Filter.Eventually.of_forall fun t => ?_
  unfold clusterResidual
  simp only [operator,zero_smul,add_zero]
  change M (clusterAtoms n (shift n) (fun i => p i+t*dp i) (fun i => a i+t*da i) q) - _ = _
  congr 1
  unfold clusterAtoms A centerAtom
  simp only [smul_smul,Function.comp_apply]

private theorem contact_contDiff (p a : ι → ℝ) (C : ℝ) : ContDiff ℝ ⊤ (contact p a C) := by
  have hh : ContDiff ℝ ⊤ (laplace p a) := by unfold laplace; fun_prop
  unfold contact
  fun_prop

theorem clusterResidual_zero_spacing_coord {k : ℕ} (C q : ℝ) (p a : ι → ℝ) (j : Fin (2*k)) :
    clusterResidual k C (0,q,p,a) j =
      q^j.val*iteratedDeriv j.val (contact p a C) q/(j.val.factorial:ℝ) := by
  rw [clusterResidual_zero_spacing]
  have h : contact p (fun i => q*a i) (C*q^2) = fun s => contact p a C (q*s) := by
    funext s
    simp only [contact,laplace]
    rw [show C*q^2*s^2 = C*(q*s)^2 by ring]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [show -(q*a i)*s = -a i*(q*s) by ring]
  simp only [taylorVec,h,iteratedDeriv_comp_const_mul ((contact_contDiff p a C).of_le (by simp)),mul_one]

/-- At a zero residual the center derivative is zero in every row except
possibly the last. In row j its coefficient is the (j+1)-st physical jet. -/
theorem clusterResidual_center_derivative {k : ℕ} (C q d : ℝ) (p a : ι → ℝ)
    (j : Fin (2*k)) (hz : iteratedDeriv j.val (contact p a C) q=0) :
    HasDerivAt (fun t : ℝ => clusterResidual k C (0,q+t*d,p,a) j)
      ((q^j.val*iteratedDeriv (j.val+1) (contact p a C) q/(j.val.factorial:ℝ))*d) 0 := by
  have ht := (contact_contDiff p a C).differentiable_iteratedDeriv j.val (by simp)
  have h1 : HasDerivAt (iteratedDeriv j.val (contact p a C))
      (iteratedDeriv (j.val+1) (contact p a C) q) q := by
    rw [iteratedDeriv_succ]
    exact (ht q).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => q+t*d) d 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const d).const_add q)
  have h3 := (h2.pow j.val).mul (h1.comp_of_eq 0 h2 (by simp))
  have h := h3.div_const (j.val.factorial:ℝ)
  simp_rw [clusterResidual_zero_spacing_coord]
  convert h using 1
  · rfl
  · simp only [zero_mul,add_zero,Function.comp_apply,hz,mul_zero,zero_add,Pi.pow_apply]
    ring

end ResetSpan.Newton
