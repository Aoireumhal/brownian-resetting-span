import ResetSpan.ContactData

/-! A smooth Newton residual for splitting a contact cluster in a general layout. -/

noncomputable section
open Polynomial
namespace ResetSpan.Newton

variable {ι : Type*} [Fintype ι]

/-- Tilt the physical atomic weights at the cluster center, then represent
the remainder of the transform by the cluster's Newton operator. -/
def clusterAtoms (n : ℕ) (B : End n) (p a : ι → ℝ) (q : ℝ) : V n :=
  ∑ i, (p i*Real.exp (-(q*a i))) • (NormedSpace.exp ((-(q*a i)) • B) (unitVec n 0))

/-- At positive spacing `δ` this residual imposes double contacts at
`q*(1+j*δ)`. At spacing zero it imposes the confluent Taylor conditions. -/
def clusterResidual (k : ℕ) (C : ℝ) (z : ℝ × (ℝ × ((ι → ℝ) × (ι → ℝ)))) : V (2*k) :=
  let B := operator (2*k) z.1
  let q := z.2.1
  multiplier (2*k) 1 (C*q^2) B (clusterAtoms (2*k) B z.2.2.1 z.2.2.2 q) - unitVec (2*k) 0

theorem clusterResidual_smooth (k : ℕ) (C : ℝ) :
    ContDiff ℝ ⊤ (@clusterResidual ι _ k C) := by
  have he : ContDiff ℝ ⊤ (NormedSpace.exp : End (2*k) → End (2*k)) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  unfold clusterResidual clusterAtoms multiplier operator
  fun_prop

private theorem clusterAtoms_shift (n : ℕ) (p a : ι → ℝ) (q : ℝ) :
    clusterAtoms n (shift n) p a q = taylorVec n (laplace p (fun i => q*a i)) := by
  funext i
  simp only [taylorVec]
  unfold laplace
  rw [iteratedDeriv_fun_sum (by intro j _; fun_prop)]
  simp only [clusterAtoms,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,exp_shift_coordinate,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hh : iteratedDeriv i.val (fun x => p j*Real.exp (-(q*a j)*x)) 1 =
      p j * ((-(q*a j))^i.val*Real.exp (-(q*a j))) := by
    change iteratedDeriv i.val (fun x => p j • Real.exp (-(q*a j)*x)) 1 = _
    rw [iteratedDeriv_fun_const_smul_field,iteratedDeriv_exp_const_mul]
    simp only [smul_eq_mul,mul_one]
  rw [hh]
  ring

private theorem taylor_sub_one (n : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) :
    taylorVec n (fun x => f x-1) = taylorVec n f - unitVec n 0 := by
  rw [show (fun x => f x-1) = (fun x => f x+(-1)*(1:ℝ)) by funext x; ring,
    jet_add n _ _ hf (by fun_prop),jet_smul,jet_const_one]
  simp [sub_eq_add_neg]

/-- The smooth residual becomes exactly the Taylor vector of the physical
contact at zero spacing. -/
theorem clusterResidual_zero_spacing (k : ℕ) (C q : ℝ) (p a : ι → ℝ) :
    clusterResidual k C (0,q,p,a) =
      taylorVec (2*k) (contact p (fun i => q*a i) (C*q^2)) := by
  have hl : ContDiff ℝ ⊤ (laplace p (fun i => q*a i)) := by unfold laplace; fun_prop
  have hf : ContDiff ℝ ⊤ (fun x => (((1:ℝ)^2)⁻¹+(C*q^2)*x^2)*laplace p (fun i => q*a i) x) := by fun_prop
  unfold clusterResidual
  simp only [operator,zero_smul,add_zero,clusterAtoms_shift]
  rw [← jet_denominator (2*k) 1 (C*q^2) _ hl,← taylor_sub_one _ _ hf]
  congr 1
  funext x
  simp [contact]

private theorem clusterAtoms_eval {k j : ℕ} (hj : j<k) (δ q : ℝ) (p a : ι → ℝ) :
    let B := operator (2*k) δ
    let x := (j:ℝ)*δ
    let s := 1+x
    let A := clusterAtoms (2*k) B p a q
    value (2*k) δ x A = laplace p (fun i => q*a i) s ∧
    slope (2*k) δ x A =
      ∑ i, p i * (-(q*a i))*Real.exp (-(q*a i)*s) := by
  let x : ℝ := (j:ℝ)*δ
  have hterm (i : ι) : Real.exp (-(q*a i))*Real.exp (-(q*a i)*x) =
      Real.exp (-(q*a i)*(1+x)) := by rw [← Real.exp_add]; congr 1; ring
  simp only [clusterAtoms,map_sum,map_smul,smul_eq_mul,
    fun b => (eval_exponential hj δ b).1,fun b => (eval_exponential hj δ b).2,laplace]
  constructor
  · apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc,hterm]
  · apply Finset.sum_congr rfl
    intro i _
    rw [show p i*Real.exp (-(q*a i))*(Real.exp (-(q*a i)*x)*-(q*a i)) =
      p i* (-(q*a i))*(Real.exp (-(q*a i))*Real.exp (-(q*a i)*x)) by ring,hterm]

/-- Newton evaluation recovers the physical level and the physical first
derivative, rescaled by the cluster coordinate. -/
theorem clusterResidual_node_evaluation {k j : ℕ} (hj : j<k) (δ C q : ℝ) (p a : ι → ℝ)
    (ha : ∀ i, 0<a i) :
    let x := (j:ℝ)*δ
    let t := q*(1+x)
    let r := clusterResidual k C (δ,q,p,a)
    value (2*k) δ x r = contact p a C t ∧
    slope (2*k) δ x r = q*jet p a C 1 t := by
  let x : ℝ := (j:ℝ)*δ
  let s : ℝ := 1+x
  let B := operator (2*k) δ
  let V := clusterAtoms (2*k) B p a q
  let L := value (2*k) δ x
  let D := slope (2*k) δ x
  let U := C*q^2
  let r := clusterResidual k C (δ,q,p,a)
  have opL (v : ResetSpan.Newton.V (2*k)) : L (B v)=x*L v := (intertwines hj δ v).1
  have opD (v : ResetSpan.Newton.V (2*k)) : D (B v)=L v+x*D v := (intertwines hj δ v).2
  have st := initial_evaluation hj δ
  have ev := clusterAtoms_eval hj δ q p a
  let F := laplace p (fun i => q*a i)
  let F' (z : ℝ) := ∑ i, p i * (-(q*a i))*Real.exp (-(q*a i)*z)
  change L V=F s ∧ D V=F' s at ev
  change L (unitVec (2*k) 0)=1 ∧ D (unitVec (2*k) 0)=0 at st
  have vl : L r=(1+U*s^2)*F s-1 := by
    change L (multiplier (2*k) 1 U B V-unitVec (2*k) 0) = _
    simp only [multiplier,pow_two,add_apply,smul_apply,one_apply_eq_self,mul_apply_eq_comp,map_add,
      map_smul,smul_eq_mul,map_sub,opL,ev.1,st.1,one_mul,inv_one]
    dsimp [s]
    ring
  have vd : D r=(1+U*s^2)*F' s + 2*U*s*F s := by
    change D (multiplier (2*k) 1 U B V-unitVec (2*k) 0) = _
    simp only [multiplier,pow_two,add_apply,smul_apply,one_apply_eq_self,mul_apply_eq_comp,map_add,
      map_smul,smul_eq_mul,map_sub,opL,opD,ev.1,ev.2,st.2,one_mul,inv_one,sub_zero]
    dsimp [s]
    ring
  have hproj (z : ℝ) : contact p a C (q*z)=(1+U*z^2)*F z-1 := by
    simp only [F,contact,laplace]
    rw [show C*(q*z)^2 = U*z^2 by dsimp [U]; ring]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [show -a i*(q*z) = -(q*a i)*z by ring]
  have hF : HasDerivAt F (F' s) s := by
    unfold F F' laplace
    apply HasDerivAt.fun_sum
    intro i _
    convert (((hasDerivAt_id s).const_mul (-(q*a i))).exp).const_mul (p i) using 1
    · rfl
    · simp only [id_eq,mul_one]; ring
  change L r=contact p a C (q*s) ∧ D r=q*jet p a C 1 (q*s)
  refine ⟨vl.trans (hproj s).symm,?_⟩
  have d := ((contact_deriv p a ha C (q*s)).comp s ((hasDerivAt_id s).const_mul q))
  have rr : HasDerivAt (fun z => contact p a C (q*z)) (D r) s := by
    simp_rw [hproj]
    have hD := (((((hasDerivAt_id s).pow 2).const_mul U).const_add 1).mul hF).sub_const 1
    convert hD using 1
    · rfl
    · simp only [Pi.pow_apply,id_eq, Nat.cast_ofNat, Nat.reduceSub,pow_one,mul_one]
      linear_combination vd
  simpa only [mul_one,one_mul,mul_comm q] using rr.unique d

/-- A solution of the smooth cluster residual gives each displayed physical
double contact, even when there are more physical atoms than cluster indices. -/
theorem clusterResidual_implies_contacts {k j : ℕ} (hj : j<k) (δ C q : ℝ) (p a : ι → ℝ)
    (ha : ∀ i, 0<a i) (hq : 0<q)
    (h : clusterResidual k C (δ,q,p,a)=0) :
    let t := q*(1+(j:ℝ)*δ)
    contact p a C t = 0 ∧ jet p a C 1 t = 0 := by
  obtain ⟨hv,hd⟩ := clusterResidual_node_evaluation hj δ C q p a ha
  simp only [h,map_zero] at hv hd
  exact ⟨hv.symm,(mul_eq_zero.mp hd.symm).resolve_left hq.ne'⟩

end ResetSpan.Newton
