import ResetSpan.SpanContactsReductionRank
import ResetSpan.SpanContactsDerivatives

/-! The geometric decrease of span when at least three exact contact clusters coexist. -/

noncomputable section
open scoped Topology
namespace ResetSpan.Newton

abbrev ReductionOutput {l : ℕ} (b : Fin l → ℕ) :=
  ℝ × (∀ i : Fin l, V (2*b i))

def reductionStateDerivative {m n l : ℕ}
    (p a : Fin (m+1) → ℝ) (c : Fin l → ℝ) (e : Fin n → Fin (m+1)) (b : Fin l → ℕ)
    (C : ℝ) : ReductionState m n l →L[ℝ] ReductionOutput b :=
  fderiv ℝ (clusterReductionResidual a e b C) ((0,0),(p,0,c)) ∘L
    ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ReductionState m n l)

private theorem along_state {m n l : ℕ}
    (p a : Fin (m+1) → ℝ) (c : Fin l → ℝ) (e : Fin n → Fin (m+1)) (b : Fin l → ℕ)
    (C : ℝ) (z : ReductionState m n l) (Q : ReductionOutput b →L[ℝ] ℝ) :
    HasDerivAt (fun t : ℝ => Q (clusterReductionResidual a e b C ((0,0),(p,0,c)+t • z)))
      (Q (reductionStateDerivative p a c e b C z)) 0 := by
  let y : ReductionState m n l := (p,0,c)
  let f := clusterReductionResidual a e b C
  let E := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ReductionState m n l)
  have h := ((clusterReductionResidual_smooth a e b C).differentiable (by simp) ((0,0),y)).hasFDerivAt
  have he : HasDerivAt (fun t : ℝ => ((0,0),y+t • z)) (E z) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => y+t • z) z 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).smul_const z).const_add y)
    exact (hasDerivAt_const (0:ℝ) (0,0)).prodMk h1
  have hv := h.comp_hasDerivAt_of_eq 0 he (by simp)
  exact Q.hasFDerivAt.comp_hasDerivAt 0 hv

private theorem first_row {m n l : ℕ}
    (p a : Fin (m+1) → ℝ) (c : Fin l → ℝ) (e : Fin n → Fin (m+1)) (b : Fin l → ℕ)
    (C : ℝ) (z : ReductionState m n l) :
    (reductionStateDerivative p a c e b C z).1 = ∑ i,z.1 i := by
  let Q := ContinuousLinearMap.fst ℝ ℝ (∀ i : Fin l, V (2*b i))
  have h1 := along_state p a c e b C z Q
  have h2 : HasDerivAt (fun t : ℝ => (∑ i, (p i+t*z.1 i))-1) (∑ i,z.1 i) 0 := by
    apply HasDerivAt.sub_const
    apply HasDerivAt.fun_sum
    intro i _
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const (z.1 i)).const_add (p i))
  exact h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => by
    simp [Q,clusterReductionResidual])))

private def clusterRow {l : ℕ} (b : Fin l → ℕ) (i : Fin l) (j : Fin (2*b i)) :
    ReductionOutput b →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (2*b i) => ℝ) j) ∘L
    (ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ ℝ (∀ i : Fin l, V (2*b i)))

private def shiftDir {m n : ℕ} (e : Fin n → Fin (m+1)) (v : Fin n → ℝ) (i : Fin (m+1)) : ℝ :=
  ∑ j, if e j=i then v j else 0

private theorem atom_variation_eq {m n l : ℕ} (p a : Fin (m+1) → ℝ)
    (e : Fin n → Fin (m+1)) (z : ReductionState m n l) (q s : ℝ) :
    (∑ i, (z.1 i-p i*(q*shiftDir e z.2.1 i)*s)*Real.exp (-(q*a i)*s)) =
      reductionVariation p a e z (q*s) := by
  rw [reductionVariation_eq_sum]
  simp_rw [show ∀ i, -(q*a i)*s = -a i*(q*s) from fun i => by ring,sub_mul,
    Finset.sum_sub_distrib,sub_eq_add_neg,neg_mul,← Finset.sum_neg_distrib]
  congr 1
  calc
    ∑ i, -(p i*(q*shiftDir e z.2.1 i)*s*Real.exp (-(a i*(q*s)))) =
        ∑ i, shiftDir e z.2.1 i * (-(p i)*(q*s*Real.exp (-(a i*(q*s))))) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ j, ∑ i, (if e j=i then z.2.1 j else 0) *
        (-(p i)*(q*s*Real.exp (-(a i*(q*s))))) := by
      simp only [shiftDir,Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single (e j)]
      · rw [ite_eq_left rfl]; ring
      · intro i _ hi
        simp [Ne.symm hi]
      · simp

private theorem atoms_row {m n l : ℕ}
    (p a : Fin (m+1) → ℝ) (c : Fin l → ℝ) (e : Fin n → Fin (m+1)) (b : Fin l → ℕ)
    (C : ℝ) (z : ReductionState m n l) (i : Fin l) (j : Fin (2*b i)) :
    (reductionStateDerivative p a c e b C (z.1,z.2.1,0)).2 i j =
      taylorVec (2*b i) (fun s => (1+C*(c i*s)^2)*reductionVariation p a e z (c i*s)) j := by
  let Q := clusterRow b i j
  have h1 := along_state p a c e b C (z.1,z.2.1,0) Q
  have ha := clusterResidual_atoms_derivative (k:=b i) C (c i) p a z.1 (shiftDir e z.2.1)
  have h2 := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (2*b i) => ℝ) j)
    |>.hasFDerivAt.comp_hasDerivAt 0 ha
  have he (t : ℝ) : variedSites a e 0 (t • z.2.1) = fun i => a i+t*shiftDir e z.2.1 i := by
    funext i
    simp [variedSites,shiftDir,Finset.mul_sum,mul_ite]
  have hfun : (fun s => (1+C*(c i)^2*s^2) *
      ∑ u, (z.1 u-p u*(c i*shiftDir e z.2.1 u)*s)*Real.exp (-(c i*a u)*s)) =
      fun s => (1+C*(c i*s)^2)*reductionVariation p a e z (c i*s) := by
    funext s
    rw [atom_variation_eq p a e z (c i) s]
    congr 1
    ring
  have hd := h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => by
    simp [Q,clusterRow,clusterReductionResidual,he]
    rfl)))
  exact hfun ▸ hd

private theorem center_row {m n l : ℕ}
    (p a : Fin (m+1) → ℝ) (c : Fin l → ℝ) (e : Fin n → Fin (m+1)) (b : Fin l → ℕ)
    (C : ℝ) (z : ReductionState m n l) (i : Fin l) (j : Fin (2*b i))
    (hz : iteratedDeriv j.val (contact p a C) (c i)=0) :
    (reductionStateDerivative p a c e b C (0,0,z.2.2)).2 i j =
      ((c i)^j.val * iteratedDeriv (j.val+1) (contact p a C) (c i) / (j.val.factorial:ℝ))*z.2.2 i := by
  let Q := clusterRow b i j
  have h1 := along_state p a c e b C (0,0,z.2.2) Q
  have h2 := clusterResidual_center_derivative C (c i) (z.2.2 i) p a j hz
  have hv : variedSites a e 0 0=a := by funext i; simp [variedSites]
  exact h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => by
    simp [Q,clusterRow,clusterReductionResidual,hv])))

theorem physical_state_invertible {m n l : ℕ}
    (p a : Fin (m+1) → ℝ) (c : Fin l → ℝ) (e : Fin n → Fin (m+1)) (b : Fin l → ℕ)
    (C : ℝ) (hC : 0<C)
    (hp : ∀ i,0<p i) (ha : Function.Injective a) (he : Function.Injective e)
    (hc : StrictMono c) (hcpos : ∀ i,0<c i) (hb : ∀ i,0<b i)
    (hcount : ∑ i,b i=m+1) (hdim : n+l=m+2)
    (hz : ∀ i j, j<2*b i → iteratedDeriv j (contact p a C) (c i)=0)
    (hztop : ∀ i, iteratedDeriv (2*b i) (contact p a C) (c i)≠0) :
    (reductionStateDerivative p a c e b C).IsInvertible := by
  let T := reductionStateDerivative p a c e b C
  apply clusterReductionMap_invertible_of_kernel_conditions p a c e b hp ha he hc hcpos hb hcount hdim T
  · intro z hker
    have hnorm := first_row p a c e b C z
    change (T z).1=∑ i,z.1 i at hnorm
    rw [hker,Prod.fst_zero] at hnorm
    constructor
    · simpa [reductionVariation_eq_sum] using hnorm.symm
    intro i j hj
    let H := reductionVariation p a e z
    let G (x : ℝ) := (1+C*x^2)*H x
    have hH : ContDiff ℝ ⊤ H := by
      rw [show H = (fun x => (∑ i,z.1 i*Real.exp (-a i*x)) +
        ∑ j, (-(p (e j))*z.2.1 j)*(x*Real.exp (-a (e j)*x))) from
          funext (reductionVariation_eq_sum p a e z)]
      fun_prop
    have hG : ContDiff ℝ ⊤ G := by unfold G; fun_prop
    have hfactor : ∀ x : ℝ, 0<1+C*x^2 := fun _ => by positivity
    let I (x : ℝ) := (1+C*x^2)⁻¹
    have hI : ContDiff ℝ ⊤ I := by
      unfold I
      exact (by fun_prop : ContDiff ℝ ⊤ (fun x : ℝ => 1+C*x^2)).inv (fun x => (hfactor x).ne')
    have hprod : H=G*I := by
      funext x
      simp only [G,I,Pi.mul_apply]
      field_simp [(hfactor x).ne']
    change iteratedDeriv j H (c i)=0
    nth_rw 1 [hprod]
    apply mul_iteratedDeriv_eq_zero (hG.of_le (by simp)).contDiffAt (hI.of_le (by simp)).contDiffAt
    intro r hr
    let J : Fin (2*b i) := ⟨r,by omega⟩
    have hA := atoms_row p a c e b C z i J
    have hQ := center_row p a c e b C z i J (hz i r J.isLt)
    have hr1 : r+1<2*b i := by omega
    simp only [J,hz i (r+1) hr1,mul_zero,zero_div,zero_mul] at hQ
    have hdecomp : (z.1,z.2.1,(0:Fin l → ℝ))+(0,0,z.2.2) = z := by simp
    have hrow := congrArg (clusterRow b i J) (show T ((z.1,z.2.1,0)+(0,0,z.2.2))=0 by rwa [hdecomp])
    simp only [map_add,map_zero] at hrow
    change (T (z.1,z.2.1,0)).2 i J + (T (0,0,z.2.2)).2 i J=0 at hrow
    rw [hQ,add_zero,hA] at hrow
    change taylorVec (2*b i) (fun s => G (c i*s)) J=0 at hrow
    rw [taylorVec,iteratedDeriv_comp_const_mul (hG.of_le (by simp))] at hrow
    simp only [mul_one] at hrow
    exact (mul_eq_zero.mp (((div_eq_zero_iff).mp hrow).resolve_right (by positivity))).resolve_left
      (pow_ne_zero _ (hcpos i).ne')
  · intro z hker hpz haz
    funext i
    let J : Fin (2*b i) := ⟨2*b i-1,by have := hb i; omega⟩
    have hJ : J.val+1=2*b i := by dsimp [J]; have := hb i; omega
    have hze : (0,0,z.2.2)=z := Prod.ext hpz.symm (Prod.ext haz.symm rfl)
    have hz' : T (0,0,z.2.2)=0 := hze ▸ hker
    have hrow := congrArg (clusterRow b i J) hz'
    change (T (0,0,z.2.2)).2 i J=0 at hrow
    rw [center_row p a c e b C z i J (hz i J.val J.isLt),hJ] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left
      (div_ne_zero (mul_ne_zero (pow_ne_zero _ (hcpos i).ne') (hztop i)) (by positivity))

/-- Three or more saturated clusters allow a positive-spacing deformation
with strictly smaller spatial span. -/
theorem smaller_feasible_of_three_clusters {m l : ℕ}
    (p a : Fin (m+1) → ℝ) (c : Fin l → ℝ) (b : Fin l → ℕ) (C : ℝ)
    (hp : ∀ i,0<p i) (ha : StrictMono a) (ha0 : 0<a 0)
    (hc : StrictMono c) (hcpos : ∀ i,0<c i) (hC : 0<C)
    (hs : ∑ i,p i=1) (hb : ∀ i,0<b i) (hcount : ∑ i,b i=m+1) (hl : 3≤l)
    (hz : ∀ i j, j<2*b i → iteratedDeriv j (contact p a C) (c i)=0)
    (hztop : ∀ i, iteratedDeriv (2*b i) (contact p a C) (c i)≠0) :
    ∃ B<a (Fin.last m)/a 0, feasible (m+1) B := by
  have hL : l≤m+1 := by
    rw [← hcount]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Nat.succ_le_of_lt (hb i))
  let n := m+2-l
  let e (j : Fin n) : Fin (m+1) := ⟨j.val+1,by dsimp [n] at *; have := j.isLt; omega⟩
  have he : Function.Injective e := fun i j h => Fin.ext (by
    have h' := congrArg Fin.val h
    dsimp [e] at h'
    omega)
  have he0 (j : Fin n) : e j≠0 := by
    intro h
    have h' := congrArg Fin.val h
    dsimp [e] at h'
    omega
  have hel (j : Fin n) : e j≠Fin.last m := by
    intro h
    have h' := congrArg Fin.val h
    dsimp [e] at h'
    have hj := j.isLt
    dsimp [n] at hj
    omega
  exact smaller_feasible_of_cluster_state_derivative (by omega) p a c e b C hp ha ha0
    hc hcpos he0 hel hcount (clusterReductionResidual_base p a c e b C hs hz)
    (physical_state_invertible p a c e b C hC hp ha.injective he hc hcpos hb hcount
      (by dsimp [n]; omega) hz hztop)

end ResetSpan.Newton
