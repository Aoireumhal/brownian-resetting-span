import ResetSpan.SpanContactsNewton
import ResetSpan.Normalize
import Mathlib.Data.Finset.Sort

/-! The finite-jet implicit system for perturbing the outermost reset site. -/

noncomputable section
open scoped Topology
open Filter Set
namespace ResetSpan.Newton

abbrev ReductionState (m n l : ℕ) := (Fin (m+1) → ℝ) × ((Fin n → ℝ) × (Fin l → ℝ))

def variedSites {m n : ℕ} (a : Fin (m+1) → ℝ) (e : Fin n → Fin (m+1))
    (ε : ℝ) (v : Fin n → ℝ) (i : Fin (m+1)) : ℝ :=
  a i + (∑ j, if e j=i then v j else 0) + if i=Fin.last m then ε else 0

/-- Residual for normalizing the masses and splitting all contact clusters
while moving the last reset site by the independent parameter `ε`. -/
def clusterReductionResidual {m n l : ℕ} (a : Fin (m+1) → ℝ) (e : Fin n → Fin (m+1))
    (b : Fin l → ℕ) (C : ℝ) (t : (ℝ × ℝ) × ReductionState m n l) :
    ℝ × (∀ i : Fin l, V (2*b i)) :=
  ((∑ j, t.2.1 j), fun i => clusterResidual (b i) C
    (t.1.1,t.2.2.2 i,t.2.1,variedSites a e t.1.2 t.2.2.1)) -
    (1,0)

theorem clusterReductionResidual_smooth {m n l : ℕ} (a : Fin (m+1) → ℝ) (e : Fin n → Fin (m+1))
    (b : Fin l → ℕ) (C : ℝ) : ContDiff ℝ ⊤ (clusterReductionResidual a e b C) := by
  have hv : ContDiff ℝ ⊤ (fun v : ℝ × (Fin n → ℝ) => variedSites a e v.1 v.2) := by
    rw [contDiff_pi]
    intro i
    unfold variedSites
    have hs : ContDiff ℝ ⊤ (fun v : ℝ × (Fin n → ℝ) => ∑ j, if e j=i then v.2 j else 0) := by
      apply ContDiff.sum
      intro j _
      split <;> fun_prop
    have ht : ContDiff ℝ ⊤ (fun v : ℝ × (Fin n → ℝ) => if i=Fin.last m then v.1 else 0) := by
      split <;> fun_prop
    exact (contDiff_const.add hs).add ht
  have hc (i : Fin l) := @clusterResidual_smooth (Fin (m+1)) _ (b i) C
  unfold clusterReductionResidual
  apply ContDiff.sub _ contDiff_const
  apply ContDiff.prodMk
  · fun_prop
  · rw [contDiff_pi]
    intro i
    exact (hc i).comp (by fun_prop)

/-- A layout satisfying the prescribed confluent contact equations is the
zero-spacing base point of the splitting system. -/
theorem clusterReductionResidual_base {m n l : ℕ}
    (p a : Fin (m+1) → ℝ) (c : Fin l → ℝ) (e : Fin n → Fin (m+1))
    (b : Fin l → ℕ) (C : ℝ)
    (hs : ∑ i,p i=1)
    (hz : ∀ i j, j<2*b i → iteratedDeriv j (contact p a C) (c i)=0) :
    clusterReductionResidual a e b C ((0,0),(p,0,c))=0 := by
  apply sub_eq_zero.mpr
  apply Prod.ext
  · exact hs
  · funext i
    have hA : variedSites a e 0 0=a := by
      funext j
      simp [variedSites]
    change clusterResidual (b i) C (0,c i,p,variedSites a e 0 0)=0
    rw [hA,clusterResidual_zero_spacing]
    have ht : contact p (fun j => c i*a j) (C*(c i)^2) = fun q => contact p a C (c i*q) := by
      funext q
      simp only [contact,laplace]
      rw [show C*(c i)^2*q^2 = C*(c i*q)^2 by ring]
      congr 2
      apply Finset.sum_congr rfl
      intro j _
      rw [show -(c i*a j)*q = -a j*(c i*q) by ring]
    have hl : ContDiff ℝ ⊤ (laplace p a) := by unfold laplace; fun_prop
    have hC : ContDiff ℝ ⊤ (contact p a C) := by unfold contact; fun_prop
    funext j
    simp only [taylorVec,ht,iteratedDeriv_comp_const_mul (hC.of_le (by simp)),mul_one,hz i j j.isLt,
      mul_zero,zero_div,Pi.zero_apply]

theorem feasible_of_distinct_contact_family {m : ℕ} (hm : 0<m)
    {κ : Type*} [Fintype κ] (hcard : Fintype.card κ=m)
    (p a : Fin m → ℝ) (q : κ → ℝ) {d C : ℝ}
    (hd : 0<d) (hs : ∑ i,p i=1) (hp : ∀ i,0<p i) (ha : StrictMono a)
    {B : ℝ} (hb : ∀ i,1≤d*a i ∧ d*a i≤B)
    (hq : Function.Injective q) (hqpos : ∀ i,0<q i)
    (hcontact : ∀ i,contact p a C (q i)=0 ∧ jet p a C 1 (q i)=0) :
    feasible m B := by
  classical
  let X : Finset ℝ := Finset.univ.image q
  have hX : X.card=m := by simpa only [X,Finset.card_image_of_injective _ hq,Finset.card_univ]
  let x := X.orderEmbOfFin hX
  have hx (i : Fin m) : ∃ j, q j=x i := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (X.orderEmbOfFin_mem hX i)
    exact ⟨j,hj⟩
  exact feasible_of_contact_family hm p a x hd hs hp ha hb x.strictMono
    (fun i => by obtain ⟨j,hj⟩ := hx i; rw [← hj]; exact hqpos j)
    (fun i => by obtain ⟨j,hj⟩ := hx i; rw [← hj]; exact hcontact j)

theorem feasible_span_of_distinct_contacts {m : ℕ}
    {κ : Type*} [Fintype κ] (hcard : Fintype.card κ=m+1)
    (p a : Fin (m+1) → ℝ) (q : κ → ℝ) {C : ℝ}
    (hs : ∑ i,p i=1) (hp : ∀ i,0<p i) (ha : StrictMono a) (ha0 : 0<a 0)
    (hq : Function.Injective q) (hqpos : ∀ i,0<q i)
    (hcontact : ∀ i,contact p a C (q i)=0 ∧ jet p a C 1 (q i)=0) :
    feasible (m+1) (a (Fin.last m)/a 0) := by
  apply feasible_of_distinct_contact_family (Nat.zero_lt_succ m) hcard p a q (inv_pos.mpr ha0)
    hs hp ha ?_ hq hqpos hcontact
  intro i
  simp only [mul_comm (a 0)⁻¹,← div_eq_mul_inv]
  exact ⟨(one_le_div ha0).mpr (ha.monotone (Fin.zero_le i)),
    div_le_div_of_nonneg_right (ha.monotone (Fin.le_last i)) ha0.le⟩

/-- An invertible state derivative for the displayed residual yields strictly
smaller feasible spans when the outermost site is free. The hypothesis is
precisely the finite-dimensional Jacobian needed in a cluster reduction. -/
theorem smaller_feasible_of_cluster_state_derivative {m n l : ℕ} (hm : 0<m)
    (p a : Fin (m+1) → ℝ) (c : Fin l → ℝ) (e : Fin n → Fin (m+1))
    (b : Fin l → ℕ) (C : ℝ)
    (hp : ∀ i,0<p i) (ha : StrictMono a) (ha0 : 0<a 0)
    (hc : StrictMono c) (hcpos : ∀ i,0<c i)
    (he0 : ∀ j,e j≠0) (hel : ∀ j,e j≠Fin.last m)
    (hb : ∑ j,b j=m+1)
    (hR : clusterReductionResidual a e b C ((0,0),(p,0,c))=0)
    (hinv : (fderiv ℝ (clusterReductionResidual a e b C) ((0,0),(p,0,c)) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ReductionState m n l)).IsInvertible) :
    ∃ B<a (Fin.last m)/a 0, feasible (m+1) B := by
  let R := clusterReductionResidual a e b C
  let y : ReductionState m n l := (p,0,c)
  have hRdiff : ContDiffAt ℝ 1 R ((0,0),y) :=
    ((clusterReductionResidual_smooth a e b C).of_le (by simp)).contDiffAt
  let g : ℝ × ℝ → ReductionState m n l := hRdiff.implicitFunction one_ne_zero hinv
  have hg : ContDiffAt ℝ 1 g (0,0) := hRdiff.contDiffAt_implicitFunction one_ne_zero hinv
  have hg0 : g (0,0)=y := hRdiff.implicitFunction_apply_self one_ne_zero hinv
  have hgres : ∀ᶠ v in 𝓝 (0,0), R (v,g v)=0 := by
    filter_upwards [hRdiff.eventually_apply_implicitFunction one_ne_zero hinv] with v hv
    exact hv.trans hR
  let line (t : ℝ) : ℝ × ℝ := (t,-t)
  have line0 : line 0=(0,0) := by simp [line]
  have hline : Tendsto line (𝓝 0) (𝓝 (0,0)) := by simpa [line0] using
    (show Continuous line by unfold line; fun_prop).tendsto 0
  have ht : Tendsto (fun t => g (line t)) (𝓝 0) (𝓝 y) := by
    simpa only [hg0,Function.comp_def] using hg.continuousAt.tendsto.comp hline
  let P (t : ℝ) : Fin (m+1) → ℝ := (g (line t)).1
  let A (t : ℝ) : Fin (m+1) → ℝ := variedSites a e (-t) (g (line t)).2.1
  let W (t : ℝ) : Fin l → ℝ := (g (line t)).2.2
  let Q (t : ℝ) (i : Σ j,Fin (b j)) : ℝ := W t i.1*(1+(i.2.val:ℝ)*t)
  have hP (i : Fin (m+1)) : Tendsto (fun t => P t i) (𝓝 0) (𝓝 (p i)) := by
    have hh : Continuous (fun z : ReductionState m n l => z.1 i) := by fun_prop
    exact (hh.tendsto y).comp ht
  have hW (i : Fin l) : Tendsto (fun t => W t i) (𝓝 0) (𝓝 (c i)) := by
    have hh : Continuous (fun z : ReductionState m n l => z.2.2 i) := by fun_prop
    exact (hh.tendsto y).comp ht
  have hA (i : Fin (m+1)) : Tendsto (fun t => A t i) (𝓝 0) (𝓝 (a i)) := by
    have hvar : Continuous (fun v : ℝ × ReductionState m n l => variedSites a e (-v.1) v.2.2.1 i) := by
      unfold variedSites
      have hs : Continuous (fun v : ℝ × ReductionState m n l =>
          ∑ j, if e j=i then v.2.2.1 j else 0) := by
        apply continuous_finsetSum
        intro j _
        split <;> fun_prop
      have he : Continuous (fun v : ℝ × ReductionState m n l =>
          if i=Fin.last m then -v.1 else 0) := by split <;> fun_prop
      exact (continuous_const.add hs).add he
    have hf := (hvar.tendsto (0,y)).comp (tendsto_id.prodMk_nhds ht)
    simpa [variedSites,y,A,Function.comp_def] using hf
  have hQ (i : Σ j,Fin (b j)) : Tendsto (fun t => Q t i) (𝓝 0) (𝓝 (c i.1)) := by
    have h0 := (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0))
    have h1 := (tendsto_const_nhds (x:=(1:ℝ))).add (h0.const_mul (i.2.val:ℝ))
    simpa [Q] using (hW i.1).mul h1
  have hp' : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0<P t i :=
    eventually_all.mpr fun i => (hP i).eventually (Ioi_mem_nhds (hp i))
  have ha' : ∀ᶠ t in 𝓝 (0:ℝ), StrictMono (A t) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i<j
    · have hsub := (hA j).sub (hA i)
      filter_upwards [hsub.eventually (Ioi_mem_nhds (sub_pos.mpr (ha h)))] with t ht _
      exact sub_pos.mp ht
    · exact Eventually.of_forall fun _ ht => (h ht).elim
  have hW' : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0<W t i :=
    eventually_all.mpr fun i => (hW i).eventually (Ioi_mem_nhds (hcpos i))
  have hcross : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j : Σ j,Fin (b j), i.1≠j.1 → Q t i≠Q t j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i.1≠j.1
    · have hsub := (hQ i).sub (hQ j)
      filter_upwards [hsub.eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr (hc.injective.ne h)))] with t ht _
      exact sub_ne_zero.mp ht
    · exact Eventually.of_forall fun _ ht => (h ht).elim
  have hnear := (hline.eventually hgres).and (hp'.and (ha'.and (hW'.and hcross)))
  obtain ⟨r,hr,hrnear⟩ := Metric.eventually_nhds_iff.mp hnear
  let t := r/2
  have htpos : 0<t := by dsimp [t]; positivity
  obtain ⟨hzero,hPpos,hAstr,hWpos,hcross'⟩ := hrnear (y:=t)
    (by rw [Real.dist_eq,sub_zero,abs_of_pos htpos]; dsimp [t]; linarith)
  have hsites0 : A t 0=a 0 := by
    have h0 : (0:Fin (m+1))≠Fin.last m := by
      intro he
      have hv := congrArg Fin.val he
      simp at hv
      omega
    simp [A,variedSites,he0,h0]
  have hsitesLast : A t (Fin.last m)=a (Fin.last m)-t := by
    simp [A,variedSites,hel,sub_eq_add_neg]
  have hsum : ∑ i,P t i=1 := by
    have h₁ := congrArg Prod.fst (sub_eq_zero.mp hzero)
    simpa [R,clusterReductionResidual,line,P] using h₁
  have hcer (i : Fin l) : clusterResidual (b i) C (t,W t i,P t,A t)=0 := by
    have h₂ := congrFun (congrArg Prod.snd (sub_eq_zero.mp hzero)) i
    exact h₂
  have hcard : Fintype.card (Σ j,Fin (b j))=m+1 := by simpa using hb
  have hqpos (i : Σ j,Fin (b j)) : 0<Q t i := by dsimp [Q]; positivity [hWpos i.1]
  have hq_inj : Function.Injective (Q t) := by
    intro i j hij
    by_cases h : i.1=j.1
    · obtain ⟨i,v⟩ := i
      obtain ⟨j,w⟩ := j
      simp only at h
      subst j
      have he := mul_left_cancel₀ (hWpos i).ne' hij
      have hh : (v.val:ℝ)*t = (w.val:ℝ)*t := by linarith
      have hc := mul_right_cancel₀ htpos.ne' hh
      have hv : v=w := Fin.ext (by exact_mod_cast hc)
      subst w
      rfl
    · exact (hcross' i j h hij).elim
  have hcont (i : Σ j,Fin (b j)) : contact (P t) (A t) C (Q t i)=0 ∧
      jet (P t) (A t) C 1 (Q t i)=0 :=
    clusterResidual_implies_contacts i.2.isLt t C (W t i.1) (P t) (A t)
      (fun j => ha0.trans_le (hsites0 ▸ hAstr.monotone (Fin.zero_le j))) (hWpos i.1) (hcer i.1)
  refine ⟨A t (Fin.last m)/A t 0,?_ ,
    feasible_span_of_distinct_contacts hcard (P t) (A t) (Q t) hsum hPpos hAstr
      (by rwa [hsites0]) hq_inj hqpos hcont⟩
  rw [hsites0,hsitesLast]
  exact div_lt_div_of_pos_right (sub_lt_self _ htpos) ha0

end ResetSpan.Newton
