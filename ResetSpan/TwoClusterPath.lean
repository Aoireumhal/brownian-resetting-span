import ResetSpan.SpanContactsReduction
import ResetSpan.TwoClusterPathData
import ResetSpan.SpanContactsHermite

/-! A one-parameter splitting of two contact clusters. The spacings are
linear and cubic so that only the slow cluster contributes at second order. -/

noncomputable section
open Filter Set
open scoped Topology
namespace ResetSpan.Newton

private theorem spacing_smooth (i : Fin 2) : ContDiff ℝ ⊤ (twoClusterSpacing i) := by
  unfold twoClusterSpacing
  by_cases hi : i=0 <;> simp only [hi,ite_true,ite_false] <;> fun_prop

private def splitAnchor (b : ℕ) (u h : ℝ) := u-((b:ℝ)-1)/2*h

private def centeredResidual {m : ℕ} (a : Fin (m+1) → ℝ) (b : Fin 2 → ℕ) (C : ℝ)
    (z : ℝ × ReductionState m m 2) : ℝ × (∀ i : Fin 2, V (2*b i)) :=
  ((∑ j,z.2.1 j),fun i =>
    let s := twoClusterSpacing i z.1
    let q := splitAnchor (b i) (z.2.2.2 i) s
    clusterResidual (b i) C (s/q,q,z.2.1,variedSites a Fin.succ 0 z.2.2.1)) - (1,0)

private theorem varied_smooth {m : ℕ} (a : Fin (m+1) → ℝ) :
    ContDiff ℝ ⊤ (variedSites a Fin.succ 0) := by
  apply contDiff_pi.mpr
  intro i
  unfold variedSites
  have h (j : Fin m) : ContDiff ℝ ⊤ (fun v : Fin m → ℝ => if j.succ=i then v j else 0) := by
    split <;> fun_prop
  exact (contDiff_const.add (ContDiff.sum (fun j _ => h j))).add contDiff_const

private theorem centeredResidual_smooth {m : ℕ} (a p : Fin (m+1) → ℝ) (b : Fin 2 → ℕ)
    (c : Fin 2 → ℝ) (hc : ∀ i,0<c i) (C : ℝ) :
    ContDiffAt ℝ ⊤ (centeredResidual a b C) ((0:ℝ),(p,0,c)) := by
  unfold centeredResidual
  apply ContDiffAt.sub _ contDiffAt_const
  apply ContDiffAt.prodMk
  · fun_prop
  · apply contDiffAt_pi.mpr
    intro i
    have hs := (spacing_smooth i).comp
      (contDiff_fst : ContDiff ℝ ⊤ (@Prod.fst ℝ (ReductionState m m 2)))
    have hq : ContDiff ℝ ⊤ (fun z : ℝ × ReductionState m m 2 =>
        splitAnchor (b i) (z.2.2.2 i) (twoClusterSpacing i z.1)) := by
      unfold splitAnchor
      exact ContDiff.sub (by fun_prop) (contDiff_const.mul hs)
    apply (clusterResidual_smooth (ι:=Fin (m+1)) (b i) C).contDiffAt.comp
    apply ContDiffAt.prodMk
    · exact hs.contDiffAt.div hq.contDiffAt (by simpa [splitAnchor] using (hc i).ne')
    · apply ContDiffAt.prodMk hq.contDiffAt
      apply ContDiffAt.prodMk (by fun_prop)
      exact (varied_smooth a).contDiffAt.comp _ (by fun_prop)

private theorem centered_at_zero {m : ℕ} (a : Fin (m+1) → ℝ) (b : Fin 2 → ℕ) (C : ℝ)
    (z : ReductionState m m 2) :
    centeredResidual a b C (0,z) = clusterReductionResidual a Fin.succ b C ((0,0),z) := by
  simp [centeredResidual,clusterReductionResidual,splitAnchor]

private theorem spacing_neg (i : Fin 2) (t : ℝ) :
    twoClusterSpacing i (-t) = -twoClusterSpacing i t := by
  unfold twoClusterSpacing
  split <;> ring

private theorem spacing_ne {t : ℝ} (ht : t≠0) (i : Fin 2) : twoClusterSpacing i t ≠ 0 := by
  unfold twoClusterSpacing; split <;> positivity

private theorem centered_single_reflect {k : ℕ} {ι : Type*} [Fintype ι]
    (q s C : ℝ) (p A : ι → ℝ) (hs : s≠0) (ha : ∀ i,0<A i)
    (hplus : 0<splitAnchor k q s) (hminus : 0<splitAnchor k q (-s))
    (hrow : clusterResidual k C (s/splitAnchor k q s,splitAnchor k q s,p,A)=0) :
    clusterResidual k C ((-s)/splitAnchor k q (-s),splitAnchor k q (-s),p,A)=0 := by
  let u := splitAnchor k q (-s)
  have hne : (-s)/u≠0 := div_ne_zero (neg_ne_zero.mpr hs) hminus.ne'
  apply contacts_imply_clusterResidual (k:=k) (C:=C) (q:=u) (δ:=(-s)/u) hne p A ha
  intro j
  have he : u*(1+(j.val:ℝ)*((-s)/u))=q+s*centeredOffset j.rev := by
    rw [mul_add,mul_one,show u*((j.val:ℝ)*((-s)/u))=(j.val:ℝ)*(-s) by
      field_simp [(show u≠0 from hminus.ne')]]
    rw [centeredOffset_rev]
    dsimp [u,splitAnchor,centeredOffset]
    ring
  change contact p A C (u*(1+(j.val:ℝ)*((-s)/u)))=0 ∧ jet p A C 1 (u*(1+(j.val:ℝ)*((-s)/u)))=0
  rw [he]
  exact centeredCluster_contacts (k:=k) C q s p A ha hplus hrow j.rev

private theorem residual_reflect {m : ℕ} (a : Fin (m+1) → ℝ) (b : Fin 2 → ℕ) (C t : ℝ)
    (z : ReductionState m m 2) (hsite : ∀ j,0<variedSites a Fin.succ 0 z.2.1 j)
    (hplus : ∀ i,0<splitAnchor (b i) (z.2.2 i) (twoClusterSpacing i t))
    (hminus : ∀ i,0<splitAnchor (b i) (z.2.2 i) (twoClusterSpacing i (-t)))
    (hz : centeredResidual a b C (t,z)=0) : centeredResidual a b C (-t,z)=0 := by
  by_cases ht : t=0
  · subst t; rwa [neg_zero]
  unfold centeredResidual at hz ⊢
  rw [sub_eq_zero] at hz ⊢
  refine Prod.ext ?_ ?_
  · have hn := congrArg (fun v : ℝ × (∀ j : Fin 2,V (2*b j)) => v.1) hz
    change (∑ j,z.1 j) = 1 at hn ⊢
    exact hn
  funext i
  dsimp only
  rw [spacing_neg]
  have hrow := congrArg (fun v : ℝ × (∀ j : Fin 2,V (2*b j)) => v.2 i) hz
  exact centered_single_reflect (z.2.2 i) (twoClusterSpacing i t) C z.1
    (variedSites a Fin.succ 0 z.2.1) (spacing_ne ht i) hsite (hplus i)
    (by simpa only [spacing_neg] using hminus i) hrow

theorem twoClusterPath_of_invertible {m : ℕ} (p a : Fin (m+1) → ℝ) (b : Fin 2 → ℕ)
    (c : Fin 2 → ℝ) (hc : ∀ i,0<c i) (ha : ∀ i,0<a i) (C : ℝ)
    (hbase : clusterReductionResidual a Fin.succ b C ((0,0),(p,0,c))=0)
    (hinv : (fderiv ℝ (clusterReductionResidual a Fin.succ b C) ((0,0),(p,0,c)) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ReductionState m m 2)).IsInvertible) :
    Nonempty (TwoClusterPath p a b c C) := by
  let y : ReductionState m m 2 := (p,0,c)
  let R := centeredResidual a b C
  have hd : ContDiffAt ℝ ⊤ R (0,y) := centeredResidual_smooth a p b c hc C
  have heq : (fun z => R (0,z)) = fun z => clusterReductionResidual a Fin.succ b C ((0,0),z) :=
    funext (centered_at_zero a b C)
  have hd1 := hd.differentiableAt (by simp) |>.hasFDerivAt
  have hd2 := (clusterReductionResidual_smooth a Fin.succ b C).differentiable (by simp) ((0,0),y)
  have h1 := hd1.comp y (hasFDerivAt_prodMk_right (𝕜:=ℝ) (0:ℝ) y)
  have h2 := hd2.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜:=ℝ) ((0,0):ℝ×ℝ) y)
  change HasFDerivAt (fun z => R (0,z)) _ y at h1
  rw [heq] at h1
  have hi : (fderiv ℝ R (0,y) ∘L ContinuousLinearMap.inr ℝ ℝ _).IsInvertible := by
    rw [h1.unique h2]
    exact hinv
  let g := hd.implicitFunction (by simp) hi
  have hg : ContDiffAt ℝ ⊤ g 0 := hd.contDiffAt_implicitFunction (by simp) hi
  have hg0 : g 0=y := hd.implicitFunction_apply_self (by simp) hi
  have hres : ∀ᶠ t in 𝓝 0,R (t,g t)=0 := by
    filter_upwards [hd.eventually_apply_implicitFunction (by simp) hi] with t ht
    exact (ht.trans (centered_at_zero a b C y)).trans hbase
  let P := fun t : ℝ => (g t).1
  let V := fun t : ℝ => variedSites a Fin.succ 0 (g t).2.1
  let Q := fun t : ℝ => (g t).2.2
  have hV : ContDiffAt ℝ ⊤ V 0 := (varied_smooth a).contDiffAt.comp _ hg.snd.fst
  have hV0 : V 0 = a := by ext j; simp [V,hg0,y,variedSites]
  have hQ0 : Q 0 = c := by simp [Q,hg0,y]
  have hsite : ∀ᶠ t in 𝓝 0,∀ i,0<V t i := by
      apply eventually_all.mpr
      intro i
      exact ((continuous_apply i).continuousAt.comp hV.continuousAt).eventually
        (lt_mem_nhds (by simpa [hV0] using ha i))
  have hsplitAnchor : ∀ᶠ t in 𝓝 0, ∀ i, 0 < splitAnchor (b i) (Q t i) (twoClusterSpacing i t) := by
      apply eventually_all.mpr
      intro i
      have hq : ContinuousAt (fun t => Q t i) 0 :=
        (continuous_apply i).continuousAt.comp hg.snd.snd.continuousAt
      have h : ContinuousAt (fun t => splitAnchor (b i) (Q t i) (twoClusterSpacing i t)) 0 :=
        hq.sub (continuousAt_const.mul (spacing_smooth i).continuous.continuousAt)
      exact h.eventually (lt_mem_nhds (by simpa [splitAnchor,hQ0] using hc i))
  have hminus : ∀ᶠ t in 𝓝 0, ∀ i, 0<splitAnchor (b i) (Q t i) (twoClusterSpacing i (-t)) := by
    apply eventually_all.mpr
    intro i
    have hq : ContinuousAt (fun t => Q t i) 0 :=
      (continuous_apply i).continuousAt.comp hg.snd.snd.continuousAt
    have hneg : Continuous (fun t : ℝ => twoClusterSpacing i (-t)) :=
      (spacing_smooth i).continuous.comp continuous_neg
    have h : ContinuousAt (fun t => splitAnchor (b i) (Q t i) (twoClusterSpacing i (-t))) 0 :=
      hq.sub (continuousAt_const.mul hneg.continuousAt)
    exact h.eventually (lt_mem_nhds (by simpa [splitAnchor,hQ0] using hc i))
  have hpair : Tendsto (fun t : ℝ => (-t,g t)) (𝓝 0) (𝓝 (0,y)) := by
    simpa only [neg_zero,hg0] using
      (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto.prodMk_nhds hg.continuousAt.tendsto
  have heven : ∀ᶠ t in 𝓝 0,g (-t)=g t := by
    filter_upwards [hpair.eventually (hd.eventually_apply_eq_iff_implicitFunction (by simp) hi),
        hres,hsite,hsplitAnchor,hminus] with t huniq hr hs hplus hmin
    apply huniq.mp
    exact (residual_reflect a b C t (g t) hs hplus hmin hr).trans
      ((centered_at_zero a b C y).trans hbase).symm
  refine ⟨⟨P,V,Q,hg.fst,hV,hg.snd.snd,by simp [P,hg0,y],hV0,hQ0,
    fun t => by simp [V,variedSites],?_,?_,?_⟩⟩
  · filter_upwards [heven] with t ht
    simp only [P,V,Q,ht,and_self]
  · filter_upwards [hres] with t ht
    exact congrArg Prod.fst (sub_eq_zero.mp ht)
  · filter_upwards [hres,hsite,hsplitAnchor] with t h hs hb
    intro i j
    apply centeredCluster_contacts C _ _ _ _ hs (hb i) _ j
    exact congrFun (congrArg Prod.snd (sub_eq_zero.mp h)) i

end ResetSpan.Newton
