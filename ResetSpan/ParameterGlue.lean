import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ResetSpan

/-- A solution germ which remains continuous and satisfies the relation
    throughout a neighborhood. This condition itself is open in x. -/
def HasLocalSection {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (A : X → Z → Prop) (x : X) :=
  ∃ g : X → Z, ∀ᶠ y in 𝓝 x, ContinuousAt g y ∧ A y (g y)

theorem localSection_eventually {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {A : X → Z → Prop} {x : X} (hx : HasLocalSection A x) :
    ∀ᶠ y in 𝓝 x, HasLocalSection A y := by
  obtain ⟨g,hg⟩ := hx
  filter_upwards [eventually_eventually_nhds.mpr hg] with y hy
  exact ⟨g,hy⟩

/-- A C¹ residual with an invertible state derivative supplies local solution
    sections taking their graphs inside any prescribed open admissible set. -/
theorem localSection_of_implicit
    {E Z F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (R : E × Z → F) (U : Set (E × Z)) (hU : IsOpen U) {x : E} {z : Z}
    (hxz : (x,z) ∈ U) (zero : R (x,z)=0) (dR : ContDiffAt ℝ 1 R (x,z))
    (inv : (fderiv ℝ R (x,z) ∘L ContinuousLinearMap.inr ℝ E Z).IsInvertible) :
    HasLocalSection (fun u y => (u,y)∈U ∧ R (u,y)=0) x := by
  let g : E → Z := dR.implicitFunction one_ne_zero inv
  have hg : ContDiffAt ℝ 1 g x := dR.contDiffAt_implicitFunction one_ne_zero inv
  have hg0 : g x=z := dR.implicitFunction_apply_self one_ne_zero inv
  have hfg : Tendsto (fun u => (u,g u)) (𝓝 x) (𝓝 (x,z)) := by
    rw [← hg0]
    exact (continuousAt_id.prodMk hg.continuousAt).tendsto
  refine ⟨g,?_⟩
  filter_upwards [hg.eventually (by simp),hfg.eventually (hU.mem_nhds hxz),
    dR.eventually_apply_implicitFunction one_ne_zero inv] with y hy hmem hzero
  exact ⟨hy.continuousAt,hmem,hzero.trans zero⟩

/-- Compactness of a parameter set turns pointwise germs at δ=0 into
    continuous solutions at every parameter for each sufficiently small δ>0.
    Only positive-δ fibers above K must be unique. -/
theorem compact_positive_sections {Q Z : Type*} [TopologicalSpace Q] [TopologicalSpace Z]
    [Inhabited Z] (K : Set Q) (hK : IsCompact K) (A : (ℝ × Q) → Z → Prop)
    (base : ∀ q ∈ K,HasLocalSection A (0,q))
    (uniq : ∀ δ : ℝ,0<δ → ∀ q∈K,∀ z z',A (δ,q) z → A (δ,q) z' → z=z') :
    ∃ ε : ℝ, 0<ε ∧ ∀ δ : ℝ, 0<δ → δ<ε →
      ∃ f : Q → Z,ContinuousOn f K ∧ ∀ q∈K,A (δ,q) (f q) := by
  classical
  have tube : ∀ᶠ δ : ℝ in 𝓝 0,∀q∈K,HasLocalSection A (δ,q) :=
    hK.eventually_forall_of_forall_eventually fun q hq => localSection_eventually (base q hq)
  obtain ⟨ε,hε,htube⟩ := Metric.eventually_nhds_iff.mp tube
  refine ⟨ε,hε,?_⟩
  intro δ hδ hd
  have germs := htube (y:=δ) (by simpa [Real.dist_eq,abs_of_pos hδ] using hd)
  have ex (q) (hq : q∈K) : ∃ z,A (δ,q) z := by
    obtain ⟨g,hg⟩ := germs q hq
    exact ⟨g (δ,q),hg.self_of_nhds.2⟩
  let f (q : Q) : Z := if h : ∃ z,A (δ,q) z then h.choose else default
  have hf (q) (hq : q∈K) : A (δ,q) (f q) := by
    dsimp [f]
    rw [dite_eq_left (ex q hq)]
    exact (ex q hq).choose_spec
  refine ⟨f,?_,hf⟩
  intro q hq
  obtain ⟨g,hg⟩ := germs q hq
  have embedding : ContinuousAt (fun y : Q => (δ,y)) q := continuousAt_const.prodMk continuousAt_id
  have hnear : ∀ᶠ y in 𝓝 q,ContinuousAt g (δ,y) ∧ A (δ,y) (g (δ,y)) :=
    embedding.tendsto.eventually hg
  have eqn : f =ᶠ[𝓝[K] q] (fun y => g (δ,y)) := by
    filter_upwards [self_mem_nhdsWithin,hnear.filter_mono nhdsWithin_le_nhds] with y hy hg'
    exact uniq δ hδ y hy _ _ (hf y hy) hg'.2
  exact (hg.self_of_nhds.1.comp embedding).continuousWithinAt.congr_of_eventuallyEq_of_mem eqn hq

/-- Direct compact IFT interface. Uniqueness is only used for δ in (0,D). -/
theorem compact_implicit_sections
    {Q Z F : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (K : Set Q) (hK : IsCompact K) (R : (ℝ × Q) × Z → F)
    (U : Set ((ℝ × Q) × Z)) (hU : IsOpen U) {D : ℝ} (hD : 0<D)
    (base : ∀ q∈K,∃ z : Z,((0,q),z)∈U ∧ R ((0,q),z)=0 ∧
      ContDiffAt ℝ 1 R ((0,q),z) ∧
      (fderiv ℝ R ((0,q),z) ∘L ContinuousLinearMap.inr ℝ (ℝ × Q) Z).IsInvertible)
    (uniq : ∀ δ : ℝ,0<δ → δ<D → ∀ q∈K,∀ z z' : Z,((δ,q),z)∈U →
      ((δ,q),z')∈U → R ((δ,q),z)=0 → R ((δ,q),z')=0 → z=z') :
    ∃ ε : ℝ,0<ε ∧ ∀ δ : ℝ,0<δ → δ<ε → ∃ f : Q → Z,ContinuousOn f K ∧
      ∀ q∈K,((δ,q),f q)∈U ∧ R ((δ,q),f q)=0 := by
  letI : Inhabited Z := ⟨0⟩
  let B (x : ℝ × Q) (z : Z) := (x,z)∈U ∧ R (x,z)=0 ∧ x.1<D
  have loc (q) (hq : q∈K) : HasLocalSection B (0,q) := by
    obtain ⟨z,hz,zero,der,inv⟩ := base q hq
    obtain ⟨g,hg⟩ := localSection_of_implicit R U hU hz zero der inv
    have hsmall : ∀ᶠ x : ℝ × Q in 𝓝 (0,q),x.1<D :=
      continuous_fst.continuousAt.tendsto.eventually (Iio_mem_nhds hD)
    refine ⟨g,?_⟩
    filter_upwards [hg,hsmall] with x hx h
    exact ⟨hx.1,hx.2.1,hx.2.2,h⟩
  obtain ⟨ε,hε,all⟩ := compact_positive_sections K hK B loc
    (fun δ hd q hq z z' hz hz' => uniq δ hd hz.2.2 q hq z z' hz.1 hz'.1 hz.2.1 hz'.2.1)
  refine ⟨min ε D,lt_min hε hD,?_⟩
  intro δ hd hδ
  obtain ⟨f,hf,hh⟩ := all δ hd (hδ.trans_le (min_le_left _ _))
  exact ⟨f,hf,fun q hq => ⟨(hh q hq).1,(hh q hq).2.1⟩⟩

/-- The value of a jointly continuous objective maximized over a fixed
    nonempty compact set is continuous; the maximizing point can vary. -/
theorem continuous_attained_peak {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (K : Set X) (T : Set Y) (hT : IsCompact T) (hn : T.Nonempty)
    (F : X × Y → ℝ) (hF : ContinuousOn F (K ×ˢ T)) :
    ∃ peak : X → ℝ,ContinuousOn peak K ∧ ∀ x∈K,∃ y∈T,
      F (x,y)=peak x ∧ ∀ t∈T,F (x,t)≤peak x := by
  classical
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT
  letI : Nonempty T := hn.to_subtype
  let g (w : K × T) : ℝ := F (w.1,w.2)
  have hg : Continuous g := hF.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
    (fun x => ⟨x.1.property,x.2.property⟩)
  have ex (x : K) : ∃ y : T,∀ t : T,g (x,t)≤g (x,y) := by
    obtain ⟨y,_,hy⟩ := (isCompact_univ : IsCompact (univ : Set T)).exists_isMaxOn Set.univ_nonempty
      (hg.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact ⟨y,fun t => hy (Set.mem_univ t)⟩
  choose y hy using ex
  let m (x : K) := g (x,y x)
  have cm : Continuous m := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have hnear : ∀ᶠ z : K in 𝓝 x,a<g (z,y x) :=
        (hg.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.eventually (Ioi_mem_nhds ha)
      exact hnear.mono (fun z hz => hz.trans_le (hy z (y x)))
    · intro a ha
      have hall : ∀ᶠ z : K in 𝓝 x,∀ t∈(univ : Set T),g (z,t)<a :=
        isCompact_univ.eventually_forall_of_forall_eventually fun t _ =>
          hg.continuousAt.tendsto.eventually (Iio_mem_nhds ((hy x t).trans_lt ha))
      exact hall.mono (fun z hz => hz (y z) (Set.mem_univ _))
  let M (x : X) := if h : x∈K then m ⟨x,h⟩ else 0
  refine ⟨M,?_,?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    simpa [M,Set.restrict] using cm
  · intro x hx
    let u : K := ⟨x,hx⟩
    have hm : M x=m u := by simp [M,hx,u]
    exact ⟨y u,(y u).property,hm.symm,fun t ht => (hy u ⟨t,ht⟩).trans_eq hm.symm⟩

/-- On a compact real p-interval, a unique root of a jointly continuous
    mass residual depends continuously on C. No p-derivative is needed. -/
theorem continuous_normalizing_root {p₀ p₁ c₀ c₁ : ℝ}
    (hp : p₀≤p₁) (M : ℝ × ℝ → ℝ)
    (hM : ContinuousOn M (Icc p₀ p₁ ×ˢ Icc c₀ c₁))
    (sign : ∀ c ∈ Icc c₀ c₁,M (p₀,c)≤0 ∧ 0≤M (p₁,c))
    (uniq : ∀ c∈Icc c₀ c₁, ∀ p∈Icc p₀ p₁, ∀ q∈Icc p₀ p₁,
      M (p,c)=0 → M (q,c)=0 → p=q) :
    ∃ f : Icc c₀ c₁ → Icc p₀ p₁, Continuous f ∧ ∀ c,M (f c,c)=0 := by
  classical
  have ex (c : Icc c₀ c₁) : ∃ p : Icc p₀ p₁,M (p,c)=0 := by
    have hmc : ContinuousOn (fun p => M (p,c)) (Icc p₀ p₁) :=
      hM.comp (continuous_id.prodMk continuous_const).continuousOn (fun p h => ⟨h,c.property⟩)
    obtain ⟨p,hp',he⟩ := intermediate_value_Icc hp hmc (sign c c.property)
    exact ⟨⟨p,hp'⟩,he⟩
  choose f hf using ex
  refine ⟨f,continuous_of_isClosed_graph ?_,hf⟩
  have hc : Continuous (fun y : Icc c₀ c₁ × Icc p₀ p₁ => M (y.2,y.1)) :=
    hM.comp_continuous ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst)) (fun y => ⟨y.2.property,y.1.property⟩)
  have hgraph : f.graph = (fun y : Icc c₀ c₁ × Icc p₀ p₁ => M (y.2,y.1)) ⁻¹' {0} := by
    ext y
    obtain ⟨c,p⟩ := y
    change f c=p ↔ M (p,c)=0
    constructor
    · rintro rfl
      exact hf c
    · intro he
      exact Subtype.ext (uniq c c.property (f c) (f c).property p p.property (hf c) he)
  rw [hgraph]
  exact isClosed_singleton.preimage hc

/-- After normalization, a sign change in the peak residual yields one
    simultaneous mass and peak root by the real intermediate value theorem. -/
theorem simultaneous_mass_peak {p₀ p₁ c₀ c₁ : ℝ} (hp : p₀≤p₁) (hC : c₀≤c₁)
    (M H : ℝ × ℝ → ℝ)
    (hM : ContinuousOn M (Icc p₀ p₁ ×ˢ Icc c₀ c₁))
    (hH : ContinuousOn H (Icc p₀ p₁ ×ˢ Icc c₀ c₁))
    (msign : ∀ c∈Icc c₀ c₁,M (p₀,c)≤0 ∧ 0≤M (p₁,c))
    (uniq : ∀ c∈Icc c₀ c₁, ∀ p∈Icc p₀ p₁, ∀ q∈Icc p₀ p₁,
      M (p,c)=0 → M (q,c)=0 → p=q)
    (left : ∀ p∈Icc p₀ p₁,M (p,c₀)=0 → H (p,c₀) ≤ 0)
    (right : ∀ p∈Icc p₀ p₁,M (p,c₁)=0 → 0 ≤ H (p,c₁)) :
    ∃ p∈Icc p₀ p₁, ∃ c∈Icc c₀ c₁,M (p,c)=0 ∧ H (p,c)=0 := by
  obtain ⟨f,hf,root⟩ := continuous_normalizing_root hp M hM msign uniq
  let a : Icc c₀ c₁ := ⟨c₀,le_rfl,hC⟩
  let b : Icc c₀ c₁ := ⟨c₁,hC,le_rfl⟩
  let g (c : Icc c₀ c₁) : ℝ := H (f c,c)
  have hg : Continuous g := hH.comp_continuous
    ((continuous_subtype_val.comp hf).prodMk continuous_subtype_val)
    (fun c => ⟨(f c).property,c.property⟩)
  have h0 : g a ≤ 0 := left (f a) (f a).property (root a)
  have h1 : 0 ≤ g b := right (f b) (f b).property (root b)
  let g' : ℝ → ℝ := g ∘ projIcc c₀ c₁ hC
  have hg' : Continuous g' := hg.comp continuous_projIcc
  have ha : g' c₀ = g a := congrArg g (projIcc_of_mem hC a.property)
  have hb : g' c₁ = g b := congrArg g (projIcc_of_mem hC b.property)
  obtain ⟨c,hc,hz⟩ := intermediate_value_Icc hC hg'.continuousOn
    (show (0:ℝ)∈Icc (g' c₀) (g' c₁) by rw [ha,hb]; exact ⟨h0,h1⟩)
  let u : Icc c₀ c₁ := ⟨c,hc⟩
  have he : g' c=g u := congrArg g (projIcc_of_mem hC hc)
  exact ⟨f u,(f u).property,c,hc,root u,he.symm.trans hz⟩
end ResetSpan
