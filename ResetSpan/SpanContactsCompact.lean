import ResetSpan.Target
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-! Compactness of normalized Brownian resetting layouts and their contact coordinates. -/

noncomputable section
open scoped Topology
open Set Filter
namespace ResetSpan

/-- A normalized feasible layout in the square-root rate coordinate. -/
structure ContactLayout (m : ℕ) (B : ℝ) where
  p : Fin m → ℝ
  a : Fin m → ℝ
  x : Fin m → ℝ
  C : ℝ
  weights_pos : ∀ i, 0 < p i
  weights_sum : ∑ i, p i = 1
  sites_order : StrictMono a
  sites_Icc : ∀ i, a i ∈ Icc 1 B
  contacts_order : StrictMono x
  contacts_pos : ∀ i, 0 < x i
  optimal : ∀ q, 0 < q → C ≤ meanTime p a q
  contacts_eq : ∀ i, C = meanTime p a (x i)

theorem feasible_contact_layout {m : ℕ} (hm : 0<m) {B : ℝ} (hB : feasible m B) :
    Nonempty (ContactLayout m B) := by
  obtain ⟨p,a,r,hao,hab,hp,hs,hro,hr,hopt⟩ := hB
  let x (i : Fin m) := Real.sqrt (r i)
  let i₀ : Fin m := ⟨0,hm⟩
  have hx (i : Fin m) : 0<x i := Real.sqrt_pos.mpr (hr i)
  have opt (i : Fin m) (q : ℝ) (hq : 0<q) : meanTime p a (x i) ≤ meanTime p a q := by
    simpa only [timeAtRate, Real.sqrt_sq hq.le, x] using hopt i (q^2) (sq_pos_of_pos hq)
  exact ⟨⟨p,a,x,meanTime p a (x i₀),hp,hs,hao,hab,
    fun i j hij => Real.sqrt_lt_sqrt (hr i).le (hro hij),
    hx,opt i₀,fun i => le_antisymm (opt i₀ _ (hx i)) (opt i _ (hx i₀))⟩⟩

private theorem layout_laplace_bounds {m : ℕ} {B : ℝ} (L : ContactLayout m B)
    {q : ℝ} (hq : 0<q) :
    Real.exp (-B*q) ≤ laplace L.p L.a q ∧ laplace L.p L.a q ≤ Real.exp (-q) := by
  constructor
  · conv_lhs => rw [← one_mul (Real.exp (-B*q)), ← L.weights_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by
        simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right (L.sites_Icc i).2 hq.le)))
      (L.weights_pos i).le
  · conv_rhs => rw [← one_mul (Real.exp (-q)), ← L.weights_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (L.weights_pos i).le
    apply Real.exp_le_exp.mpr
    simpa only [one_mul, neg_mul] using
      neg_le_neg (mul_le_mul_of_nonneg_right (L.sites_Icc i).1 hq.le)

private theorem layout_time_bounds {m : ℕ} [Nonempty (Fin m)] {B : ℝ}
    (L : ContactLayout m B) {q : ℝ} (hq : 0<q) :
    q⁻¹ ≤ meanTime L.p L.a q ∧ meanTime L.p L.a q ≤ (Real.exp (B*q)-1)/q^2 := by
  have h := layout_laplace_bounds L hq
  have hp := laplace_pos L.p L.a L.weights_pos q
  have hinv : Real.exp q ≤ (laplace L.p L.a q)⁻¹ := by
    simpa only [← Real.exp_neg, neg_neg] using (inv_le_inv₀ (Real.exp_pos (-q)) hp).mpr h.2
  have hinv' : (laplace L.p L.a q)⁻¹ ≤ Real.exp (B*q) := by
    simpa only [← Real.exp_neg, neg_mul, neg_neg] using
      (inv_le_inv₀ hp (Real.exp_pos (-B*q))).mpr h.1
  have ht : meanTime L.p L.a q = ((laplace L.p L.a q)⁻¹-1)/q^2 := by
    unfold meanTime
    field_simp [hp.ne', hq.ne']
  rw [ht]
  constructor
  · rw [le_div_iff₀ (sq_pos_of_pos hq), show q⁻¹*q^2=q by field_simp]
    linarith only [hinv, Real.add_one_le_exp q]
  · exact div_le_div_of_nonneg_right (sub_le_sub_right hinv' 1) (sq_nonneg _)

theorem ContactLayout.compact_bounds {m : ℕ} {B : ℝ} (L : ContactLayout m B) (hm : 0<m)
    {K : ℝ} (hBK : B ≤ K) :
    L.C ∈ Icc (1/2) (Real.exp K) ∧ ∀ i, L.x i ∈ Icc (Real.exp (-K)) 2 := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let i₀ : Fin m := ⟨0,hm⟩
  have hC (i : Fin m) : (L.x i)⁻¹ ≤ L.C := by
    rw [L.contacts_eq i]
    exact (layout_time_bounds L (L.contacts_pos i)).1
  have hpC := (inv_pos.mpr (L.contacts_pos i₀)).trans_le (hC i₀)
  have hCK : L.C ≤ Real.exp K := by
    have h := (L.optimal 1 zero_lt_one).trans (layout_time_bounds L zero_lt_one).2
    simp only [mul_one, one_pow, div_one] at h
    linarith only [h, Real.exp_le_exp.mpr hBK]
  have h2 (i : Fin m) : L.x i < 2 := by
    have hz := zero_pair_of_minimum L.p L.a L.weights_pos
      (fun j => zero_lt_one.trans_le (L.sites_Icc j).1) L.optimal
      (L.contacts_pos i) (L.contacts_eq i)
    simpa only [one_mul] using stationary_location L.p L.a L.weights_pos zero_lt_one
      (fun j => (L.sites_Icc j).1) hpC.le (L.contacts_pos i) hz.2
  refine ⟨⟨?_,hCK⟩,fun i => ⟨?_,(h2 i).le⟩⟩
  · rw [one_div]
    exact ((inv_le_inv₀ (by norm_num) (L.contacts_pos i₀)).mpr (h2 i₀).le).trans (hC i₀)
  · rw [Real.exp_neg, ← inv_inv (L.x i), inv_le_inv₀ (Real.exp_pos _) (inv_pos.mpr (L.contacts_pos i))]
    exact (hC i).trans hCK

/-- A minimizing limit permits weakly ordered sites and contacts,
and nonnegative rather than strictly positive probabilities. -/
structure ContactLimit (m : ℕ) where
  p : Fin m → ℝ
  a : Fin m → ℝ
  x : Fin m → ℝ
  C : ℝ
  weights_nonneg : ∀ i, 0 ≤ p i
  weights_sum : ∑ i,p i = 1
  sites_order : Monotone a
  sites_Icc : ∀ i, a i ∈ Icc 1 (minimalSpan m)
  contacts_order : Monotone x
  contacts_pos : ∀ i, 0 < x i
  C_pos : 0 < C
  optimal : ∀ q, 0 < q → contact p a C q ≤ 0
  contacts_eq : ∀ i, contact p a C (x i) = 0

/-- The normalized layout parameters of a minimizing sequence converge along
a subsequence to a nonnegative law with every limiting contact still optimal. -/
theorem minimalSpan_contact_limit {m : ℕ} (hm : 0<m) (hn : {B | feasible m B}.Nonempty) :
    ∃ (L : ContactLimit m) (B : ℕ → ℝ) (S : ∀ n, ContactLayout m (B n)),
      Tendsto B atTop (𝓝 (minimalSpan m)) ∧
      (∀ i, Tendsto (fun n => (S n).p i) atTop (𝓝 (L.p i))) ∧
      (∀ i, Tendsto (fun n => (S n).a i) atTop (𝓝 (L.a i))) ∧
      (∀ i, Tendsto (fun n => (S n).x i) atTop (𝓝 (L.x i))) ∧
      Tendsto (fun n => (S n).C) atTop (𝓝 L.C) := by
  classical
  let K := minimalSpan m + 1
  have hbdd : BddBelow {B | feasible m B} := ⟨1, fun b hb => by
    obtain ⟨L⟩ := feasible_contact_layout hm hb
    exact (L.sites_Icc ⟨0,hm⟩).1.trans (L.sites_Icc ⟨0,hm⟩).2⟩
  have happrox (n : ℕ) : ∃ B : ℝ, feasible m B ∧
      minimalSpan m ≤ B ∧ B < minimalSpan m + (1/2:ℝ)^n := by
    obtain ⟨b, hb, hlt⟩ := exists_lt_of_csInf_lt hn
      (show minimalSpan m < minimalSpan m + (1/2:ℝ)^n from lt_add_of_pos_right _ (pow_pos (by norm_num) n))
    exact ⟨b,hb,csInf_le hbdd hb,hlt⟩
  choose B hB hBl hBu using happrox
  let S (n : ℕ) : ContactLayout m (B n) :=
    Classical.choice (feasible_contact_layout hm (hB n))
  have htop : Tendsto (fun n : ℕ => minimalSpan m + (1/2:ℝ)^n) atTop (𝓝 (minimalSpan m)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=minimalSpan m)).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have hBt : Tendsto B atTop (𝓝 (minimalSpan m)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop hBl (fun n => (hBu n).le)
  have hBK (n : ℕ) : B n ≤ K := by
    dsimp [K]
    linarith only [hBu n, pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n:=n)]
  let boxP : Set (Fin m → ℝ) := Icc (fun _ => 0) (fun _ => 1)
  let boxA : Set (Fin m → ℝ) := Icc (fun _ => 1) (fun _ => K)
  let boxX : Set (Fin m → ℝ) := Icc (fun _ => Real.exp (-K)) (fun _ => 2)
  let boxC : Set ℝ := Icc (1/2) (Real.exp K)
  let seq (n : ℕ) := ((S n).p,(S n).a,(S n).x,(S n).C)
  have hbox : IsCompact (boxP ×ˢ boxA ×ˢ boxX ×ˢ boxC) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hmem (n : ℕ) : seq n ∈ boxP ×ˢ boxA ×ˢ boxX ×ˢ boxC := by
    have hc := (S n).compact_bounds hm (hBK n)
    refine ⟨⟨fun i => ((S n).weights_pos i).le, fun i => ?_⟩,
      ⟨fun i => ((S n).sites_Icc i).1, fun i => ((S n).sites_Icc i).2.trans (hBK n)⟩,
      ⟨fun i => (hc.2 i).1, fun i => (hc.2 i).2⟩,hc.1⟩
    rw [← (S n).weights_sum]
    exact Finset.single_le_sum (fun j _ => ((S n).weights_pos j).le) (Finset.mem_univ i)
  obtain ⟨⟨p,a,x,C⟩,hmem',φ,hφ,ht⟩ := hbox.tendsto_subseq hmem
  change Tendsto (fun n => ((S (φ n)).p,(S (φ n)).a,(S (φ n)).x,(S (φ n)).C))
    atTop (𝓝 (p,a,x,C)) at ht
  have htp : Tendsto (fun n => (S (φ n)).p) atTop (𝓝 p) := by
    simpa only [Function.comp_def] using (continuous_fst.tendsto (p,a,x,C)).comp ht
  have hta : Tendsto (fun n => (S (φ n)).a) atTop (𝓝 a) := by
    simpa only [Function.comp_def] using (continuous_fst.comp continuous_snd).tendsto (p,a,x,C) |>.comp ht
  have htx : Tendsto (fun n => (S (φ n)).x) atTop (𝓝 x) := by
    simpa only [Function.comp_def] using (continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto (p,a,x,C) |>.comp ht
  have proj (i : Fin m) : Continuous (fun f : Fin m → ℝ => f i) := continuous_apply i
  have hp (i : Fin m) : Tendsto (fun n => (S (φ n)).p i) atTop (𝓝 (p i)) :=
    ((proj i).tendsto p).comp htp
  have ha (i : Fin m) : Tendsto (fun n => (S (φ n)).a i) atTop (𝓝 (a i)) :=
    ((proj i).tendsto a).comp hta
  have hx (i : Fin m) : Tendsto (fun n => (S (φ n)).x i) atTop (𝓝 (x i)) :=
    ((proj i).tendsto x).comp htx
  have hC : Tendsto (fun n => (S (φ n)).C) atTop (𝓝 C) := by
    simpa only [Function.comp_def] using (continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto (p,a,x,C) |>.comp ht
  have hBt' := hBt.comp hφ.tendsto_atTop
  have hsum : ∑ i,p i=1 := by
    have he : Tendsto (fun n => ∑ i, (S (φ n)).p i) atTop (𝓝 (∑ i, p i)) :=
      tendsto_finsetSum _ (fun i _ => hp i)
    simp_rw [(fun n => (S (φ n)).weights_sum : ∀ n, ∑ i,(S (φ n)).p i=1)] at he
    exact tendsto_nhds_unique he tendsto_const_nhds
  have hlim {qseq : ℕ → ℝ} {q : ℝ} (hq : Tendsto qseq atTop (𝓝 q)) :
      Tendsto (fun n => contact (S (φ n)).p (S (φ n)).a (S (φ n)).C (qseq n))
      atTop (𝓝 (contact p a C q)) := by
    unfold contact laplace
    exact ((tendsto_const_nhds.add (hC.mul (hq.pow 2))).mul
      (tendsto_finsetSum _ (fun i _ => (hp i).mul
        (Real.continuous_exp.continuousAt.tendsto.comp ((ha i).neg.mul hq))))).sub_const 1
  have hopt (q : ℝ) (hq : 0<q) : contact p a C q ≤ 0 := by
    exact le_of_tendsto (hlim (qseq := fun _ => q) tendsto_const_nhds)
      (Eventually.of_forall fun n => (level_nonpos_iff hq
        (by
          let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
          exact laplace_pos _ _ (S (φ n)).weights_pos q)).mpr ((S (φ n)).optimal q hq))
  have heq (i : Fin m) : contact p a C (x i) = 0 := by
    have he := hlim (hx i)
    have hz (n : ℕ) : contact (S (φ n)).p (S (φ n)).a (S (φ n)).C ((S (φ n)).x i) = 0 := by
      let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
      exact (level_zero_iff ((S (φ n)).contacts_pos i)
        (laplace_pos _ _ (S (φ n)).weights_pos _)).mpr ((S (φ n)).contacts_eq i)
    simp_rw [hz] at he
    exact tendsto_nhds_unique he tendsto_const_nhds
  refine ⟨⟨p,a,x,C,fun i => hmem'.1.1 i,hsum,
    fun i j hij => le_of_tendsto_of_tendsto (ha i) (ha j)
      (Eventually.of_forall fun n => (S (φ n)).sites_order.monotone hij),
    fun i => ⟨hmem'.2.1.1 i, le_of_tendsto_of_tendsto (ha i) hBt'
      (Eventually.of_forall fun n => ((S (φ n)).sites_Icc i).2)⟩,
    fun i j hij => le_of_tendsto_of_tendsto (hx i) (hx j)
      (Eventually.of_forall fun n => (S (φ n)).contacts_order.monotone hij),
    fun i => (Real.exp_pos _).trans_le (hmem'.2.2.1.1 i),
    (by norm_num : (0:ℝ) < 1/2).trans_le hmem'.2.2.2.1,hopt,heq⟩,
    B ∘ φ,fun n => S (φ n),hBt',hp,ha,hx,hC⟩

end ResetSpan
