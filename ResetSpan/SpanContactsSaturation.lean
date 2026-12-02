import ResetSpan.SpanContactsCompact
import ResetSpan.Saturation
import ResetSpan.ExponentialUniqueness
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! No reset sites disappear in a minimizing limit. -/

noncomputable section
open scoped Topology
open Set Filter MeasureTheory
namespace ResetSpan

private theorem factor_continuous (xs : List ℝ) : Continuous (factor xs) := by
  induction xs with
  | nil => exact continuous_const
  | cons b bs ih => exact (continuous_const.sub continuous_id).mul ih

private theorem lap_density_tendsto (xs : List ℝ) {a q : ℕ → ℝ} {A Q : ℝ} (hA : 0<A) (hQ : 0<Q)
    (ha : Tendsto a atTop (𝓝 A)) (hq : Tendsto q atTop (𝓝 Q)) :
    Tendsto (fun n => Transform.lap (density xs (a n)) (q n)) atTop
      (𝓝 (Transform.lap (density xs A) Q)) := by
  let D (t : ℝ) := ‖density xs (A+1) t * Transform.kernel (Q/2) t‖
  have hg := (admissibleDensity xs (show 0<A+1 by linarith)).int (Q/2) (by positivity)
  refine tendsto_integral_filter_of_dominated_convergence D ?_ ?_ hg.norm ?_
  · refine Eventually.of_forall fun n => ?_
    exact (((factor_continuous xs).mul (continuous_id.min continuous_const)).mul
      (Transform.contKernel (q n))).aestronglyMeasurable
  · filter_upwards [ha.eventually (Ioo_mem_nhds hA (show A<A+1 by linarith)),
      hq.eventually (Ioi_mem_nhds (show Q/2<Q by linarith))] with n han hqn
    filter_upwards [self_mem_ae_restrict (μ:=volume) measurableSet_Ioi] with t ht
    change 0<t at ht
    change 0<a n ∧ a n<A+1 at han
    change Q/2<q n at hqn
    simp only [D, density, Transform.kernel, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (le_min ht.le han.1.le), abs_of_nonneg (le_min ht.le (by linarith : 0≤A+1))]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (min_le_min_left t han.2.le) (abs_nonneg _)
    · apply Real.exp_le_exp.mpr
      simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hqn.le ht.le)
    · positivity
    · positivity
  · refine Eventually.of_forall fun t => ?_
    have he : Tendsto (fun n => (-q n)*t) atTop (𝓝 ((-Q)*t)) := hq.neg.mul_const t
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.min ha)).mul
      ((Real.continuous_exp.tendsto _).comp he)

private theorem signed_limit {m : ℕ} {B : ℕ → ℝ}
    (S : ∀ n, ContactLayout m (B n)) (L : ContactLimit m) (xs : List ℝ)
    (hp : ∀ i, Tendsto (fun n => (S n).p i) atTop (𝓝 (L.p i)))
    (ha : ∀ i, Tendsto (fun n => (S n).a i) atTop (𝓝 (L.a i)))
    (hC : Tendsto (fun n => (S n).C) atTop (𝓝 L.C))
    {q : ℕ → ℝ} {Q : ℝ} (hQ : 0<Q) (hq : Tendsto q atTop (𝓝 Q)) :
    Tendsto (fun n => signed (S n).p (S n).a xs (S n).C (q n)) atTop
      (𝓝 (signed L.p L.a xs L.C Q)) := by
  unfold signed signedTerm
  apply tendsto_finsetSum
  intro i _
  exact (hp i).mul ((lap_density_tendsto xs (zero_lt_one.trans_le (L.sites_Icc i).1) hQ (ha i) hq).sub
    ((hC.mul ((factor_continuous xs).continuousAt.tendsto.comp (ha i))).mul
      (Real.continuous_exp.continuousAt.tendsto.comp (hq.neg.mul (ha i)))))

private theorem signed_positive_nonneg {m : ℕ} (L : ContactLimit m) (xs : List ℝ)
    (hcover : ∀ i, 0<L.p i → L.a i ∈ xs) {q : ℝ} (hq : 0<q) :
    0 < signed L.p L.a (doubled xs) L.C q := by
  classical
  have h : ∃ i, 0 < L.p i := by
    by_contra! h
    have hz : ∑ i, L.p i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith only [L.weights_sum,hz]
  have hterm (i : Fin m) (hi : 0<L.p i) : 0 < signedTerm (doubled xs) (L.a i) L.C q := by
    simpa only [signed, Fin.sum_univ_one, one_mul] using
      signed_positive (fun _ : Fin 1 => 1) (fun _ => L.a i) (fun _ => zero_lt_one)
        (fun _ => zero_lt_one.trans_le (L.sites_Icc i).1) xs (fun _ => hcover i hi) L.C q hq
  obtain ⟨i,hi⟩ := h
  unfold signed
  apply Finset.sum_pos' (fun j _ => ?_) ⟨i,Finset.mem_univ _,mul_pos hi (hterm i hi)⟩
  rcases (L.weights_nonneg j).eq_or_lt with hj | hj
  · rw [← hj,zero_mul]
  · exact (mul_pos hj (hterm j hj)).le

private theorem prelimit_annihilator_root {m : ℕ} (hm : 0<m) {B : ℝ} (T : ContactLayout m B)
    (steps : List ℝ) (hlen : steps.length < 2*m) :
    ∃ q, T.x ⟨0,hm⟩/2 < q ∧ q < 3 ∧ signed T.p T.a steps T.C q = 0 := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let i₀ : Fin m := ⟨0,hm⟩
  have ha (i : Fin m) := zero_lt_one.trans_le (T.sites_Icc i).1
  have hpair (i : Fin m) := zero_pair_of_minimum T.p T.a T.weights_pos ha T.optimal
    (T.contacts_pos i) (T.contacts_eq i)
  have hupper (i : Fin m) : T.x i < 3 :=
    ((T.compact_bounds hm le_rfl).2 i).2.trans_lt (by norm_num)
  have hl (i : Fin m) : T.x i₀/2 < T.x i := by
    have hi : i₀ ≤ i := by exact Nat.zero_le i.val
    exact (show T.x i₀/2<T.x i₀ by linarith only [T.contacts_pos i₀]).trans_le
      (T.contacts_order.monotone hi)
  generalize he : steps.reverse = todo
  have hlen' : todo.length < 2*m := by rw [← he, List.length_reverse]; exact hlen
  cases todo with
  | nil =>
    have hnil : steps = [] := List.reverse_eq_nil_iff.mp he
    exact ⟨T.x i₀,hl i₀,hupper i₀,by
      rw [hnil, signed_eq_contact T.p T.a ha T.weights_sum _ _ (T.contacts_pos i₀),
        (hpair i₀).1,neg_zero,zero_div]⟩
  | cons b bs =>
    cases m with
    | zero => omega
    | succ k =>
      let f := fun ls q => signed T.p T.a ls T.C q
      have hp (i : Fin (k+1)) : f [] (T.x i)=0 ∧ f [b] (T.x i)=0 :=
        signed_pair T.p T.a ha T.weights_sum (T.contacts_pos i) b (hpair i)
      have hc : Chain (fun q => f [] q=0 ∧ f [b] q=0) (T.x 0) 3 k :=
        sortedChain (fun i => T.x i.succ)
          (fun i j hij => T.contacts_order (Fin.succ_lt_succ_iff.mpr hij))
          (fun i => T.contacts_order (Fin.succ_pos i)) (fun i => hupper i.succ) (fun i => hp i.succ)
      have hd : Chain (fun q => f [b] q=0) (T.x i₀/2) 3 (2*k+1) :=
        ⟨T.x 0,hl 0,hupper 0,(hp 0).2,
          weightedDouble (signedStep T.p T.a ha [] b T.C) k (T.contacts_pos 0) (hp 0).1 hc⟩
      have hb : bs.length+1 ≤ 2*k+1 := by simp at hlen'; omega
      obtain ⟨q,hq,hq',hz⟩ := applyWeightedList f
        (fun ls b => signedStep T.p T.a ha ls b T.C) (by positivity [T.contacts_pos i₀])
        bs [b] (hd.take hb)
      have hsteps : bs.reverse ++ [b] = steps := by
        have hh := congrArg List.reverse he
        simpa using hh.symm
      exact ⟨q,hq,hq',by simpa only [hsteps] using hz⟩

/-- A minimizing limit has all its original distinct sites and positive masses. -/
theorem contact_limit_no_site_loss {m : ℕ} (hm : 0<m) {B : ℕ → ℝ}
    (S : ∀ n, ContactLayout m (B n)) (L : ContactLimit m)
    (hp : ∀ i, Tendsto (fun n => (S n).p i) atTop (𝓝 (L.p i)))
    (ha : ∀ i, Tendsto (fun n => (S n).a i) atTop (𝓝 (L.a i)))
    (hx : ∀ i, Tendsto (fun n => (S n).x i) atTop (𝓝 (L.x i)))
    (hC : Tendsto (fun n => (S n).C) atTop (𝓝 L.C)) :
    (∀ i, 0<L.p i) ∧ StrictMono L.a := by
  classical
  let I := Finset.univ.filter (fun i => 0<L.p i)
  let A := I.image L.a
  have hle : A.card ≤ I.card := Finset.card_image_le
  have hle' : I.card ≤ m := by simpa using Finset.card_filter_le (s:=Finset.univ) (fun i => 0<L.p i)
  have hall : m ≤ A.card := by
    by_contra! small
    let steps := doubled A.toList
    have hlen : steps.length < 2*m := by
      simpa only [steps,doubled_length,Finset.length_toList] using Nat.mul_lt_mul_of_pos_left small (by omega : 0<2)
    choose q hql hqu hz using fun n => prelimit_annihilator_root hm (S n) steps hlen
    have hmem (n : ℕ) : q n ∈ Icc (0:ℝ) 3 :=
      ⟨(div_nonneg ((S n).contacts_pos ⟨0,hm⟩).le (by norm_num)).trans (hql n).le,(hqu n).le⟩
    obtain ⟨Q,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hmem
    have ht' : Tendsto (fun n => q (φ n)) atTop (𝓝 Q) := ht
    have hQ' : L.x ⟨0,hm⟩ / 2 ≤ Q :=
      le_of_tendsto_of_tendsto (((hx ⟨0,hm⟩).div_const 2).comp hφ.tendsto_atTop) ht'
        (Eventually.of_forall fun n => (hql (φ n)).le)
    have hQ : 0<Q := (div_pos (L.contacts_pos ⟨0,hm⟩) (by norm_num)).trans_le hQ'
    have hs := signed_limit (fun n => S (φ n)) L steps
      (fun i => (hp i).comp hφ.tendsto_atTop) (fun i => (ha i).comp hφ.tendsto_atTop)
      (hC.comp hφ.tendsto_atTop) hQ ht'
    have hh (n : ℕ) : signed (S (φ n)).p (S (φ n)).a steps (S (φ n)).C (q (φ n)) = 0 := hz (φ n)
    simp_rw [hh] at hs
    have hz' := tendsto_nhds_unique hs tendsto_const_nhds
    apply (signed_positive_nonneg L A.toList _ hQ).ne' hz'
    intro i hi
    exact Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)
  have hcard : I.card = m := le_antisymm hle' (hall.trans hle)
  have hI : I=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by rw [Finset.card_univ,Fintype.card_fin,hcard])
  have hinj : Function.Injective L.a := by
    have hEq : (I.image L.a).card = I.card := le_antisymm hle (by
      change I.card ≤ A.card
      rwa [hcard])
    have h := Finset.card_image_iff.mp hEq
    rw [hI] at h
    exact fun i j he => h (by simp) (by simp) he
  refine ⟨fun i => ?_,L.sites_order.strictMono_of_injective hinj⟩
  have hi : i ∈ I := hI ▸ Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

end ResetSpan
