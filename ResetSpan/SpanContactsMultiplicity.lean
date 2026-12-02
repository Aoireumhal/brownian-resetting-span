import ResetSpan.SpanContactsCompact
import ResetSpan.ExponentialUniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Preservation of total contact order through collisions. -/

noncomputable section
open scoped Topology
open Set Filter
namespace ResetSpan

private def contactDerivative {ι : Type*} [Fintype ι] (p a : ι → ℝ) (C : ℝ) :
    ℕ → ℝ → ℝ
  | 0 => contact p a C
  | n+1 => jet p a C (n+1)

private theorem contactDerivative_hasDerivAt {ι : Type*} [Fintype ι] (p a : ι → ℝ)
    (ha : ∀ i, 0<a i) (C : ℝ) (n : ℕ) (q : ℝ) :
    HasDerivAt (contactDerivative p a C n) (contactDerivative p a C (n+1) q) q := by
  cases n with
  | zero => exact contact_deriv p a ha C q
  | succ n => exact jet_deriv p a C (n+1) q

private theorem iteratedDeriv_contact_eq {ι : Type*} [Fintype ι] (p a : ι → ℝ)
    (ha : ∀ i, 0<a i) (C : ℝ) (n : ℕ) :
    iteratedDeriv n (contact p a C) = contactDerivative p a C n := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun q => (contactDerivative_hasDerivAt p a ha C n q).deriv

private theorem derivative_exists_near_cluster (f : ℕ → ℝ → ℝ)
    (hf : ∀ n x, HasDerivAt (f n) (f (n+1) x) x)
    {b : ℕ} {l u : ℝ} (x : Fin b → ℝ) (hord : StrictMono x)
    (hl : ∀ i, l < x i) (hu : ∀ i, x i < u)
    (h : ∀ i, f 0 (x i) = 0 ∧ f 1 (x i) = 0) {n : ℕ} (hn : n < 2*b) :
    ∃ y, l < y ∧ y < u ∧ f n y = 0 := by
  cases b with
  | zero => omega
  | succ b =>
    cases n with
    | zero => exact ⟨x 0, hl 0, hu 0, (h 0).1⟩
    | succ n =>
      have hc : Chain (fun y => f 0 y = 0 ∧ f 1 y = 0) (x 0) u b :=
        sortedChain (fun i => x i.succ) (fun i j hij => hord (Fin.succ_lt_succ_iff.mpr hij))
          (fun i => hord (Fin.succ_pos i)) (fun i => hu i.succ) (fun i => h i.succ)
      have hd : Chain (fun y => f 1 y = 0) l u (2*b+1) :=
        ⟨x 0, hl 0, hu 0, (h 0).2, doubleRolle (hf 0) b (h 0).1 hc⟩
      obtain ⟨y,hyl,hyu,hy⟩ := iterateRolle f hf n 1 (hd.take (by omega : n+1 ≤ 2*b+1))
      exact ⟨y,hyl,hyu,by simpa only [Nat.add_comm] using hy⟩

private theorem contactDerivative_tendsto {m : ℕ} {B : ℕ → ℝ}
    (S : ∀ n, ContactLayout m (B n)) (L : ContactLimit m)
    (hp : ∀ i, Tendsto (fun n => (S n).p i) atTop (𝓝 (L.p i)))
    (ha : ∀ i, Tendsto (fun n => (S n).a i) atTop (𝓝 (L.a i)))
    (hC : Tendsto (fun n => (S n).C) atTop (𝓝 L.C))
    {y : ℕ → ℝ} {z : ℝ} (hy : Tendsto y atTop (𝓝 z)) (j : ℕ) :
    Tendsto (fun n => contactDerivative (S n).p (S n).a (S n).C j (y n)) atTop
      (𝓝 (contactDerivative L.p L.a L.C j z)) := by
  cases j with
  | zero =>
    unfold contactDerivative contact laplace
    exact ((tendsto_const_nhds.add (hC.mul (hy.pow 2))).mul
      (tendsto_finsetSum _ (fun i _ => (hp i).mul
        (Real.continuous_exp.continuousAt.tendsto.comp ((ha i).neg.mul hy))))).sub_const 1
  | succ j =>
    unfold contactDerivative jet jetTerm
    apply tendsto_finsetSum
    intro i _
    exact ((((hp i).mul ((ha i).neg.pow (j+1))).div ((ha i).pow 2)
      (pow_ne_zero _ (zero_lt_one.trans_le (L.sites_Icc i).1).ne')).mul
      (Real.continuous_exp.continuousAt.tendsto.comp ((ha i).neg.mul hy))).mul
      (((ha i).pow 2).add (hC.mul ((((ha i).mul hy).sub_const _).pow 2 |>.sub_const _)))

/-- Any set of b distinct prelimit contacts converging to one point gives
vanishing derivatives through order 2b-1 at that point. -/
theorem contact_limit_cluster {m : ℕ} {B : ℕ → ℝ}
    (S : ∀ n, ContactLayout m (B n)) (L : ContactLimit m)
    (hp : ∀ i, Tendsto (fun n => (S n).p i) atTop (𝓝 (L.p i)))
    (ha : ∀ i, Tendsto (fun n => (S n).a i) atTop (𝓝 (L.a i)))
    (hx : ∀ i, Tendsto (fun n => (S n).x i) atTop (𝓝 (L.x i)))
    (hC : Tendsto (fun n => (S n).C) atTop (𝓝 L.C))
    {b : ℕ} (e : Fin b → Fin m) (he : StrictMono e)
    {z : ℝ} (hz : ∀ i, L.x (e i) = z) {j : ℕ} (hj : j<2*b) :
    iteratedDeriv j (contact L.p L.a L.C) z = 0 := by
  let : Nonempty (Fin m) := ⟨e ⟨0,by omega⟩⟩
  let ε (n : ℕ) := (1/2:ℝ)^n + ∑ i, |(S n).x (e i)-z|
  have hε : Tendsto ε atTop (𝓝 0) := by
    have he' (i : Fin b) : Tendsto (fun n => |(S n).x (e i)-z|) atTop (𝓝 0) := by
      have h := hx (e i)
      rw [hz i] at h
      simpa using (h.sub_const z).abs
    simpa [ε] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).add (tendsto_finsetSum Finset.univ (fun i _ => he' i))
  have small (n : ℕ) (i : Fin b) : |(S n).x (e i)-z| < ε n := by
    apply (Finset.single_le_sum (fun j _ => abs_nonneg ((S n).x (e j)-z))
      (Finset.mem_univ i)).trans_lt
    exact lt_add_of_pos_left _ (by positivity)
  have root (n : ℕ) : ∃ y, z-ε n < y ∧ y < z+ε n ∧
      contactDerivative (S n).p (S n).a (S n).C j y = 0 := by
    let T := S n
    have hpos (i : Fin m) := zero_lt_one.trans_le (T.sites_Icc i).1
    apply derivative_exists_near_cluster _ (contactDerivative_hasDerivAt T.p T.a hpos T.C)
      (fun i => T.x (e i)) (T.contacts_order.comp he) _ _ _ hj
    · intro i
      linarith only [(abs_lt.mp (small n i)).1]
    · intro i
      linarith only [(abs_lt.mp (small n i)).2]
    · intro i
      exact zero_pair_of_minimum T.p T.a T.weights_pos hpos T.optimal
        (T.contacts_pos (e i)) (T.contacts_eq (e i))
  choose y hyl hyu hzero using root
  have hy : Tendsto y atTop (𝓝 z) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_const_nhds (x:=z)).sub hε)
    (by simpa using (tendsto_const_nhds (x:=z)).add hε)
    (fun n => (hyl n).le) (fun n => (hyu n).le)
  have hh := contactDerivative_tendsto S L hp ha hC hy j
  simp_rw [hzero] at hh
  rw [iteratedDeriv_contact_eq L.p L.a (fun i => zero_lt_one.trans_le (L.sites_Icc i).1)]
  exact tendsto_nhds_unique hh tendsto_const_nhds

end ResetSpan
