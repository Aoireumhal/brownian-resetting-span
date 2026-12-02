import ResetSpan.Model
import ResetSpan.Rolle
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace ResetSpan
open Set

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private theorem first_term (p a C q : ℝ) (ha : 0 < a) :
    jetTerm p a C 1 q = p * Real.exp (-a*q) * (-a + C*q*(2-a*q)) := by
  simp [jetTerm]
  field_simp [ha.ne'] <;> ring

theorem stationary_location (p a : ι → ℝ) (hp : ∀ i, 0 < p i) {l C q : ℝ}
    (hl : 0 < l) (ha : ∀ i, l ≤ a i) (hc : 0 ≤ C) (hq : 0 < q)
    (hz : jet p a C 1 q = 0) : l*q < 2 := by
  by_contra! h
  have hn : jet p a C 1 q < 0 := by
    apply Finset.sum_neg (s := Finset.univ) _ Finset.univ_nonempty
    intro i _
    have ha' := hl.trans_le (ha i)
    rw [first_term _ _ _ _ ha']
    have hx := h.trans (mul_le_mul_of_nonneg_right (ha i) hq.le)
    have hprod := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc hq.le) (sub_nonpos.mpr hx)
    exact mul_neg_of_pos_of_neg (mul_pos (hp i) (Real.exp_pos _)) (by linarith)
  linarith

theorem highJet_pos (p a : ι → ℝ) (hp : ∀ i, 0 < p i) (ha : ∀ i, 0 < a i)
    {B C q : ℝ} (hb : ∀ i, a i ≤ B) (hc : 0 ≤ C) (hq : 0 ≤ q) (m : ℕ)
    (hgap : Real.sqrt (2*m:ℕ) ≤ (2*m:ℕ)-B*q) :
    0 < jet p a C (2*m) q := by
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  have hx : Real.sqrt (2*m:ℕ) ≤ (2*m:ℕ)-a i*q :=
    hgap.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (hb i) hq) _)
  have hsq : (2*m:ℕ) ≤ (a i*q-(2*m:ℕ))^2 := by
    have h := mul_self_le_mul_self (Real.sqrt_nonneg _) hx
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ (2*m:ℕ) by positivity)]
  unfold jetTerm
  rw [pow_mul]
  have he : 0 < (-a i)^2 := sq_pos_of_ne_zero (neg_ne_zero.mpr (ha i).ne')
  have hbr := add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha i)) (mul_nonneg hc (sub_nonneg.mpr hsq))
  exact mul_pos (mul_pos (div_pos (mul_pos (hp i) (pow_pos he _)) (sq_pos_of_pos (ha i))) (Real.exp_pos _)) hbr

theorem sortedChain {P : ℝ → Prop} {u : ℝ} :
    ∀ {k : ℕ} (x : Fin k → ℝ) {l : ℝ}, StrictMono x → (∀ i, l < x i) →
    (∀ i, x i < u) → (∀ i, P (x i)) → Chain P l u k
  | 0, _, _, _, _, _, _ => trivial
  | _+1, x, _, h, hl, hu, hp =>
    ⟨x 0,hl 0,hu 0,hp 0,sortedChain (fun i => x i.succ)
      (fun _ _ hij => h (Fin.succ_lt_succ_iff.mpr hij))
      (fun i => h (Fin.succ_pos i)) (fun i => hu i.succ) (fun i => hp i.succ)⟩

/-- Every finite reset law with m distinct minimizing positive square-root rates
has support ratio strictly larger than m − sqrt(2m)/2. Positions need not be normalized. -/
theorem span_of_minimizers (p a : ι → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i,p i = 1)
    {l B : ℝ} (hl : 0 < l) (hal : ∀ i, l ≤ a i) (hab : ∀ i, a i ≤ B)
    {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (horder : StrictMono x) (hx : ∀ i, 0 < x i)
    (hmin : ∀ i y, 0 < y → meanTime p a (x i) ≤ meanTime p a y) :
    (m:ℝ) - Real.sqrt (2*m:ℕ)/2 < B/l := by
  cases m with
  | zero => omega
  | succ n =>
    let C := meanTime p a (x 0)
    have ha : ∀ i, 0 < a i := fun i => hl.trans_le (hal i)
    have hc : 0 < C := div_pos (sub_pos.mpr (laplace_lt_one p a hp ha hs (hx 0)))
      (mul_pos (sq_pos_of_pos (hx 0)) (laplace_pos p a hp _))
    have hpair (i) := zero_pair_of_minimum p a hp ha (hmin 0) (hx i)
      (le_antisymm (hmin 0 _ (hx i)) (hmin i _ (hx 0)))
    have hu (i) : x i < 2/l := by
      apply (lt_div_iff₀ hl).mpr
      simpa [mul_comm] using stationary_location p a hp hl hal hc.le (hx i) (hpair i).2
    have h0 : contact p a C 0 = 0 := by simp [contact,laplace,hs]
    have hroots := doubleRolle (contact_deriv p a ha C) (n+1) h0
      (sortedChain x horder hx hu hpair)
    have hc' : Chain (fun z => jet p a C 1 z = 0) 0 (2/l) ((2*n+1)+1) := by
      convert hroots using 1 <;> omega
    obtain ⟨z,hz,hzu,hzero⟩ := iterateRolle _ (jet_deriv p a C) (2*n+1) 1 hc'
    have hz' : jet p a C (2*(n+1)) z = 0 := by
      rw [show 2*(n+1) = 1+(2*n+1) by omega]
      exact hzero
    by_contra! hsmall
    have hB : 0 < B := (ha (Classical.arbitrary ι)).trans_le (hab _)
    have hzB : B*z < 2*(B/l) := by
      calc B*z < B*(2/l) := mul_lt_mul_of_pos_left hzu hB
           _ = 2*(B/l) := by ring
    have hg : Real.sqrt (2*(n+1):ℕ) ≤ (2*(n+1):ℕ)-B*z := by
      push_cast at hsmall ⊢
      linarith
    exact (highJet_pos p a hp ha hab hc.le hz.le (n+1) hg).ne' hz'
end ResetSpan
