import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.Linarith

/-! Strictly ordered zeros and Rolle's theorem with prescribed double contacts. -/
namespace ResetSpan
open Set

def Chain (P : ℝ → Prop) (l u : ℝ) : ℕ → Prop
  | 0 => True
  | n+1 => ∃ x, l < x ∧ x < u ∧ P x ∧ Chain P x u n

theorem Chain.left {P : ℝ → Prop} {a b u : ℝ} (hab : a ≤ b) :
    ∀ {n}, Chain P b u n → Chain P a u n
  | 0, _ => trivial
  | _+1, ⟨x,hx,hu,hp,ht⟩ => ⟨x,hab.trans_lt hx,hu,hp,ht⟩

private theorem rolleInside {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    {a b : ℝ} (hab : a < b) (hz : f a = f b) :
    ∃ c, a < c ∧ c < b ∧ g c = 0 := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_zero hab
    ((continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn) hz (fun x _ => hd x)
  exact ⟨c,hc.1,hc.2,he⟩

theorem rolleFromAnchor {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    {u : ℝ} : ∀ (n : ℕ) {a : ℝ}, f a = 0 →
      Chain (fun x => f x = 0) a u n → Chain (fun x => g x = 0) a u n
  | 0, _, _, _ => trivial
  | n+1, a, ha, ⟨x,hx,hu,hz,ht⟩ => by
      obtain ⟨c,hac,hcx,hc⟩ := rolleInside hd hx (ha.trans hz.symm)
      exact ⟨c,hac,hcx.trans hu,hc,(rolleFromAnchor hd n hz ht).left hcx.le⟩

theorem rolleChain {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    {l u : ℝ} {n : ℕ} (h : Chain (fun x => f x = 0) l u (n+1)) :
    Chain (fun x => g x = 0) l u n := by
  obtain ⟨x,hx,_,hz,ht⟩ := h
  exact (rolleFromAnchor hd n hz ht).left hx.le

theorem doubleRolle {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x) {u : ℝ} :
    ∀ (n : ℕ) {a : ℝ}, f a = 0 → Chain (fun x => f x = 0 ∧ g x = 0) a u n →
      Chain (fun x => g x = 0) a u (2*n)
  | 0, _, _, _ => trivial
  | n+1, a, ha, ⟨x,hx,hu,⟨hz,hg⟩,ht⟩ => by
    obtain ⟨c,hac,hcx,hc⟩ := rolleInside hd hx (ha.trans hz.symm)
    rw [Nat.mul_succ]
    exact ⟨c,hac,hcx.trans hu,hc,x,hcx,hu,hg,doubleRolle hd n hz ht⟩

theorem iterateRolle (f : ℕ → ℝ → ℝ)
    (hd : ∀ k x, HasDerivAt (f k) (f (k+1) x) x) {l u : ℝ} :
    ∀ (n k : ℕ), Chain (fun x => f k x = 0) l u (n+1) →
      ∃ x, l < x ∧ x < u ∧ f (k+n) x = 0
  | 0, k, ⟨x,hx,hu,hz,_⟩ => ⟨x,hx,hu,by simpa using hz⟩
  | n+1, k, h => by
    obtain ⟨x,hx,hu,hz⟩ := iterateRolle f hd n (k+1) (rolleChain (hd k) h)
    exact ⟨x,hx,hu,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hz⟩

end ResetSpan
