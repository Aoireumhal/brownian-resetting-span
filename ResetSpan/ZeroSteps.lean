import ResetSpan.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Rolle chains on the positive half-line for a differential operator D+b. -/
noncomputable section
open Set
namespace ResetSpan

def WeightedStep (f g : ℝ → ℝ) (b : ℝ) :=
  ∀ x, 0 < x → HasDerivAt (fun z => Real.exp (b*z)*f z) (Real.exp (b*x)*g x) x

private theorem gap {f g : ℝ → ℝ} {b l r : ℝ} (h : WeightedStep f g b) (hl : 0 < l)
    (hlt : l < r) (hfl : f l = 0) (hfr : f r = 0) : ∃ z, l < z ∧ z < r ∧ g z = 0 := by
  have hh := exists_hasDerivAt_eq_zero (f := fun z => Real.exp (b*z)*f z)
    (f' := fun z => Real.exp (b*z)*g z) hlt
    (fun z hz => (h z (hl.trans_le hz.1)).continuousAt.continuousWithinAt)
    (by rw [hfl,hfr,mul_zero,mul_zero]) (fun z hz => h z (hl.trans hz.1))
  obtain ⟨z,hz,he⟩ := hh
  exact ⟨z,hz.1,hz.2,(mul_eq_zero.mp he).resolve_left (Real.exp_ne_zero _)⟩

private theorem fromAnchor {f g : ℝ → ℝ} {b u : ℝ} (h : WeightedStep f g b) :
    ∀ (n : ℕ) {l : ℝ}, 0 < l → f l = 0 → Chain (fun x => f x = 0) l u n →
       Chain (fun x => g x = 0) l u n
  | 0,_,_,_,_ => trivial
  | n+1,_,hl,hz,⟨x,hx,hu,hfx,ht⟩ => by
    obtain ⟨c,hc,hcx,hg⟩ := gap h hl hx hz hfx
    exact ⟨c,hc,hcx.trans hu,hg,(fromAnchor h n (hl.trans hx) hfx ht).left hcx.le⟩

theorem weightedChain {f g : ℝ → ℝ} {b l u : ℝ} (h : WeightedStep f g b) (hl : 0 ≤ l)
    {n : ℕ} (hz : Chain (fun x => f x = 0) l u (n+1)) :
    Chain (fun x => g x = 0) l u n := by
  obtain ⟨x,hx,_,hfx,ht⟩ := hz
  exact (fromAnchor h n (hl.trans_lt hx) hfx ht).left hx.le

theorem weightedDouble {f g : ℝ → ℝ} {b u : ℝ} (h : WeightedStep f g b) :
    ∀ (n : ℕ) {l : ℝ}, 0 < l → f l = 0 →
       Chain (fun x => f x = 0 ∧ g x = 0) l u n → Chain (fun x => g x = 0) l u (2*n)
  | 0,_,_,_,_ => trivial
  | n+1,_,hl,hz,⟨x,hx,hu,⟨hfx,hgx⟩,ht⟩ => by
    obtain ⟨c,hc,hcx,hg⟩ := gap h hl hx hz hfx
    rw [Nat.mul_succ]
    exact ⟨c,hc,hcx.trans hu,hg,x,hcx,hu,hgx,weightedDouble h n (hl.trans hx) hfx ht⟩

theorem applyWeightedList (f : List ℝ → ℝ → ℝ)
    (hd : ∀ acc b, WeightedStep (f acc) (f (b::acc)) b) {l u : ℝ} (hl : 0 ≤ l) :
    ∀ todo acc : List ℝ, Chain (fun x => f acc x = 0) l u (todo.length+1) →
    ∃ z, l < z ∧ z < u ∧ f (todo.reverse ++ acc) z = 0
  | [],_,⟨z,hz,hu,hf,_⟩ => ⟨z,hz,hu,by simpa using hf⟩
  | b::bs,acc,hc => by
    obtain ⟨z,hz,hu,hf⟩ := applyWeightedList f hd hl bs (b::acc) (weightedChain (hd acc b) hl hc)
    exact ⟨z,hz,hu,by simpa using hf⟩
end ResetSpan
