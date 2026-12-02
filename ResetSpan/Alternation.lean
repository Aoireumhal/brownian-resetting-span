import ResetSpan.ZeroSteps
import Mathlib.Analysis.Calculus.Deriv.MeanValue
noncomputable section
open Set
namespace ResetSpan

/-- The sign requested at a sample. Zero meets either weak inequality. -/
def Side (p : Bool) (z : ℝ) : Prop := if p then 0 ≤ z else z ≤ 0

theorem side_zero (p : Bool) : Side p 0 := by cases p <;> simp [Side]

def Alt (f : ℝ → ℝ) (p : Bool) (l u : ℝ) : ℕ → Prop
  | 0 => True
  | n+1 => ∃ x, l < x ∧ x < u ∧ Side p (f x) ∧ Alt f (!p) x u n

theorem Alt.left {f : ℝ → ℝ} {p : Bool} {a b u : ℝ} (hab : a ≤ b) :
    ∀ {n}, Alt f p b u n → Alt f p a u n
  | 0, _ => trivial
  | _+1, ⟨x,hx,hu,hs,ht⟩ => ⟨x,hab.trans_lt hx,hu,hs,ht⟩

/-- The weighted derivative has the right endpoint's sign somewhere between two
opposite weak signs. This includes ordinary Rolle when both values are zero. -/
theorem side_gap {f g : ℝ → ℝ} {b a d : ℝ} (hd : WeightedStep f g b)
    (ha : 0 < a) (had : a < d) (p : Bool) (hf : Side p (f a)) (hk : Side (!p) (f d)) :
    ∃ c, a < c ∧ c < d ∧ Side (!p) (g c) := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope
    (fun q => Real.exp (b*q)*f q) (fun q => Real.exp (b*q)*g q) had
    (fun z hz => (hd z (ha.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (ha.trans hz.1))
  refine ⟨c,hc.1,hc.2,?_⟩
  have hdpos := sub_pos.mpr had
  cases p <;> simp [Side] at hf hk ⊢
  · have hsign : 0 ≤ Real.exp (b*c)*g c := he ▸ div_nonneg
          (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hf).trans
          (mul_nonneg (Real.exp_pos _).le hk))) hdpos.le
    exact nonneg_of_mul_nonneg_right hsign (Real.exp_pos _)
  · have hsign : Real.exp (b*c)*g c ≤ 0 := he ▸ div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hk).trans
          (mul_nonneg (Real.exp_pos _).le hf))) hdpos.le
    exact nonpos_of_mul_nonpos_right hsign (Real.exp_pos _)

private theorem altFromAnchor {f g : ℝ → ℝ} {b u : ℝ} (hd : WeightedStep f g b) :
    ∀ (n : ℕ) (p : Bool) {a : ℝ}, 0 < a → Side p (f a) → Alt f (!p) a u n →
       Alt g (!p) a u n
  | 0,_,_,_,_,_ => trivial
  | n+1,p,a,ha,hs,⟨x,hx,hu,hf,ht⟩ => by
    obtain ⟨c,hc,hcx,hg⟩ := side_gap hd ha hx p hs hf
    exact ⟨c,hc,hcx.trans hu,hg,(altFromAnchor hd n (!p) (ha.trans hx) hf ht).left hcx.le⟩

theorem altStep {f g : ℝ → ℝ} {b l u : ℝ} {p : Bool} (hd : WeightedStep f g b)
    (hl : 0 ≤ l) {n : ℕ} (h : Alt f p l u (n+1)) : Alt g (!p) l u n := by
  obtain ⟨x,hx,_,hs,ht⟩ := h
  exact (altFromAnchor hd n p (hl.trans_lt hx) hs ht).left hx.le

def parity : ℕ → Bool | 0 => false | n+1 => !(parity n)

theorem parity_even (n : ℕ) : parity (2*n)=false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.mul_succ,parity,ih]

theorem applyAlt (f : List ℝ → ℝ → ℝ)
    (hd : ∀ acc b, WeightedStep (f acc) (f (b::acc)) b) {l u : ℝ} (hl : 0 ≤ l) :
    ∀ todo acc : List ℝ, Alt (f acc) (parity todo.length) l u (todo.length+1) →
    ∃ z, l < z ∧ z < u ∧ f (todo.reverse ++ acc) z ≤ 0
  | [],_,⟨z,hz,hu,hf,_⟩ => ⟨z,hz,hu,by simpa [Side,parity] using hf⟩
  | b::bs,acc,hc => by
    have h := altStep (hd acc b) hl hc
    obtain ⟨z,hz,hu,hf⟩ := applyAlt f hd hl bs (b::acc) (by simpa [parity] using h)
    exact ⟨z,hz,hu,by simpa using hf⟩

/-- Split a strictly ordered sequence around a point which is not among its elements. -/
theorem splitChain {P : ℝ → Prop} {u y : ℝ} (hny : ¬P y) :
    ∀ {n : ℕ} {l : ℝ}, l < y → y < u → Chain P l u n →
      ∃ i j : ℕ, i+j=n ∧ Chain P l y i ∧ Chain P y u j
  | 0,_,_,_,_ => ⟨0,0,rfl,trivial,trivial⟩
  | n+1,l,hly,hyu,⟨x,hx,hxu,hp,ht⟩ => by
    rcases lt_trichotomy x y with hxy | hxy | hyx
    · obtain ⟨i,j,hij,ha,hb⟩ := splitChain hny hxy hyu ht
      exact ⟨i+1,j,by omega,⟨x,hx,hxy,hp,ha⟩,hb⟩
    · exact (hny (hxy ▸ hp)).elim
    · exact ⟨0,n+1,by omega,trivial,⟨x,hyx,hxu,hp,ht⟩⟩

private theorem altRight {f g : ℝ → ℝ} {b u : ℝ} (hd : WeightedStep f g b) :
    ∀ (n : ℕ) {y : ℝ}, 0 < y → f y ≤ 0 → Chain (fun q => f q=0 ∧ g q=0) y u n →
      Alt g true y u (2*n)
  | 0,_,_,_,_ => trivial
  | n+1,y,hy,hfy,⟨x,hx,hxu,⟨hf,hg⟩,ht⟩ => by
    obtain ⟨c,hc,hcx,hsg⟩ := side_gap hd hy hx false hfy (by simp [hf,Side])
    rw [Nat.mul_succ]
    exact ⟨c,hc,hcx.trans hxu,hsg,x,hcx,hxu,by simp [hg,Side],altRight hd n (hy.trans hx) hf.le ht⟩

private theorem altLeftGap {f g : ℝ → ℝ} {b y u : ℝ} (hd : WeightedStep f g b)
    (hyu : y<u) (hfy : f y ≤ 0) {r : ℕ} (right : Alt g true y u r) :
    ∀ (n : ℕ) {a : ℝ}, 0<a → a<y → f a=0 → Chain (fun q => f q=0 ∧ g q=0) a y n →
       Alt g false a u (2*n+r+1)
  | 0,a,ha,hay,hfa,_ => by
    obtain ⟨c,hc,hcy,hsg⟩ := side_gap hd ha hay true (by simp [hfa,Side]) hfy
    simp only [Nat.mul_zero,Nat.zero_add]
    exact ⟨c,hc,hcy.trans hyu,hsg,right.left hcy.le⟩
  | n+1,a,ha,hay,hfa,⟨x,hx,hxy,⟨hf,hg⟩,ht⟩ => by
    obtain ⟨c,hc,hcx,hsg⟩ := side_gap hd ha hx true (by simp [hfa,Side]) (by simp [hf,Side])
    rw [show 2*(n+1)+r+1=(2*n+r+1)+2 by omega]
    exact ⟨c,hc,hcx.trans (hxy.trans hyu),hsg,x,hcx,hxy.trans hyu,by simp [hg,Side],
      altLeftGap hd hyu hfy right n (ha.trans hx) hxy hf ht⟩

/-- For m double contacts, inserting one nonpositive sample at a distinct point
produces 2m alternating weak signs in the weighted derivative. -/
theorem double_to_alt {f g : ℝ → ℝ} {b y u : ℝ} (hd : WeightedStep f g b)
    (hy : 0<y) (hyu : y<u) (hfy : f y≤0) {m : ℕ}
    (hny : ¬(f y=0 ∧ g y=0))
    (h : Chain (fun q => f q=0 ∧ g q=0) 0 u m) :
    Alt g true 0 u (2*m) := by
  obtain ⟨nl,nr,he,hl,hr⟩ := splitChain hny hy hyu h
  have right := altRight hd nr hy hfy hr
  cases nl with
  | zero => simpa [← he] using right.left hy.le
  | succ n =>
    obtain ⟨x,hx,hxy,⟨hf,hg⟩,ht⟩ := hl
    rw [show 2*m = (2*n+2*nr+1)+1 by omega]
    exact ⟨x,hx,hxy.trans hyu,by simp [hg,Side],altLeftGap hd hyu hfy right n hx hxy hf ht⟩
end ResetSpan
