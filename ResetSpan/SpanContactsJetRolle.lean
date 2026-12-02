import ResetSpan.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Rolle's theorem with arbitrary finite multiplicities. -/

noncomputable section
open Set
namespace ResetSpan

/-- Ordered zeros in an open interval, with total multiplicity recorded in the index. -/
inductive JetZeros (f : ℝ → ℝ) (u : ℝ) : ℝ → ℕ → Prop
  | nil (l : ℝ) : JetZeros f u l 0
  | cons {l q : ℝ} {k n : ℕ} (hl : l<q) (hu : q<u)
      (h : ∀ j≤k, iteratedDeriv j f q = 0) (tail : JetZeros f u q n) :
      JetZeros f u l (k+1+n)

theorem JetZeros.left {f : ℝ → ℝ} {l l' u : ℝ} {n : ℕ} (h : JetZeros f u l n) (hle : l'≤l) :
    JetZeros f u l' n := by
  cases h with
  | nil => exact .nil _
  | cons hl hu h tail => exact .cons (hle.trans_lt hl) hu h tail

theorem JetZeros.nonempty {f : ℝ → ℝ} {l u : ℝ} {n : ℕ} (h : JetZeros f u l n) (hn : 0<n) :
    ∃ q ∈ Ioo l u, f q = 0 := by
  cases h with
  | nil => omega
  | cons hl hu hv _ =>
    exact ⟨_,⟨hl,hu⟩,by simpa only [iteratedDeriv_zero] using hv 0 (Nat.zero_le _)⟩

/-- Multiplication by a smooth scalar preserves vanishing to any specified order. -/
theorem mul_iteratedDeriv_eq_zero {f g : ℝ → ℝ} {q : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f q) (hg : ContDiffAt ℝ n g q)
    (h : ∀ j≤n, iteratedDeriv j f q = 0) :
    iteratedDeriv n (f*g) q = 0 := by
  rw [iteratedDeriv_mul hf hg]
  apply Finset.sum_eq_zero
  intro j hj
  rw [h j (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj)]
  simp

private theorem weighted_gap {f g : ℝ → ℝ} {b L U x y : ℝ}
    (h : ∀ q ∈ Ioo L U, HasDerivAt (fun z => Real.exp (b*z)*f z) (Real.exp (b*q)*g q) q)
    (hL : L<x) (hxy : x<y) (hU : y<U) (hx : f x=0) (hy : f y=0) :
    ∃ z, x<z ∧ z<y ∧ g z=0 := by
  obtain ⟨z,hz,hzero⟩ := exists_hasDerivAt_eq_zero
    (f := fun q => Real.exp (b*q)*f q) (f' := fun q => Real.exp (b*q)*g q)
    hxy (fun q hq =>
      (h q ⟨hL.trans_le hq.1,hq.2.trans_lt hU⟩).continuousAt.continuousWithinAt)
    (by rw [hx,hy,mul_zero,mul_zero])
    (fun q hq => h q ⟨hL.trans hq.1,hq.2.trans hU⟩)
  exact ⟨z,hz.1,hz.2,(mul_eq_zero.mp hzero).resolve_left (Real.exp_ne_zero _)⟩

private theorem weighted_anchor {f g : ℝ → ℝ} {b L U : ℝ}
    (h : ∀ q ∈ Ioo L U, HasDerivAt (fun z => Real.exp (b*z)*f z) (Real.exp (b*q)*g q) q)
    (hJet : ∀ q ∈ Ioo L U, ∀ k,
      (∀ j≤k+1, iteratedDeriv j f q = 0) → iteratedDeriv k g q = 0) :
    ∀ {x n}, L<x → f x=0 → JetZeros f U x n → JetZeros g U x n := by
  intro x n hx hxz hzeros
  induction hzeros with
  | nil => exact .nil _
  | @cons x y k r hxy hyu hy htail ih =>
    have validation : f y = 0 := by
      simpa only [iteratedDeriv_zero] using hy 0 (Nat.zero_le _)
    obtain ⟨z,hxz,hzy,hgz⟩ := weighted_gap h hx hxy hyu hxz validation
    have tail := ih (hx.trans hxy) validation
    have hnext : JetZeros g U z (k+r) := by
      cases k with
      | zero => simpa only [zero_add] using tail.left hzy.le
      | succ k =>
        exact .cons hzy hyu (fun j hj => hJet y ⟨hx.trans hxy,hyu⟩ j
          (fun i hi => hy i (by omega))) tail
    have root : ∀ j≤0, iteratedDeriv j g z=0 := by
      intro j hj
      rw [Nat.eq_zero_of_le_zero hj,iteratedDeriv_zero]
      exact hgz
    have heq : k+1+r=0+1+(k+r) := by omega
    rw [heq]
    exact .cons hxz (hzy.trans hyu) root hnext

/-- A weighted differentiation step loses at most one zero counted with multiplicity. -/
theorem JetZeros.weighted {f g : ℝ → ℝ} {b l u : ℝ}
    (h : ∀ q ∈ Ioo l u, HasDerivAt (fun z => Real.exp (b*z)*f z) (Real.exp (b*q)*g q) q)
    (hJet : ∀ q ∈ Ioo l u, ∀ k,
      (∀ j≤k+1, iteratedDeriv j f q = 0) → iteratedDeriv k g q = 0)
    {n : ℕ} (hz : JetZeros f u l n) : JetZeros g u l (n-1) := by
  cases hz with
  | nil => exact .nil _
  | @cons _ q k r hl hu hv ht =>
    have h0 : f q=0 := by simpa only [iteratedDeriv_zero] using hv 0 (Nat.zero_le _)
    have tail := weighted_anchor h hJet hl h0 ht
    rw [show k+1+r-1 = k+r by omega]
    cases k with
    | zero => simpa only [zero_add] using tail.left hl.le
    | succ k =>
      exact .cons hl hu (fun j hj => hJet q ⟨hl,hu⟩ j (fun i hi => hv i (by omega))) tail

theorem JetZeros.take {f : ℝ → ℝ} {l u : ℝ} {n : ℕ}
    (h : JetZeros f u l n) {m : ℕ} (hm : m≤n) : JetZeros f u l m := by
  induction h generalizing m with
  | nil => rw [Nat.eq_zero_of_le_zero hm]; exact .nil _
  | @cons x y k r hx hy hh ht ih =>
    cases m with
    | zero => exact .nil _
    | succ m =>
      by_cases hmk : m≤k
      · simpa only [Nat.add_zero] using
          JetZeros.cons hx hy (fun j hj => hh j (hj.trans hmk)) (JetZeros.nil (f:=f) (u:=u) y)
      · have he : m+1 = k+1+(m-k) := by omega
        rw [he]
        exact .cons hx hy hh (ih (by omega))

/-- Repeating a family of weighted derivatives extracts a root once one more
zero than the number of operators is available. -/
theorem JetZeros.weightedList (F : List ℝ → ℝ → ℝ) {l u : ℝ}
    (h : ∀ ls b q, q ∈ Ioo l u → HasDerivAt (fun z => Real.exp (b*z)*F ls z)
      (Real.exp (b*q)*F (b::ls) q) q)
    (hJet : ∀ ls b q, q ∈ Ioo l u → ∀ k,
      (∀ j≤k+1, iteratedDeriv j (F ls) q = 0) → iteratedDeriv k (F (b::ls)) q = 0) :
    ∀ todo ls : List ℝ, JetZeros (F ls) u l (todo.length+1) →
      ∃ q ∈ Ioo l u, F (todo.reverse ++ ls) q=0
  | [], ls, hz => by simpa using hz.nonempty (by simp)
  | b::bs, ls, hz => by
    have hlen : (b::bs).length+1 = (bs.length+1)+1 := rfl
    rw [hlen] at hz
    obtain ⟨q,hq,hval⟩ := JetZeros.weightedList F h hJet bs (b::ls)
      (by simpa only [Nat.add_sub_cancel] using hz.weighted (h ls b) (hJet ls b))
    exact ⟨q,hq,by simpa using hval⟩

/-- For an ordinary smooth derivative followed by adding a scalar multiple,
a zero of multiplicity k+2 becomes a zero of multiplicity at least k+1. -/
theorem deriv_add_const_mul_vanish {f : ℝ → ℝ} {q b : ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ (k+1) f q)
    (h : ∀ j≤k+1, iteratedDeriv j f q=0) :
    iteratedDeriv k (fun x => deriv f x+b*f x) q=0 := by
  have hd : ContDiffAt ℝ k (deriv f) q :=
    hf.derivWithin (m:=k) le_rfl
  rw [iteratedDeriv_fun_add hd (contDiffAt_const.mul (hf.of_le (by exact_mod_cast Nat.le_succ k)))]
  change iteratedDeriv k (deriv f) q + iteratedDeriv k (fun x => b • f x) q = 0
  rw [← iteratedDeriv_succ', iteratedDeriv_fun_const_smul_field, h _ le_rfl, h _ (Nat.le_succ _)]
  simp

/-- Assemble a chain from distinct ordered sites with their specified jets. -/
theorem JetZeros.of_strictMono {f : ℝ → ℝ} {u l : ℝ} {n : ℕ}
    (x : Fin n → ℝ) (k : Fin n → ℕ) (hx : StrictMono x)
    (hl : ∀ i, l<x i) (hu : ∀ i, x i<u)
    (hz : ∀ i j, j≤k i → iteratedDeriv j f (x i)=0) :
    JetZeros f u l (∑ i, (k i+1)) := by
  induction n generalizing l with
  | zero => simpa using JetZeros.nil (f:=f) (u:=u) l
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact .cons (hl 0) (hu 0) (hz 0) (ih (fun i => x i.succ) (fun i => k i.succ)
      (fun _ _ h => hx (Fin.succ_lt_succ_iff.mpr h))
      (fun i => hx (Fin.succ_pos i)) (fun i => hu i.succ) (fun i => hz i.succ))

/-- A pointwise implication for each prescribed jet transfers a chain. -/
theorem JetZeros.transfer {f g : ℝ → ℝ} {u l l' : ℝ} {n : ℕ} (hz : JetZeros f u l n)
    (hl : l'≤l)
    (h : ∀ q ∈ Ioo l' u, ∀ k, (∀ j≤k, iteratedDeriv j f q=0) →
      ∀ j≤k, iteratedDeriv j g q=0) :
    JetZeros g u l n := by
  induction hz with
  | nil => exact .nil _
  | cons hL hU hf ht ih =>
    exact .cons hL hU (h _ ⟨hl.trans_lt hL,hU⟩ _ hf)
      (ih (hl.trans hL.le))

end ResetSpan
