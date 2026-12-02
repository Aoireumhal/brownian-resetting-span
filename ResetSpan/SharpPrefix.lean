import ResetSpan.Quadratic

noncomputable section
namespace ResetSpan
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The kth ordered optimum satisfies the exact derivative sign threshold
of the 2kth exponential-polynomial derivative. -/
theorem prefix_rate_sharp (p a : ι → ℝ) (hp : ∀ i,0<p i) (ha : ∀ i,0<a i)
    {B C : ℝ} (hab : ∀ i,a i≤B) (hc : 0≤C) (h0 : contact p a C 0=0)
    {m : ℕ} (x : Fin m → ℝ) (ordered : StrictMono x) (hx : ∀i,0<x i)
    (pairs : ∀i,contact p a C (x i)=0 ∧ jet p a C 1 (x i)=0) (j : Fin m) :
    2*((j.val:ℝ)+1)-Real.sqrt (2*((j.val:ℝ)+1)) ≤ B*x j := by
  by_contra! tooSmall
  let n := j.val
  let e : Fin (n+1) → Fin m := fun i => i.castLE (Nat.succ_le_of_lt j.isLt)
  have bp : 0<B := (ha (Classical.arbitrary ι)).trans_le (hab _)
  let u := (2*((n:ℝ)+1)-Real.sqrt (2*((n:ℝ)+1)))/B
  have below (i : Fin (n+1)) : x (e i)<u := by
    have before : e i≤j := by change i.val≤j.val;have := i.isLt; dsimp [n] at this;omega
    apply (ordered.monotone before).trans_lt
    apply (lt_div_iff₀ bp).mpr
    simpa only [mul_comm B (x j)] using tooSmall
  have roots := doubleRolle (contact_deriv p a ha C) (n+1) h0
    (sortedChain (fun i => x (e i)) (fun _ _ ih => ordered (show e _ < e _ from ih))
      (fun i => hx (e i)) below (fun i => pairs (e i)))
  have chain : Chain (fun z => jet p a C 1 z=0) 0 u ((2*n+1)+1) := by
    convert roots using 1 <;> omega
  obtain ⟨z,hz,zu,zero⟩ := iterateRolle _ (jet_deriv p a C) (2*n+1) 1 chain
  have van : jet p a C (2*(n+1)) z=0 := by
    rwa [show 2*(n+1)=1+(2*n+1) by omega]
  have h := (lt_div_iff₀ bp).mp zu
  have sign : Real.sqrt (2*(n+1):ℕ)≤(2*(n+1):ℕ)-B*z := by
    push_cast
    linarith only [h]
  exact (highJet_pos p a hp ha hab hc hz.le (n+1) sign).ne' van

private theorem prefix_sum_identity (m : ℕ) :
    (∑ i : Fin m, (2:ℝ)*((i.val:ℝ)+1))=(m:ℝ)*(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
    ring

theorem summed_sharp_prefix (p a : ι → ℝ) (hp : ∀ i,0<p i) (ha : ∀ i,0<a i)
    {B C : ℝ} (hab : ∀ i,a i≤B) (hc : 0≤C) (h0 : contact p a C 0=0)
    {m : ℕ} (x : Fin m → ℝ) (ordered : StrictMono x) (hx : ∀i,0<x i)
    (pairs : ∀i,contact p a C (x i)=0 ∧ jet p a C 1 (x i)=0) :
    (m:ℝ)*(m+1)-(m:ℝ)*Real.sqrt (m+1)≤B*∑i,x i := by
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>prefix_rate_sharp p a hp ha hab hc h0 x ordered hx pairs i)
  rw [Finset.sum_sub_distrib,prefix_sum_identity,←Finset.mul_sum] at sum
  have cs := Real.sum_sqrt_mul_sqrt_le (s:=Finset.univ) (f:=fun _ : Fin m => (1:ℝ))
    (g:=fun i : Fin m=>2*((i.val:ℝ)+1)) (fun _=>by norm_num) (fun _=>by positivity)
  simp only [Real.sqrt_one,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,prefix_sum_identity,Real.sqrt_mul (Nat.cast_nonneg m)] at cs
  rw [←mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg m)] at cs
  linarith only [sum,cs]

#print axioms summed_sharp_prefix
end ResetSpan
