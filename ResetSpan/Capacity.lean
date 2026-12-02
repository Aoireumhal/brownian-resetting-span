import ResetSpan.Operator
import ResetSpan.ZeroSteps
import ResetSpan.Lower

noncomputable section
open Set
namespace ResetSpan

theorem signed_nil_mean {ι : Type*} [Fintype ι] [Nonempty ι] (p a : ι → ℝ)
    (hp : ∀ i, 0 < p i) (ha : ∀ i, 0 < a i) (hs : ∑ i,p i = 1) (C q : ℝ) (hq : 0 < q) :
    signed p a [] C q = laplace p a q * (meanTime p a q - C) := by
  rw [signed_nil p a ha hs C q hq,meanTime]
  field_simp [hq.ne',(laplace_pos p a hp q).ne'] <;> ring

/-! Ordering the positive minimizers is harmless. Their square-root rates are the
coordinates used in the mean-time formula. The bound even allows coincident sites. -/
theorem no_excess_minimizers {ι : Type*} [Fintype ι] [Nonempty ι] (p a : ι → ℝ)
    (hp : ∀ i, 0 < p i) (ha : ∀ i, 0 < a i) (hs : ∑ i,p i=1)
    (x : Fin (Fintype.card ι + 1) → ℝ) (hord : StrictMono x) (hx : ∀ i, 0 < x i)
    (hmin : ∀ i y, 0 < y → meanTime p a (x i) ≤ meanTime p a y) : False := by
  classical
  let sites := (Finset.univ : Finset ι).toList.map a
  have hcov (i : ι) : a i ∈ sites :=
    List.mem_map.mpr ⟨i, by simp, rfl⟩
  have hlen : (doubled sites).length = 2 * Fintype.card ι := by simp [doubled_length,sites]
  generalize he : (doubled sites).reverse = steps
  have hsteps : steps.length = 2*Fintype.card ι := by rw [← he,List.length_reverse,hlen]
  have hcard := Fintype.card_pos (α := ι)
  cases steps with
  | nil => simp at hsteps
  | cons b bs =>
    let C := meanTime p a (x 0)
    let f := fun (ls : List ℝ) (q : ℝ) => signed p a ls C q
    have hd (ls : List ℝ) (b : ℝ) : WeightedStep (f ls) (f (b::ls)) b := signedStep p a ha ls b C
    have hval (i) : f [] (x i) = 0 := by
      change signed p a [] C (x i) = 0
      rw [signed_nil_mean p a hp ha hs C _ (hx i)]
      have hc : meanTime p a (x i) = C := le_antisymm (hmin i _ (hx 0)) (hmin 0 _ (hx i))
      rw [hc,sub_self,mul_zero]
    have hpair (i) : f [] (x i) = 0 ∧ f [b] (x i) = 0 := by
      refine ⟨hval i,?_⟩
      have hglobal : IsMinOn (fun q => Real.exp (b*q)*f [] q) (Ioi 0) (x i) := by
        intro q hq
        change Real.exp (b*x i)*f [] (x i) ≤ Real.exp (b*q)*f [] q
        rw [hval,mul_zero]
        apply mul_nonneg (Real.exp_pos _).le
        change 0 ≤ signed p a [] C q
        rw [signed_nil_mean p a hp ha hs C q hq]
        exact mul_nonneg (laplace_pos p a hp q).le (sub_nonneg.mpr (hmin 0 q hq))
      have he' := (hglobal.isLocalMin (Ioi_mem_nhds (hx i))).hasDerivAt_eq_zero (hd [] b _ (hx i))
      exact (mul_eq_zero.mp he').resolve_left (Real.exp_ne_zero _)
    let u := 1 + ∑ i,x i
    have hu (i) : x i < u := by
      have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset _)) => (hx j).le)
        (Finset.mem_univ i)
      dsimp [u]; linarith
    have hz := weightedDouble (hd [] b) (Fintype.card ι) (hx 0) (hval 0)
      (sortedChain (fun i => x i.succ) (fun _ _ hij => hord (Fin.succ_lt_succ_iff.mpr hij))
        (fun i => hord (Fin.succ_pos i)) (fun i => hu i.succ) (fun i => hpair i.succ))
    have hcount : bs.length+1 = 2*Fintype.card ι := hsteps
    obtain ⟨q,hq,_,hzero⟩ := applyWeightedList f hd (hx 0).le bs [b] (hcount ▸ hz)
    have heq : bs.reverse ++ [b] = doubled sites := by
      have h := congrArg List.reverse he
      simpa using h.symm
    rw [heq] at hzero
    exact (signed_positive p a hp ha sites hcov C q ((hx 0).trans hq)).ne' hzero
end ResetSpan
