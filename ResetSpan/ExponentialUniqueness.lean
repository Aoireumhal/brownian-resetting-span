import ResetSpan.Capacity
noncomputable section
open Set
namespace ResetSpan

def expStage (s : Finset ℝ) (w : ℝ → ℝ) (bs : List ℝ) (q : ℝ) :=
  ∑ a∈s, w a*factor bs a*Real.exp (-a*q)

theorem expStage_step (s : Finset ℝ) (w : ℝ → ℝ) (bs : List ℝ) (b q : ℝ) :
    HasDerivAt (fun z => Real.exp (b*z)*expStage s w bs z)
      (Real.exp (b*q)*expStage s w (b::bs) q) q := by
  have h (z : ℝ) : Real.exp (b*z)*expStage s w bs z =
      ∑ a∈s, (w a*factor bs a)*Real.exp ((b-a)*z) := by
    simp only [expStage,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [show (b-a)*z=b*z+ -a*z by ring,Real.exp_add]; ring
  have hv (a : ℝ) := (((hasDerivAt_id q).const_mul (b-a)).exp).const_mul (w a*factor bs a)
  simp_rw [h]
  apply (HasDerivAt.fun_sum (u := s) (fun a _ => hv a)).congr_deriv
  simp only [Pi.mul_apply,id_eq,mul_one,expStage,Finset.mul_sum,factor]
  apply Finset.sum_congr rfl; intro a _
  rw [show (b-a)*q=b*q+ -a*q by ring,Real.exp_add]; ring

private theorem exp_final (s : Finset ℝ) (w : ℝ → ℝ) {a : ℝ} (ha : a∈s) (hw : w a≠0)
    (q : ℝ) : expStage s w (s.erase a).toList q ≠ 0 := by
  classical
  have hf (bs : List ℝ) (v : ℝ) : factor bs v=0 ↔ v∈bs := by
    induction bs with
    | nil => simp [factor]
    | cons x xs ih => simp [factor,mul_eq_zero,ih,sub_eq_zero,eq_comm]
  rw [expStage,Finset.sum_eq_single_of_mem a ha]
  · apply mul_ne_zero _ (Real.exp_ne_zero _)
    exact mul_ne_zero hw (fun hz => (show a∉(s.erase a).toList by simp) ((hf _ _).mp hz))
  · intro x hx hxa
    have hz := (hf (s.erase a).toList x).mpr (by simpa using Finset.mem_erase.mpr ⟨hxa,hx⟩)
    simp [hz]

theorem Chain.take {P : ℝ → Prop} {u : ℝ} :
    ∀ {n m : ℕ} {l : ℝ}, n≤m → Chain P l u m → Chain P l u n
  | 0,_,_,_,_ => trivial
  | n+1,m+1,_,h,⟨x,hx,hu,hp,ht⟩ => ⟨x,hx,hu,hp,Chain.take (by omega : n≤m) ht⟩

theorem Chain.map {P Q : ℝ → Prop} {u : ℝ} (imp : ∀ x, P x→Q x) :
    ∀ {n l}, Chain P l u n → Chain Q l u n
  | 0,_,_ => trivial
  | _+1,_,⟨x,hx,hu,hp,ht⟩ => ⟨x,hx,hu,imp x hp,Chain.map imp ht⟩

/-- Distinct exponential atoms are determined by k double contacts (up to 2k
atoms), or k double contacts and the mass at zero (up to 2k+1 atoms). -/
theorem exp_weights_zero (s : Finset ℝ) (w : ℝ → ℝ) {k : ℕ} (hk : 0<k)
    (x : Fin k → ℝ) (ho : StrictMono x) (hx : ∀ i, 0<x i)
    (hzero : ∀ i, expStage s w [] (x i)=0)
    (hfirst : ∀ i b, expStage s w [b] (x i)=0)
    (budget : s.card≤2*k ∨ (expStage s w [] 0=0 ∧ s.card≤2*k+1)) :
    ∀ a∈s, w a=0 := by
  classical
  intro a ha
  by_contra hwa
  cases k with
  | zero => omega
  | succ n =>
    let f := expStage s w
    have hF (ls : List ℝ) (b : ℝ) : WeightedStep (f ls) (f (b::ls)) b :=
      fun q _ => expStage_step s w ls b q
    let u := 1+∑ i,x i
    have hu (i) : x i<u := by
      have hh := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset _)) => (hx j).le) (Finset.mem_univ i)
      dsimp [u]; linarith
    generalize he : (s.erase a).toList.reverse = steps
    have heq : steps.reverse=(s.erase a).toList := by simp [← he]
    have hlen : steps.length+1=s.card := by
      rw [← he,List.length_reverse,Finset.length_toList,Finset.card_erase_of_mem ha]
      have := Finset.card_pos.mpr ⟨a,ha⟩
      omega
    cases steps with
    | nil =>
      have hh := exp_final s w ha hwa (x 0)
      rw [←heq] at hh
      exact hh (hzero 0)
    | cons b bs =>
      have hlist : bs.reverse ++ [b]=(s.erase a).toList := by simpa using heq
      have chain : Chain (fun q => f [b] q=0) 0 u (bs.length+1) := by
        rcases budget with hsmall | ⟨hanchor,hsmall⟩
        · have hz := weightedDouble (hF [] b) n (hx 0) (hzero 0)
              (sortedChain (fun i : Fin n => x i.succ) (fun _ _ hij => ho (Fin.succ_lt_succ_iff.mpr hij))
                (fun i => ho (Fin.succ_pos i)) (fun i => hu i.succ) (fun i => ⟨hzero i.succ,hfirst i.succ b⟩))
          have hh : Chain (fun q => f [b] q=0) 0 u (2*n+1) := ⟨x 0,hx 0,hu 0,hfirst 0 b,hz⟩
          exact hh.take (by simp only [List.length_cons] at hlen; omega)
        · have hpairs (i) : Real.exp (b*x i)*f [] (x i)=0 ∧ Real.exp (b*x i)*f [b] (x i)=0 := by
            change Real.exp _*expStage _ _ _ _=0 ∧ Real.exp _*expStage _ _ _ _=0
            simp [hzero,hfirst]
          have hstart : Real.exp (b*0)*expStage s w [] 0=0 := by simp [hanchor]
          have hchain := doubleRolle (expStage_step s w [] b) (n+1) hstart (sortedChain x ho hx hu hpairs)
          exact (hchain.map (fun z hh => (mul_eq_zero.mp hh).resolve_left (Real.exp_ne_zero _))).take (by
            simp only [List.length_cons] at hlen; omega)
      obtain ⟨q,_,_,hq⟩ := applyWeightedList f hF (le_refl 0) bs [b] chain
      rw [hlist] at hq
      exact exp_final s w ha hwa q hq
end ResetSpan
