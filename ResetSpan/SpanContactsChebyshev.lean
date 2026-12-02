import ResetSpan.SpanContactsJetRolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.BigOperators

/-! The confluent exponential system used by the Brownian contact Jacobian. -/

noncomputable section
open Set Polynomial
namespace ResetSpan

private def stepPoly (ls : List ℝ) : ℝ[X] := (ls.map fun b => X+C b).prod

private def affineExpStage (s : Finset ℝ) (w v : ℝ → ℝ) (ls : List ℝ) (q : ℝ) :=
  ∑ a∈s, ((w a+v a*q)*(stepPoly ls).eval (-a)+v a*(stepPoly ls).derivative.eval (-a)) *
    Real.exp (-a*q)

def affineExponential (s : Finset ℝ) (w v : ℝ → ℝ) (q : ℝ) :=
  ∑ a∈s, (w a+v a*q)*Real.exp (-a*q)

private theorem affineExpStage_nil (s : Finset ℝ) (w v : ℝ → ℝ) :
    affineExpStage s w v [] = affineExponential s w v := by
  funext q
  simp [affineExpStage,affineExponential,stepPoly]

private theorem affineExpStage_contDiff (s : Finset ℝ) (w v : ℝ → ℝ) (ls : List ℝ) :
    ContDiff ℝ ⊤ (affineExpStage s w v ls) := by
  unfold affineExpStage
  fun_prop

private theorem affineExpStage_step (s : Finset ℝ) (w v : ℝ → ℝ) (ls : List ℝ) (b q : ℝ) :
    HasDerivAt (affineExpStage s w v ls)
      (affineExpStage s w v (b::ls) q-b*affineExpStage s w v ls q) q := by
  classical
  unfold affineExpStage
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply HasDerivAt.fun_sum
  intro a _
  have h1 := (((hasDerivAt_id q).const_mul (v a)).const_add (w a)).mul_const ((stepPoly ls).eval (-a))
  have h2 := (h1.add_const (v a*(stepPoly ls).derivative.eval (-a))).mul
    (((hasDerivAt_id q).const_mul (-a)).exp)
  convert h2 using 1
  · rfl
  · simp only [stepPoly,List.map_cons,List.prod_cons,derivative_mul,derivative_add,derivative_X,
      derivative_C,add_zero,eval_mul,eval_add,eval_X,eval_C,one_mul,id_eq,mul_one]
    ring

private theorem affineExpStage_weighted (s : Finset ℝ) (w v : ℝ → ℝ) (ls : List ℝ) (b q : ℝ) :
    HasDerivAt (fun x => Real.exp (b*x)*affineExpStage s w v ls x)
      (Real.exp (b*q)*affineExpStage s w v (b::ls) q) q := by
  have h := (((hasDerivAt_id q).const_mul b).exp).mul (affineExpStage_step s w v ls b q)
  convert h using 1
  · rfl
  · simp only [id_eq,mul_one]
    ring

private theorem affineExpStage_jet (s : Finset ℝ) (w v : ℝ → ℝ) (ls : List ℝ) (b q : ℝ)
    (k : ℕ) (h : ∀ j≤k+1, iteratedDeriv j (affineExpStage s w v ls) q = 0) :
    iteratedDeriv k (affineExpStage s w v (b::ls)) q = 0 := by
  have he : affineExpStage s w v (b::ls) = fun x =>
      deriv (affineExpStage s w v ls) x + b*affineExpStage s w v ls x := by
    funext x
    rw [(affineExpStage_step s w v ls b x).deriv]
    ring
  rw [he]
  exact deriv_add_const_mul_vanish ((affineExpStage_contDiff s w v ls).of_le (by simp)).contDiffAt h

private theorem stepPoly_append (ls ms : List ℝ) : stepPoly (ls++ms) = stepPoly ls*stepPoly ms := by
  simp [stepPoly]

private theorem stepPoly_eval_zero_iff (ls : List ℝ) (a : ℝ) :
    (stepPoly ls).eval (-a) = 0 ↔ a ∈ ls := by
  induction ls with
  | nil => simp [stepPoly]
  | cons b ls ih =>
    change ((X+C b)*stepPoly ls).eval (-a) = 0 ↔ a ∈ b::ls
    simp [mul_eq_zero, ih, neg_add_eq_zero]

private theorem stage_isolate_others {s d : Finset ℝ} {a c : ℝ}
    (hc : c∈s) (hne : c≠a)
    (v : ℝ → ℝ) (hvd : ∀ x∉d, v x=0) :
    let ls := (s.erase a).toList ++ (d.erase a).toList
    (stepPoly ls).eval (-c) = 0 ∧ v c*(stepPoly ls).derivative.eval (-c)=0 := by
  classical
  have h1 := (stepPoly_eval_zero_iff (s.erase a).toList c).mpr
    (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hne,hc⟩))
  dsimp
  rw [stepPoly_append]
  constructor
  · simp [h1]
  · by_cases hcd : c∈d
    · have h2 := (stepPoly_eval_zero_iff (d.erase a).toList c).mpr
        (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hne,hcd⟩))
      simp [derivative_mul,h1,h2]
    · simp [hvd c hcd]

/-- Confluent exponential Chebyshev bound. For each site there is one constant
coefficient and, at sites in the selected subset, one affine coefficient. If
the sum of these dimensions is also the total multiplicity of ordered real
zeros, every coefficient vanishes. -/
theorem affineExponential_chebyshev (s d : Finset ℝ) (w v : ℝ → ℝ)
    (hv : ∀ a∉d, v a=0) {l u : ℝ}
    (hzero : JetZeros (affineExponential s w v) u l (s.card+d.card)) :
    ∀ a∈s, w a=0 ∧ v a=0 := by
  classical
  intro a ha
  let core : List ℝ := (s.erase a).toList ++ (d.erase a).toList
  let P := stepPoly core
  have hP : P.eval (-a) ≠ 0 := by
    apply (stepPoly_eval_zero_iff core a).not.mpr
    simp [core]
  have hspos : 0<s.card := Finset.card_pos.mpr ⟨a,ha⟩
  have core_short : core.length < s.card+d.card := by
    simp only [core,List.length_append,Finset.length_toList,Finset.card_erase_of_mem ha]
    have hle := Finset.card_le_card (Finset.erase_subset a d)
    omega
  have others (c : ℝ) (hc : c∈s) (hne : c≠a) :
      P.eval (-c)=0 ∧ v c*P.derivative.eval (-c)=0 :=
    stage_isolate_others hc hne v hv
  have root (ls : List ℝ) (hlen : ls.length < s.card+d.card) :
      ∃ q, affineExpStage s w v ls q=0 := by
    have hh : JetZeros (affineExpStage s w v []) u l (ls.reverse.length+1) := by
      rw [affineExpStage_nil]
      apply hzero.take
      rw [List.length_reverse]
      exact Nat.succ_le_of_lt hlen
    obtain ⟨q,_,hq⟩ := JetZeros.weightedList (affineExpStage s w v)
      (fun ls b q _ => affineExpStage_weighted s w v ls b q)
      (fun ls b q _ k => affineExpStage_jet s w v ls b q k) ls.reverse [] hh
    exact ⟨q,by simpa using hq⟩
  have hVa : v a=0 := by
    by_contra hva
    have hda : a∈d := by by_contra hda; exact hva (hv a hda)
    have hl : (a::core).length < s.card+d.card := by
      simp only [core,List.length_cons,List.length_append,Finset.length_toList,
        Finset.card_erase_of_mem ha,Finset.card_erase_of_mem hda]
      have hdpos : 0<d.card := Finset.card_pos.mpr ⟨a,hda⟩
      omega
    obtain ⟨q,hq⟩ := root (a::core) hl
    unfold affineExpStage at hq
    rw [Finset.sum_eq_single_of_mem a ha] at hq
    · have hE : stepPoly (a::core)=(X+C a)*P := rfl
      rw [hE] at hq
      simp only [eval_mul,eval_add,eval_X,eval_C,neg_add_cancel,zero_mul,mul_zero,
        derivative_mul,derivative_add,derivative_X,derivative_C,add_zero,zero_add,one_mul] at hq
      exact (mul_ne_zero (mul_ne_zero hva hP) (Real.exp_ne_zero _)) hq
    · intro c hc hne
      have hc0 := others c hc hne
      have he : stepPoly (a::core)=(X+C a)*P := rfl
      rw [he]
      simp only [eval_mul,hc0.1,mul_zero,derivative_mul,eval_add,eval_X,eval_C,
        zero_add,←mul_assoc]
      rw [show v c*( -c+a)*P.derivative.eval (-c) =
        (-c+a)*(v c*P.derivative.eval (-c)) by ring,hc0.2,mul_zero,zero_mul]
  refine ⟨?_,hVa⟩
  obtain ⟨q,hq⟩ := root core core_short
  unfold affineExpStage at hq
  rw [Finset.sum_eq_single_of_mem a ha] at hq
  · change ((w a+v a*q)*P.eval (-a)+v a*P.derivative.eval (-a))*Real.exp (-a*q)=0 at hq
    rw [hVa,zero_mul,add_zero,zero_mul,add_zero] at hq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hq).resolve_right (Real.exp_ne_zero _))).resolve_right hP
  · intro c hc hne
    have hc0 := others c hc hne
    change ((w c+v c*q)*P.eval (-c)+v c*P.derivative.eval (-c))*Real.exp (-c*q)=0
    simp [hc0.1,hc0.2]

end ResetSpan
