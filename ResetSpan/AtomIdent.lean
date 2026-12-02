import ResetSpan.ExponentialUniqueness
import ResetSpan.Confluent
import Mathlib.Order.WellFounded
noncomputable section
open Set
namespace ResetSpan.Quadrature

def atomCoeff {k : ℕ} (y w : Fin k → ℝ) (a : ℝ) := ∑ i, if y i=a then w i else 0

theorem atomCoeff_zero {k : ℕ} (y w : Fin k → ℝ) (a : ℝ) (h : a ∉ Set.range y) :
    atomCoeff y w a=0 := by
  unfold atomCoeff
  apply Finset.sum_eq_zero; intro i _
  simp [show y i≠a from fun e => h ⟨i,e⟩]

theorem atomCoeff_at {k : ℕ} (y w : Fin k → ℝ) (hy : Function.Injective y) (i : Fin k) :
    atomCoeff y w (y i) = w i := by
  unfold atomCoeff
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [show y j≠y i from fun h => hne (hy h)]
  · simp

theorem atomCoeff_sum {k : ℕ} (y w : Fin k → ℝ) (S : Finset ℝ) (inside : ∀ i, y i ∈ S)
    (f : ℝ → ℝ) : (∑ a∈S, atomCoeff y w a * f a) = ∑ i, w i*f (y i) := by
  classical
  simp only [atomCoeff,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (y i)]
  · simp
  · intro a _ ha; simp [Ne.symm ha]
  · exact fun h => (h (inside i)).elim

/-- Two finite positive ordered atomic laws are the same if all their point
masses agree. This also recovers the labels because the orders are strict. -/
theorem ordered_ext {k : ℕ} (y w y' w' : Fin k → ℝ)
    (hy : StrictMono y) (hy' : StrictMono y') (hw : ∀ i,w i≠0) (hw' : ∀ i,w' i≠0)
    (same : ∀ a, atomCoeff y w a=atomCoeff y' w' a) : y=y' ∧ w=w' := by
  have ranges : Set.range y=Set.range y' := by
    ext a
    constructor
    · rintro ⟨i,rfl⟩
      by_contra hn
      have hh := same (y i)
      rw [atomCoeff_at _ _ hy.injective,atomCoeff_zero _ _ _ hn] at hh
      exact hw i hh
    · rintro ⟨i,rfl⟩
      by_contra hn
      have hh := same (y' i)
      rw [atomCoeff_at _ _ hy'.injective,atomCoeff_zero _ _ _ hn] at hh
      exact hw' i hh.symm
  have he := (hy.range_inj_of_wellFoundedLT hy').mp ranges
  subst y'
  exact ⟨rfl,funext fun i => (atomCoeff_at _ _ hy.injective i).symm.trans
    ((same (y i)).trans (atomCoeff_at _ _ hy.injective i))⟩

def atomicEval {k : ℕ} (y w : Fin k → ℝ) (d b : ℝ) (f : ℝ → ℝ) :=
  (∑ i, w i*f (y i)) + d*f b

/-- Equality from k double contacts, with one shared additional location b.
If its coefficient differs, the value at zero supplies the last condition. -/
theorem identify_jets {k : ℕ} (hk : 0<k) (y w y' w' : Fin k → ℝ) (b d d' : ℝ)
    (x : Fin k → ℝ) (ho : StrictMono x) (hx : ∀ i,0<x i)
    (val : ∀ i, atomicEval y w d b (fun a => Real.exp (-a*x i)) =
      atomicEval y' w' d' b (fun a => Real.exp (-a*x i)))
    (der : ∀ i, atomicEval y w d b (fun a => (-a)*Real.exp (-a*x i)) =
      atomicEval y' w' d' b (fun a => (-a)*Real.exp (-a*x i)))
    (extra : d=d' ∨ atomicEval y w d b (fun _ => 1)=atomicEval y' w' d' b (fun _ => 1)) :
    ∀ a, atomCoeff y w a - atomCoeff y' w' a + (if a=b then d-d' else 0) = 0 := by
  classical
  let Y := Finset.univ.image y ∪ Finset.univ.image y'
  let S := if d=d' then Y else insert b Y
  let W (a : ℝ) := atomCoeff y w a-atomCoeff y' w' a+(if a=b then d-d' else 0)
  have hsub : Y ⊆ S := by by_cases he : d=d' <;> simp [S,he]
  have hy (i : Fin k) : y i∈S := hsub (Finset.mem_union_left _ (Finset.mem_image_of_mem y (Finset.mem_univ i)))
  have hy' (i : Fin k) : y' i∈S := hsub (Finset.mem_union_right _ (Finset.mem_image_of_mem y' (Finset.mem_univ i)))
  have summ (f : ℝ → ℝ) : ∑ a∈S,W a*f a = atomicEval y w d b f-atomicEval y' w' d' b f := by
    have hb : (∑ a∈S, (if a=b then d-d' else 0)*f a) = (d-d')*f b := by
      by_cases he : d=d'
      · simp [he]
      · have hb : b∈S := by simp [S,he]
        rw [Finset.sum_eq_single_of_mem b hb]
        · simp
        · intro a _ ha; simp [ha]
    simp only [W,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      atomCoeff_sum _ _ S hy,atomCoeff_sum _ _ S hy',hb,atomicEval]
    ring
  have hz (i : Fin k) : expStage S W [] (x i)=0 := by
    simpa [expStage,factor,summ,val] using sub_eq_zero.mpr (val i)
  have hd (i : Fin k) (c : ℝ) : expStage S W [c] (x i)=0 := by
    have hd := (summ (fun a => (-a)*Real.exp (-a*x i))).trans (sub_eq_zero.mpr (der i))
    have hv := (summ (fun a => Real.exp (-a*x i))).trans (sub_eq_zero.mpr (val i))
    calc
      _ = c*(∑ a∈S,W a*Real.exp (-a*x i))+(∑ a∈S,W a*((-a)*Real.exp (-a*x i))) := by
        simp only [expStage,factor,mul_one,Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro a _; ring
      _ = 0 := by rw [hd,hv]; ring
  have card : Y.card ≤ 2*k := by
    have ha := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := y)
    have hb := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := y')
    have hu := Finset.card_union_le (Finset.univ.image y) (Finset.univ.image y')
    simp only [Finset.card_univ,Fintype.card_fin] at ha hb
    dsimp [Y]; omega
  have bound : S.card≤2*k ∨ (expStage S W [] 0=0 ∧ S.card≤2*k+1) := by
    by_cases h : d=d'
    · exact Or.inl (by simpa [S,h] using card)
    · right
      constructor
      · have e := (summ (fun _ => 1)).trans (sub_eq_zero.mpr (extra.resolve_left h))
        simpa [expStage,factor] using e
      · simpa [S,h] using (Finset.card_insert_le b Y).trans (Nat.succ_le_succ card)
  have inside := exp_weights_zero S W hk x ho hx hz hd bound
  intro a
  by_cases ha : a∈S
  · exact inside a ha
  · have hny : a∉Set.range y := fun ⟨i,hi⟩ => ha (hi ▸ hy i)
    have hny' : a∉Set.range y' := fun ⟨i,hi⟩ => ha (hi ▸ hy' i)
    rw [atomCoeff_zero _ _ _ hny,atomCoeff_zero _ _ _ hny']
    by_cases he : d=d'
    · simp [he]
    · have hb : a≠b := fun eq => ha (eq ▸ (by simp [S,he] : b∈S))
      simp [hb]
end ResetSpan.Quadrature
