import ResetSpan.SpanContactsLower
import ResetSpan.SpanContactsCapacity
import ResetSpan.ContactOrientation

/-! Sorted clusters and exact even contact orders at the infimum of the physical span. -/

noncomputable section
open Finset Set Filter
open scoped Topology
namespace ResetSpan

/-- Partition of the limiting optimal rates by their distinct values. -/
structure ContactPartition {m : ℕ} (x : Fin m → ℝ) (l : ℕ) where
  c : Fin l → ℝ
  b : Fin l → ℕ
  order : StrictMono c
  b_pos : ∀ i, 0<b i
  sum_b : ∑ i,b i = m
  indices : ∀ i, Fin (b i) → Fin m
  indices_order : ∀ i, StrictMono (indices i)
  value : ∀ i j, x (indices i j) = c i

theorem exists_contactPartition {m : ℕ} (x : Fin m → ℝ) : ∃ l, Nonempty (ContactPartition x l) := by
  classical
  let s := (univ : Finset (Fin m)).image x
  let c := s.orderEmbOfFin rfl
  let t (i : Fin s.card) := (univ : Finset (Fin m)).filter (fun j => x j = c i)
  have hmem (i : Fin s.card) : c i ∈ s := s.orderEmbOfFin_mem rfl i
  have hs (i : Fin s.card) : (t i).Nonempty := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (hmem i)
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let b (i : Fin s.card) := (t i).card
  let idx (i : Fin s.card) := (t i).orderEmbOfFin rfl
  have hval (i : Fin s.card) (j : Fin (b i)) : x (idx i j) = c i :=
    (mem_filter.mp ((t i).orderEmbOfFin_mem rfl j)).2
  refine ⟨s.card, ⟨⟨c,b,c.strictMono,fun i => card_pos.mpr (hs i),?_,fun i => idx i,
    fun i => (idx i).strictMono,hval⟩⟩⟩
  have heq := card_eq_sum_card_fiberwise (s:=(univ : Finset (Fin m))) (t:=s) (f:=x)
    (fun j _ => mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  rw [card_univ,Fintype.card_fin] at heq
  rw [heq]
  let g (y : ℝ) := ((univ : Finset (Fin m)).filter (fun j => x j=y)).card
  change (∑ i, g (c i)) = ∑ y∈s,g y
  calc
    _ = ∑ y ∈ univ.image c,g y := (sum_image c.injective.injOn).symm
    _ = _ := by rw [s.image_orderEmbOfFin_univ rfl]

theorem ContactPartition.center_pos {m l : ℕ} {x : Fin m → ℝ} (H : ContactPartition x l)
    (hx : ∀ j, 0<x j) (i : Fin l) : 0<H.c i := by
  let j : Fin (H.b i) := ⟨0,H.b_pos i⟩
  rw [← H.value i j]
  exact hx _

theorem ContactPartition.exact_order {m l : ℕ} (hm : 0<m) (L : ContactLimit m)
    (H : ContactPartition L.x l) (hp : ∀ i,0<L.p i) 
    (hj : ∀ i j, j<2*H.b i → iteratedDeriv j (contact L.p L.a L.C) (H.c i)=0) (i : Fin l) :
    iteratedDeriv (2*H.b i) (contact L.p L.a L.C) (H.c i) < 0 := by
  classical
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let f := contact L.p L.a L.C
  let k (j : Fin l) := 2*H.b j - 1 + if j=i then 1 else 0
  let u := 1+∑ j,H.c j
  have hcp := H.center_pos L.contacts_pos
  have hcu (j : Fin l) : H.c j<u := by
    have h := single_le_sum (f:=H.c) (fun j _ => (hcp j).le) (mem_univ j)
    dsimp [u]; linarith
  have hne : iteratedDeriv (2*H.b i) f (H.c i) ≠ 0 := by
    intro hz
    have hj' (j : Fin l) (r : ℕ) (hr : r ≤ k j) : iteratedDeriv r f (H.c j)=0 := by
      have hb := H.b_pos j
      by_cases hjj : j=i
      · subst j
        simp [k] at hr
        rcases lt_or_ge r (2*H.b i) with h | h
        · exact hj _ _ h
        · have he : r=2*H.b i := by omega
          simpa [he] using hz
      · simp [k,hjj] at hr
        exact hj _ _ (by omega)
    have hz' := JetZeros.of_strictMono (l:=0) H.c k H.order hcp hcu hj'
    have hcap := contact_order_capacity L.p L.a hp
      (fun j => zero_lt_one.trans_le (L.sites_Icc j).1) L.weights_sum L.C le_rfl hz'
    have hsum : (∑ j,(k j+1)) = 2*m+1 := by
      calc
        _ = ∑ j, (2*H.b j + if j=i then 1 else 0) := by
          apply sum_congr rfl
          intro j _
          have := H.b_pos j
          dsimp [k]
          omega
        _ = _ := by rw [sum_add_distrib,←mul_sum,H.sum_b]; simp
    rw [hsum,Fintype.card_fin] at hcap
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact h
  have hb := H.b_pos i
  obtain ⟨j,hj'⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have h2 : 2*H.b i=2*j+2 := by omega
  rw [h2] at h
  have hf : ContDiff ℝ ⊤ f := by unfold f contact laplace; fun_prop
  obtain ⟨z,hz,hpos⟩ := positive_left_of_even_jet (hcp i) hf (k:=j)
    (fun r hr => hj i r (by omega)) h
  exact (hpos.not_ge (L.optimal z hz.1)).elim

/-- Every minimizing limit has an ordered partition with exact jets, and the
first potentially nonzero derivative at each center is strictly negative. -/
theorem minimalSpan_saturated_partition {m : ℕ} (hm : 0<m)
    (hn : {B | feasible m B}.Nonempty) :
    ∃ (L : ContactLimit m) (l : ℕ) (H : ContactPartition L.x l),
      (∀ i,0<L.p i) ∧ StrictMono L.a ∧
      (∀ i j, j<2*H.b i → iteratedDeriv j (contact L.p L.a L.C) (H.c i)=0) ∧
      ∀ i, iteratedDeriv (2*H.b i) (contact L.p L.a L.C) (H.c i)<0 := by
  obtain ⟨L,B,S,_,hp,ha,hx,hC⟩ := minimalSpan_contact_limit hm hn
  obtain ⟨hpos,hmono⟩ := contact_limit_no_site_loss hm S L hp ha hx hC
  obtain ⟨l,⟨H⟩⟩ := exists_contactPartition L.x
  have hjet (i : Fin l) (j : ℕ) (hj : j<2*H.b i) :=
    contact_limit_cluster S L hp ha hx hC (H.indices i) (H.indices_order i) (H.value i) hj
  exact ⟨L,l,H,hpos,hmono,hjet,H.exact_order hm L hpos hjet⟩

end ResetSpan
