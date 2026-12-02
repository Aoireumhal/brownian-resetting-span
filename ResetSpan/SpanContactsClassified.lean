import ResetSpan.SpanContactsClusterReduction
import ResetSpan.ContactPartition

/-! A minimal Brownian resetting span has at most two limiting contact centers. -/

noncomputable section
namespace ResetSpan

/-- Extract the exact contact partition of a minimizing limit, and exclude
three or more contact clusters by decreasing the span and splitting the
clusters into distinct genuine minimizing rates. -/
theorem minimalSpan_saturated_partition_at_most_two {m : ℕ} (hm : 0<m)
    (hn : {B | feasible m B}.Nonempty) :
    ∃ (L : ContactLimit m) (l : ℕ) (H : ContactPartition L.x l),
      l≤2 ∧ (∀ i,0<L.p i) ∧ StrictMono L.a ∧
      (∀ i j, j<2*H.b i → iteratedDeriv j (contact L.p L.a L.C) (H.c i)=0) ∧
      ∀ i, iteratedDeriv (2*H.b i) (contact L.p L.a L.C) (H.c i)<0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨L,l,H,hp,ha,hj,hT⟩ := minimalSpan_saturated_partition hm hn
  refine ⟨L,l,H,?_ ,hp,ha,hj,hT⟩
  by_contra! h
  have hA : (0:ℝ)<L.a 0 := zero_lt_one.trans_le (L.sites_Icc 0).1
  have hB : L.a (Fin.last m)/L.a 0 ≤ minimalSpan (m+1) := by
    have hP := zero_lt_one.trans_le (L.sites_Icc (Fin.last m)).1
    exact (div_le_self hP.le (L.sites_Icc 0).1).trans (L.sites_Icc (Fin.last m)).2
  obtain ⟨B, hlt, hf⟩ := Newton.smaller_feasible_of_three_clusters L.p L.a H.c H.b L.C
    hp ha hA H.order (H.center_pos L.contacts_pos) L.C_pos L.weights_sum H.b_pos H.sum_b (by omega)
    hj (fun i => (hT i).ne)
  have hbdd : BddBelow {B | feasible (m+1) B} := ⟨1,fun b hb => by
    obtain ⟨_,_,_,_,hab,_,_,_,_,_⟩ := hb
    exact (hab (0:Fin (m+1))).1.trans (hab 0).2⟩
  exact (csInf_le hbdd hf).not_gt (hlt.trans_le hB)

end ResetSpan
