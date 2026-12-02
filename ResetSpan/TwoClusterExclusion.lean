import ResetSpan.TwoClusterPath
import ResetSpan.TwoClusterVariation
import ResetSpan.SlowSplitPhysical
import ResetSpan.SpanContactsStationarity
import ResetSpan.SpanContactsClusterReduction
import ResetSpan.ContactPartition

/-! The slower center of every minimizing two-cluster layout has multiplicity two. -/

noncomputable section
namespace ResetSpan.Newton

theorem minimal_two_cluster_slow_simple {m : ℕ} (L : ContactLimit (m+1))
    (H : ContactPartition L.x 2) (hp : ∀ i,0<L.p i) (ha : StrictMono L.a)
    (hj : ∀ i j,j<2*H.b i → iteratedDeriv j (contact L.p L.a L.C) (H.c i)=0)
    (hT : ∀ i,iteratedDeriv (2*H.b i) (contact L.p L.a L.C) (H.c i)<0) :
    H.b 0=1 := by
  by_contra! h
  have hs : 2≤H.b 0 := by have := H.b_pos 0; omega
  have hcp := H.center_pos L.contacts_pos
  have ha0 := (L.sites_Icc 0).1
  have hapos (j : Fin (m+1)) : 0<L.a j := zero_lt_one.trans_le (L.sites_Icc j).1
  have hbase := clusterReductionResidual_base L.p L.a H.c Fin.succ H.b L.C L.weights_sum hj
  have hinv := physical_state_invertible L.p L.a H.c Fin.succ H.b L.C L.C_pos hp ha.injective
    (Fin.succ_injective m) H.order hcp H.b_pos H.sum_b (by omega) hj (fun i => (hT i).ne)
  obtain ⟨W⟩ := twoClusterPath_of_invertible L.p L.a H.b H.c hcp hapos L.C hbase hinv
  obtain ⟨hlo,htop,hfast⟩ := W.contact_second_rows hapos hs (H.b_pos 1) (hT 0)
  have hneg := W.outer_accel_negative hp ha (hapos 0) (hcp 0) (H.order (by decide : (0:Fin 2)<1)) L.C_pos
    hs (H.b_pos 1) (by simpa only [Fin.sum_univ_two] using H.sum_b) hj hlo htop hfast
  exact hneg.not_ge (W.last_second_nonneg hp ha ha0 (L.sites_Icc (Fin.last m)).2
    H.order hcp H.sum_b)

end ResetSpan.Newton
