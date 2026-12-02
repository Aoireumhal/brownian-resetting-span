import ResetSpan.AiryPhysicalLower

/-! Normalized limiting Brownian layouts and the location of their outer edge. -/

noncomputable section
open Filter Set
open scoped Topology
namespace ResetSpan

structure MinimizingContactLayout (m : ℕ) extends ContactLimit m where
  positive : 0<m
  d : ℕ
  q : ℝ
  degree_lower : m-1≤d
  degree_upper : d≤m
  positiveWeights : ∀ i,0<p i
  strictSites : StrictMono a
  q_pos : 0<q
  jets : ∀ j<2*d, iteratedDeriv j (contact p a C) q=0

namespace MinimizingContactLayout
variable {m : ℕ} (L : MinimizingContactLayout m)

def farthest : ℝ := L.a ⟨m-1,by have := L.positive; omega⟩
def location (i : Fin m) : ℝ := L.a i/L.farthest
theorem le_farthest (i : Fin m) : L.a i ≤ L.farthest :=
  L.sites_order (show i.val ≤ m-1 by have := i.isLt; omega)
theorem farthest_pos : 0<L.farthest := zero_lt_one.trans_le (L.sites_Icc _).1
theorem location_mem (i : Fin m) : L.location i ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (zero_le_one.trans (L.sites_Icc i).1) L.farthest_pos.le,
   (div_le_one L.farthest_pos).mpr (L.le_farthest i)⟩
def frequency : ℝ := contactFrequency (L.C*L.q^2)
theorem frequency_pos : 0<L.frequency := contactFrequency_pos (by positivity [L.C_pos,L.q_pos])

theorem actual_rayleigh : ContactRayleighBounds (L.C*L.q^2) L.q (L.q*L.farthest) L.d := by
  refine ⟨by positivity [L.C_pos,L.q_pos], L.q_pos,?_⟩
  intro P hP hdeg
  simpa only [mul_one] using contact_rayleigh_bounds L.p L.a L.positiveWeights L.strictSites.injective
    L.C_pos L.q_pos (by simpa using L.degree_upper) L.jets
    (fun i => (L.sites_Icc i).1) (fun i => L.le_farthest i) P hP hdeg

end MinimizingContactLayout

/-- Every componentwise limit of a fixed-size minimizing sequence has a contact
of the requisite order. This retains the actual limiting sites and probabilities. -/
theorem layout_of_minimizing_limit {m : ℕ} (hm : 2≤m) {B : ℕ → ℝ}
    (S : ∀ j, ContactLayout m (B j)) (L : ContactLimit m)
    (hp : ∀ i, Tendsto (fun j => (S j).p i) atTop (𝓝 (L.p i)))
    (ha : ∀ i, Tendsto (fun j => (S j).a i) atTop (𝓝 (L.a i)))
    (hx : ∀ i, Tendsto (fun j => (S j).x i) atTop (𝓝 (L.x i)))
    (hC : Tendsto (fun j => (S j).C) atTop (𝓝 L.C)) :
    ∃ D : MinimizingContactLayout m, D.toContactLimit=L := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have hm' : 0<m+1 := by omega
  obtain ⟨hp',ha'⟩ := contact_limit_no_site_loss hm' S L hp ha hx hC
  obtain ⟨l,⟨H⟩⟩ := exists_contactPartition L.x
  have hj (i : Fin l) (j : ℕ) (h : j<2*H.b i) :=
    contact_limit_cluster S L hp ha hx hC (H.indices i) (H.indices_order i) (H.value i) h
  have ht := H.exact_order hm' L hp' hj
  have hl : l≤2 := by
    by_contra! hl
    have hA := zero_lt_one.trans_le (L.sites_Icc 0).1
    have hB : L.a (Fin.last m)/L.a 0 ≤ minimalSpan (m+1) :=
      (div_le_self (zero_le_one.trans (L.sites_Icc _).1) (L.sites_Icc 0).1).trans (L.sites_Icc _).2
    obtain ⟨b,hb,hf⟩ := Newton.smaller_feasible_of_three_clusters L.p L.a H.c H.b L.C
      hp' ha' hA H.order (H.center_pos L.contacts_pos) L.C_pos L.weights_sum H.b_pos H.sum_b
      (by omega) hj (fun i => (ht i).ne)
    have hbd : BddBelow {b | feasible (m+1) b} := ⟨1,fun b hb => by
      obtain ⟨_,_,_,_,hab,_,_,_,_,_⟩ := hb
      exact (hab (0:Fin (m+1))).1.trans (hab 0).2⟩
    exact (csInf_le hbd hf).not_gt (hb.trans_le hB)
  have hpos : 0<l := by
    by_contra! h
    have he : l=0 := by omega
    subst l
    simpa using H.sum_b
  have hbig : ∃ i, m≤H.b i ∧ H.b i≤m+1 := by
    by_cases he : l=2
    · subst l
      have hs := Newton.minimal_two_cluster_slow_simple L H hp' ha' hj ht
      have hh := H.sum_b
      rw [Fin.sum_univ_two,hs] at hh
      exact ⟨1,by omega,by omega⟩
    · have he' : l=1 := by omega
      subst l
      have hh : H.b 0=m+1 := by simpa using H.sum_b
      exact ⟨0,by omega,by omega⟩
  obtain ⟨i,hi,hi'⟩ := hbig
  exact ⟨⟨L,hm',H.b i,H.c i,by omega,hi',hp',ha',H.center_pos L.contacts_pos i,hj i⟩,rfl⟩

theorem layout_degree_tendsto {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) : Tendsto (fun n => (L n).d) atTop atTop := by
  refine tendsto_atTop.mpr fun a => ?_
  filter_upwards [hN.eventually (eventually_ge_atTop (a+1))] with n hn
  have := (L n).degree_lower
  omega

theorem layout_degree_ratio {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) :
    Tendsto (fun n => ((L n).d:ℝ)/(N n:ℝ)) atTop (𝓝 1) := by
  have hc := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hN
  have h := tendsto_inv_atTop_zero.comp hc
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub h) tendsto_const_nhds
  · filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
    have hpos : (0:ℝ)<N n := by exact_mod_cast hn
    change 1 - (N n:ℝ)⁻¹ ≤ _
    rw [le_div_iff₀ hpos,sub_mul,one_mul,inv_mul_cancel₀ hpos.ne']
    have hle : (N n:ℝ) ≤ ((L n).d:ℝ)+1 := by exact_mod_cast (show N n ≤ (L n).d+1 by have := (L n).degree_lower; omega)
    linarith
  · exact Eventually.of_forall fun n => (div_le_one (by exact_mod_cast (L n).positive)).mpr (by exact_mod_cast (L n).degree_upper)

theorem layout_outer_edge {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) :
    Tendsto (fun n => (L n).q*(L n).farthest/(N n:ℝ)) atTop (𝓝 4) := by
  let j := HardEdge.firstBesselJ1Zero
  let a := j^2/4
  have hj : 0<j := HardEdge.firstBesselJ1Zero_isLeast.1.1
  have ha : 0<a := by dsimp [a]; positivity
  have hd := layout_degree_tendsto hN L
  have hrat := layout_degree_ratio hN L
  have hi : Tendsto (fun n => (N n:ℝ)/((L n).d:ℝ)) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using hrat.inv₀ (by norm_num)
  obtain ⟨K,hK,hB⟩ := eventual_contact_root_relative_bounds
  have hnu : ∀ᶠ n in atTop, ((L n).d:ℝ)*(L n).frequency ≤ 18/25 := by
    filter_upwards [hd.eventually uniform_physical_contact_frequency_slack,hd.eventually (eventually_gt_atTop 0)] with n h hv
    exact h _ _ _ (L n).actual_rayleigh (contact_mass_bound _ _ (L n).weights_nonneg (L n).weights_sum
      (L n).C_pos (L n).q_pos hv (L n).jets)
  have hKlim : Tendsto (fun n => K/((L n).d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hd)
  have hfl : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hplus := hfl.add hKlim
  have hminus := hfl.sub hKlim
  rw [add_zero] at hplus
  rw [sub_zero] at hminus
  have hupper := (((hplus.mul (HardEdge.tendsto_scaledLaguerreFirstZero.comp hd)).mul hi).mul
    (normalized_span_tendsto.comp hN))
  have hlower := (hminus.mul (HardEdge.tendsto_largestLaguerreZero_div.comp hd)).mul hrat
  have hzero : 1*(HardEdge.firstBesselJ1Zero^2/4)*1*(16/HardEdge.firstBesselJ1Zero^2)=4 := by
    have h := HardEdge.firstBesselJ1Zero_isLeast.1.1
    field_simp
    ring
  rw [hzero] at hupper
  norm_num at hlower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  all_goals
    filter_upwards [hd.eventually hB,hd.eventually HardEdge.eventually_smallestLaguerreZero_spec,
      hd.eventually (eventually_gt_atTop 0),hnu] with n hb hs hdpos hfreq
    let T := L n
    have hd' : 0<(T.d:ℝ) := by exact_mod_cast hdpos
    have hN' : 0<(N n:ℝ) := by exact_mod_cast T.positive
    have hB' := hb _ _ _ T.actual_rayleigh hfreq
  · have hp : 0<HardEdge.largestLaguerreZero T.d := by
      obtain ⟨k,he⟩ := Nat.exists_eq_succ_of_ne_zero hdpos.ne'
      change 0<HardEdge.largestLaguerreZero (L n).d
      rw [he]; exact (HardEdge.largestLaguerreZero_spec k).2.1
    have H := (hB' _ hp (HardEdge.largestLaguerreZero_isGreatest T.d hdpos).1).2
    change (1-K/T.d)*(HardEdge.largestLaguerreZero T.d/T.d)*(T.d/(N n:ℝ)) ≤ T.q*T.farthest/(N n:ℝ)
    convert div_le_div_of_nonneg_right H hN'.le using 1 <;> field_simp <;> dsimp [T] <;> ring
  · have H := (hB' _ hs.1.1 hs.1.2).1
    have hfar : T.farthest ≤ minimalSpan (N n) := (T.sites_Icc _).2
    have hcomp := (mul_le_mul_of_nonneg_left hfar T.q_pos.le).trans
      (mul_le_mul_of_nonneg_right H (T.farthest_pos.le.trans hfar))
    change T.q*T.farthest/(N n:ℝ) ≤ (1+K/T.d)*HardEdge.scaledLaguerreFirstZero T.d*
      ((N n:ℝ)/T.d)*(minimalSpan (N n)/(N n:ℝ)^2)
    convert div_le_div_of_nonneg_right hcomp hN'.le using 1 <;> unfold HardEdge.smallestLaguerreZero <;> field_simp <;> ring

end ResetSpan
