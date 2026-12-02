import ResetSpan.PhysicalFrequencySlack
import ResetSpan.AiryContactBounds

/-! The spectral compression of the actual Brownian span is uniform to
relative order one over the number of reset sites. -/

noncomputable section
open Filter Set
open scoped Topology
namespace ResetSpan
open HardEdge

theorem minimalSpan_eventual_lower_laguerre_ratio :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ m : ℕ in atTop, ∃ d : ℕ, m-1≤d ∧ d≤m ∧
      ((1-K/(d:ℝ))*largestLaguerreZero d)/((1+K/(d:ℝ))*smallestLaguerreZero d)
        ≤ minimalSpan m := by
  obtain ⟨K,hK,hbounds⟩ := eventual_contact_root_relative_bounds
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hbounds.and eventually_smallestLaguerreZero_spec)
  have hj := firstBesselJ1Zero_isLeast.1.1
  have hpos := normalized_span_tendsto.eventually (Ioi_mem_nhds (show (0:ℝ)<16/firstBesselJ1Zero^2 by positivity))
  refine ⟨K,hK,?_⟩
  filter_upwards [minimalSpan_eventually_large_contact_with_frequency_slack,
    eventually_ge_atTop (N+2),hpos] with m hm hmN hmpos
  obtain ⟨L,d,l,hmd,hdm,hp,ha,hl,hjet,hphase⟩ := hm
  let u := L.C*l^2
  have hr : ContactRayleighBounds u l (l*minimalSpan m) d :=
    L.rayleigh_bounds_of_cluster hp ha.injective hl hdm hjet
  have hd : 0<d := by omega
  have hdp : 0<(d:ℝ) := by exact_mod_cast hd
  obtain ⟨hB,hsmall⟩ := hN d (by omega)
  have hsmallpos := hsmall.1.1
  have hlargepos : 0<largestLaguerreZero d := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    exact (largestLaguerreZero_spec k).2.1
  have hlo := (hB u l _ hr hphase _ hsmallpos hsmall.1.2).1
  have hhi := (hB u l _ hr hphase _ hlargepos (largestLaguerreZero_isGreatest d hd).1).2
  have hD : 0≤minimalSpan m := by
    change 0<minimalSpan m/(m:ℝ)^2 at hmpos
    rcases div_pos_iff.mp hmpos with h | h
    · exact h.1.le
    · exact ((sq_nonneg _).not_gt h.2).elim
  refine ⟨d,hmd,hdm,(div_le_iff₀ (mul_pos (by positivity) hsmallpos)).2 ?_⟩
  exact hhi.trans (by rw [mul_comm (minimalSpan m)]; exact mul_le_mul_of_nonneg_right hlo hD)

end ResetSpan
