import ResetSpan.ResetThresholdLaw
import ResetSpan.SiteClosedCDF
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Uniform convergence of both physical cumulative laws, using monotonicity in
the threshold and uniform continuity of the limiting laws. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology BigOperators
namespace ResetSpan

/-- Monotonicity in the space variable promotes pointwise convergence to
uniform convergence on a closed unit interval when the limit is continuous. -/
theorem uniformOn_unit_of_monotone {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ}
    {f : ℝ → ℝ} (monotone : ∀ n, MonotoneOn (F n) (Icc 0 1))
    (continuous : ContinuousOn f (Icc 0 1))
    (converges : ∀ t∈Icc (0:ℝ) 1, Tendsto (fun n => F n t) l (𝓝 (f t))) :
    TendstoUniformlyOn F f l (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε εpos
  obtain ⟨δ,δpos,variation⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous continuous) (ε/2) (half_pos εpos)
  obtain ⟨m,hm⟩ := exists_nat_gt (1/δ)
  have mr : 0<(m:ℝ) := (one_div_pos.mpr δpos).trans hm
  have mesh : 1/(m:ℝ)<δ := by
    apply (div_lt_iff₀ mr).2
    simpa only [mul_comm] using (div_lt_iff₀ δpos).1 hm
  let grid (k : Fin (m+1)) : ℝ := (k.val:ℝ)/m
  have grid_mem (k : Fin (m+1)) : grid k ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) mr.le,(div_le_iff₀ mr).2 ?_⟩
    simpa using (show (k.val:ℝ)≤m by exact_mod_cast (Nat.le_of_lt_succ k.isLt))
  have each (k : Fin (m+1)) : ∀ᶠ n in l, dist (F n (grid k)) (f (grid k))<ε/2 :=
    (Metric.tendsto_nhds.mp (converges (grid k) (grid_mem k))) _ (half_pos εpos)
  have all : ∀ᶠ n in l, ∀ k∈(Set.univ : Set (Fin (m+1))),
      dist (F n (grid k)) (f (grid k))<ε/2 :=
    (eventually_all_finite Set.finite_univ).2 fun k _ => each k
  filter_upwards [all] with n hn
  intro x hx
  let k := ⌊(m:ℝ)*x⌋₊
  have km : k≤m := Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_left hx.2 mr.le)
  let lo : Fin (m+1) := ⟨k,Nat.lt_succ_of_le km⟩
  let hi : Fin (m+1) := ⟨min m (k+1),Nat.lt_succ_of_le (min_le_left ..)⟩
  have flo : (k:ℝ)≤(m:ℝ)*x := Nat.floor_le (mul_nonneg mr.le hx.1)
  have fhi : (m:ℝ)*x<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have xlo : grid lo≤x := (div_le_iff₀ mr).2 (by simpa [mul_comm] using flo)
  have hicar : ((hi.val:ℕ):ℝ)=min (m:ℝ) ((k:ℝ)+1) := by simp [hi]
  have xhi : x≤grid hi := by
    apply (le_div_iff₀ mr).2
    rw [hicar,le_min_iff]
    exact ⟨by simpa [mul_comm] using mul_le_mul_of_nonneg_left hx.2 mr.le,
      by simpa [mul_comm] using fhi.le⟩
  have span : grid hi-grid lo≤1/(m:ℝ) := by
    dsimp [grid]
    rw [←sub_div]
    have top : (hi.val:ℝ)≤(lo.val:ℝ)+1 := by
      have h : hi.val≤lo.val+1 := min_le_right ..
      exact_mod_cast h
    exact div_le_div_of_nonneg_right (by linarith) mr.le
  have dlo : dist (grid lo) x<δ := by
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr xlo)]
    linarith
  have dhi : dist (grid hi) x<δ := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr xhi)]
    linarith
  have vl := variation (grid lo) (grid_mem lo) x hx dlo
  have vh := variation (grid hi) (grid_mem hi) x hx dhi
  have el := hn lo (mem_univ _)
  have eh := hn hi (mem_univ _)
  rw [Real.dist_eq,abs_lt] at vl vh el eh ⊢
  exact ⟨by linarith only [vh.2,eh.2,monotone n hx (grid_mem hi) xhi],
    by linarith only [vl.1,el.1,monotone n (grid_mem lo) hx xlo]⟩

/-- Actual reset-probability cumulative distributions converge uniformly on
the normalized interval to the sine-law cumulative distribution. -/
theorem physical_reset_CDF_uniform {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) :
    TendstoUniformlyOn
      (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (L n).location i≤t), (L n).p i)
      (fun t => 1-Real.cos ((Real.pi/2)*t)) atTop (Icc (0:ℝ) 1) := by
  apply uniformOn_unit_of_monotone
  · intro n x _ y _ xy
    exact Finset.sum_le_sum_of_subset_of_nonneg (by
      intro i hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
        (Finset.mem_filter.mp hi).2.trans xy⟩) (fun i _ _ => (L n).weights_nonneg i)
  · exact (by fun_prop : Continuous (fun t : ℝ => 1-Real.cos ((Real.pi/2)*t))).continuousOn
  · exact fun _ ht => physical_reset_threshold_law hN L ht

/-- Equal-site cumulative distributions converge uniformly on the same
physical interval to the Laguerre bulk limit. -/
theorem physical_equal_site_CDF_uniform {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) :
    TendstoUniformlyOn (fun n t => physicalSiteCDF (L n) t) HardEdge.laguerreBulkCDF
      atTop (Icc (0:ℝ) 1) := by
  apply uniformOn_unit_of_monotone
  · intro n x _ y _ xy
    unfold physicalSiteCDF
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast siteCount_mono (contactSites (L n))
      (mul_le_mul_of_nonneg_left xy (mul_nonneg (L n).q_pos.le (L n).farthest_pos.le))
  · exact HardEdge.continuous_laguerreBulkCDF.continuousOn
  · exact fun t _ => tendsto_physicalSiteCDF hN L t

/-- Both cumulative distribution functions converge over the entire range of
relative distances, with their limit functions in elementary closed form. -/
theorem minimizing_layout_CDFs_uniform {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) :
    TendstoUniformlyOn (fun n t => physicalSiteCDF (L n) t)
      (fun t => (2/Real.pi)*(Real.arcsin (Real.sqrt t)+Real.sqrt (1-t)*Real.sqrt t))
      atTop (Icc (0:ℝ) 1) ∧
    TendstoUniformlyOn
      (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (L n).location i≤t), (L n).p i)
      (fun t => 1-Real.cos ((Real.pi/2)*t)) atTop (Icc (0:ℝ) 1) :=
  ⟨(physical_equal_site_CDF_uniform hN L).congr_right
      (fun _ ht => HardEdge.laguerreBulkCDF_closed ht),physical_reset_CDF_uniform hN L⟩

end ResetSpan
