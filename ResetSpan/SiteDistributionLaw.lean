import ResetSpan.SiteDistribution
import ResetSpan.SiteDistributionMeasure
import ResetSpan.LaguerreBulkCDF
import ResetSpan.LaguerreBulkLebesgue

/-! The equal-site limit for actual Brownian minimizing layouts. -/

noncomputable section
open Filter Finset Set MeasureTheory
open scoped Topology Interval
namespace ResetSpan
open HardEdge

/-- The fraction of physical sites at or below every relative distance converges
to the corresponding threshold probability of the beta law. -/
theorem tendsto_physicalSiteCDF {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) (t : ℝ) :
    Tendsto (fun n => physicalSiteCDF (L n) t) atTop (𝓝 (laguerreBulkCDF t)) :=
  tendsto_physicalSiteCDF_of_reference hN L laguerreBulkRoots
    (fun d => (laguerreBulkRoots_spec d).2.2) continuous_laguerreBulkCDF
    (fun x => tendsto_laguerreBulkCDF x) t

/-- The actual unweighted probability law places mass 1/m at each normalized site. -/
def physicalEqualSiteLaw {m : ℕ} (L : MinimizingContactLayout m) : ProbabilityMeasure ℝ :=
  empiricalSites Finset.univ L.location (by simpa using L.positive)

private theorem physicalCDF_eq_Iic {m : ℕ} (L : MinimizingContactLayout m) (t : ℝ) :
    (physicalEqualSiteLaw L : Measure ℝ).real (Set.Iic t) = physicalSiteCDF L t := by
  classical
  unfold physicalEqualSiteLaw physicalSiteCDF
  rw [empiricalSites_measureReal_Iic, Finset.card_univ, Fintype.card_fin]
  apply congrArg (fun k : ℕ => (k:ℝ)/(m:ℝ))
  let f := fun i : Fin m => L.q*L.a i
  have hf : Function.Injective f := fun i j h => L.strictSites.injective (mul_left_cancel₀ L.q_pos.ne' h)
  have he : (Finset.univ.filter fun i => L.location i≤t).image f =
      (contactSites L).filter (fun x => x≤L.q*L.farthest*t) := by
    ext x
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,contactSites]
    constructor
    · rintro ⟨i,hi,rfl⟩
      refine ⟨⟨i,rfl⟩,?_⟩
      have h := (div_le_iff₀ L.farthest_pos).mp hi
      have h' := mul_le_mul_of_nonneg_left h L.q_pos.le
      simpa only [f,mul_assoc,mul_comm L.farthest t] using h'
    · rintro ⟨⟨i,rfl⟩,hi⟩
      refine ⟨i,(div_le_iff₀ L.farthest_pos).mpr ?_,rfl⟩
      apply (mul_le_mul_iff_right₀ L.q_pos).mp
      simpa only [f,mul_assoc,mul_comm L.farthest t] using hi
  rw [siteCount,← he,Finset.card_image_of_injective _ hf]

/-- Weak convergence of actual equal-site probabilities in the minimizing limit. -/
theorem tendsto_physicalEqualSiteLaw {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) :
    Tendsto (fun n => physicalEqualSiteLaw (L n)) atTop (𝓝 laguerreBulkLaw) := by
  apply probability_tendsto_of_measureReal_Iic
  intro t
  simpa only [physicalCDF_eq_Iic, laguerreBulkCDF, ProbabilityTheory.cdf_eq_real] using
    tendsto_physicalSiteCDF hN L t

/-- For every continuous test function, the uniform average over the actual
normalized sites converges to the beta law. -/
theorem tendsto_physicalEqualSite_average {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n => (∑ i, f ((L n).location i))/(N n:ℝ))
      atTop (𝓝 (laguerreBulkIntegral f)) := by
  let I := Set.Icc (0:ℝ) 1
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let fb := (BoundedContinuousFunction.mkOfCompact
      (⟨fun x : I => f x, hf.comp continuous_subtype_val⟩ : C(I,ℝ))).compContinuous
      (⟨Set.projIcc (0:ℝ) 1 zero_le_one, continuous_projIcc⟩ : C(ℝ,I))
  have htest (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : fb x = f x := by
    simp [fb,Set.projIcc_of_mem _ hx]
  have hh := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_physicalEqualSiteLaw hN L) fb
  have htarget : laguerreBulkIntegral fb = laguerreBulkIntegral f := by
    unfold laguerreBulkIntegral
    apply intervalIntegral.integral_congr
    intro t _
    change 2 / Real.pi * Real.cos t^2 * fb (Real.sin t^2) =
      2 / Real.pi * Real.cos t^2 * f (Real.sin t^2)
    rw [htest _ ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sin_le_one t)⟩]
  rw [laguerreBulkLaw_integral fb fb.continuous, htarget] at hh
  apply hh.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [physicalEqualSiteLaw,empiricalSites_integral,Finset.card_univ,Fintype.card_fin]
  congr 1
  exact sum_congr rfl fun i _ => htest _ ((L n).location_mem i)


/-- The actual normalized physical sites have limiting density
`(2/π) √((1-y)/y)` on the unit interval. -/
theorem tendsto_physicalEqualSite_density {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n => (∑ i, f ((L n).location i))/(N n:ℝ))
      atTop (𝓝 (∫ x in (0:ℝ)..1, (2 / Real.pi) * Real.sqrt ((1-x)/x) * f x)) := by
  rw [← laguerreBulkIntegral_density f hf]
  exact tendsto_physicalEqualSite_average hN L f hf

end ResetSpan
