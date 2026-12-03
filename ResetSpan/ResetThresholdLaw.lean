import ResetSpan.PhysicalResetDistribution
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Threshold probabilities for the physical reset locations of minimizing layouts. -/
noncomputable section
open Filter Set MeasureTheory
open scoped unitInterval Topology ENNReal
namespace ResetSpan

private theorem layoutLaw_initial_mass {m : ℕ} (L : MinimizingContactLayout m) (t : I) :
    (layoutLaw L : Measure I).real (Iic t) =
      ∑ i ∈ Finset.univ.filter (fun i => L.location i≤(t:ℝ)), L.p i := by
  rw [←integral_indicator_one measurableSet_Iic,layoutLaw_integral,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  change L.p i * (Iic t).indicator (fun _ => (1:ℝ)) ⟨L.location i,L.location_mem i⟩ =
    (if L.location i≤(t:ℝ) then L.p i else 0)
  by_cases hi : L.location i≤(t:ℝ)
  · have : (⟨L.location i,L.location_mem i⟩:I)∈Iic t := hi
    simp [indicator_of_mem this,hi]
  · have : (⟨L.location i,L.location_mem i⟩:I)∉Iic t := hi
    simp [indicator_of_notMem this,hi]

private theorem sine_initial_integral (t : ℝ) :
    (∫ x in (0:ℝ)..t, resetSineDensity x)=1-Real.cos ((Real.pi/2)*t) := by
  let primitive (x : ℝ) := -Real.cos ((Real.pi/2)*x)
  have derivative (x : ℝ) : HasDerivAt primitive (resetSineDensity x) x := by
    have h := (((hasDerivAt_id x).const_mul (Real.pi/2)).cos).neg
    convert h using 1
    · rfl
    · unfold resetSineDensity
      simp only [id_eq]
      ring
  have continuousDensity : Continuous resetSineDensity := by unfold resetSineDensity; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=t)
    (fun x _ => derivative x) (continuousDensity.intervalIntegrable ..)
  simpa [primitive,sub_eq_add_neg,add_comm] using h

/-- The limiting mass at or below a threshold in the normalized physical interval. -/
theorem resetSineMeasure_initial_mass (t : I) :
    resetSineMeasure.real (Iic t)=1-Real.cos ((Real.pi/2)*(t:ℝ)) := by
  let f : ℝ → ℝ := (Iic (t:ℝ)).indicator (fun _ => 1)
  rw [←integral_indicator_one measurableSet_Iic]
  change (∫ x : I, f x ∂resetSineMeasure)=_
  rw [integral_resetSineMeasure]
  have pointwise : (fun x => resetSineDensity x*f x)=(Iic (t:ℝ)).indicator resetSineDensity := by
    funext x
    by_cases hx : x∈Iic (t:ℝ)
    · simp [f,indicator_of_mem hx]
    · simp [f,indicator_of_notMem hx]
  simp only [pointwise]
  calc
    intervalIntegral ((Iic (t:ℝ)).indicator resetSineDensity) 0 1 volume =
        ∫ x in (0:ℝ)..(t:ℝ), resetSineDensity x :=
      intervalIntegral.integral_indicator (μ:=volume) (f:=resetSineDensity) t.property
    _ = _ := sine_initial_integral t

/-- Every minimizing sequence of layouts has the same limiting cumulative
physical reset probability at every threshold in the normalized interval. -/
theorem physical_reset_threshold_law {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    Tendsto (fun n => ∑ i ∈ Finset.univ.filter (fun i => (L n).location i≤t), (L n).p i)
      atTop (𝓝 (1-Real.cos ((Real.pi/2)*t))) := by
  let threshold : I := ⟨t,ht⟩
  have noMass : resetSineMeasure (frontier (Iic threshold))=0 := by
    apply withDensity_absolutelyContinuous (μ:=volume)
      (f:=fun x : I => ENNReal.ofReal (resetSineDensity x))
    exact measure_mono_null (frontier_Iic_subset threshold) (measure_singleton threshold)
  have weak := (physical_reset_distribution hN L).snd_nhds
  have masses := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak
    (show (resetSineLaw:Measure I) (frontier (Iic threshold))=0 from noMass)
  have realMasses := (ENNReal.tendsto_toReal (measure_ne_top (resetSineLaw:Measure I)
    (Iic threshold))).comp masses
  change Tendsto (fun n => (layoutLaw (L n):Measure I).real (Iic threshold)) atTop
    (𝓝 (resetSineMeasure.real (Iic threshold))) at realMasses
  simpa only [layoutLaw_initial_mass,resetSineMeasure_initial_mass,threshold] using realMasses

/-- One half of the limiting reset probability lies at or below two thirds
of the outermost reset location. -/
theorem physical_reset_two_thirds {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) :
    Tendsto (fun n => ∑ i ∈ Finset.univ.filter (fun i => (L n).location i≤(2/3:ℝ)), (L n).p i)
      atTop (𝓝 (1/2:ℝ)) := by
  have limit := physical_reset_threshold_law hN L
    (t:=2/3) (by constructor <;> norm_num)
  rw [show (Real.pi/2)*(2/3:ℝ)=Real.pi/3 by ring,Real.cos_pi_div_three] at limit
  convert limit using 2
  norm_num

end ResetSpan
