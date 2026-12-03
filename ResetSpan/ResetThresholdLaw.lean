import ResetSpan.PhysicalResetDistribution
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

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

private theorem threshold_strictMono :
    StrictMonoOn (fun t : ℝ => 1-Real.cos ((Real.pi/2)*t)) (Icc 0 1) := by
  intro a ha b hb hab
  have hscale : 0<Real.pi/2 := by positivity
  have cosOrder := Real.strictAntiOn_cos
    (show (Real.pi/2)*a∈Icc 0 Real.pi from
      ⟨mul_nonneg hscale.le ha.1,by nlinarith only [mul_le_mul_of_nonneg_left ha.2 hscale.le,Real.pi_pos]⟩)
    (show (Real.pi/2)*b∈Icc 0 Real.pi from
      ⟨mul_nonneg hscale.le hb.1,by nlinarith only [mul_le_mul_of_nonneg_left hb.2 hscale.le,Real.pi_pos]⟩)
    (mul_lt_mul_of_pos_left hab hscale)
  exact sub_lt_sub_left cosOrder 1

private theorem threshold_median_value :
    1-Real.cos ((Real.pi/2)*(2/3))=1/2 := by
  rw [show (Real.pi/2)*(2/3)=Real.pi/3 by ring,Real.cos_pi_div_three]
  norm_num

private theorem threshold_compare {m : ℕ} (L : MinimizingContactLayout m)
    {s t : ℝ} (h : s≤t) :
    (∑ i ∈ Finset.univ.filter (fun i => L.location i≤s),L.p i)≤
      ∑ i ∈ Finset.univ.filter (fun i => L.location i≤t),L.p i :=
  Finset.sum_le_sum_of_subset_of_nonneg (by
    intro i hi
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using
      (Finset.mem_filter.mp hi).2.trans h) (fun i _ _ => L.weights_nonneg i)

private theorem threshold_compare_strict {m : ℕ} (L : MinimizingContactLayout m)
    {s t : ℝ} (h : s<t) :
    (∑ i ∈ Finset.univ.filter (fun i => L.location i≤s),L.p i)≤
      ∑ i ∈ Finset.univ.filter (fun i => L.location i<t),L.p i :=
  Finset.sum_le_sum_of_subset_of_nonneg (by
    intro i hi
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using
      (Finset.mem_filter.mp hi).2.trans_lt h) (fun i _ _ => L.weights_nonneg i)

/-- For an interior limiting threshold, every choice of finite quantile
at the corresponding probability level converges to that threshold.
Mass strictly before the chosen value is at most the level, and
mass through it is at least the level. -/
theorem physical_reset_quantiles_tendsto {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) {q : ℝ} (interior : q∈Ioo 0 1)
    (quantile : ℕ → ℝ)
    (strictMass : ∀ n, (∑ i ∈ Finset.univ.filter (fun i => (L n).location i<quantile n),
      (L n).p i)≤1-Real.cos ((Real.pi/2)*q))
    (closedMass : ∀ n, 1-Real.cos ((Real.pi/2)*q)≤
      ∑ i ∈ Finset.univ.filter (fun i => (L n).location i≤quantile n), (L n).p i) :
    Tendsto quantile atTop (𝓝 q) := by
  have center : q∈Icc 0 1 := ⟨interior.1.le,interior.2.le⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨t,ht,tc⟩ := exists_between (max_lt ha interior.1)
    have tmem : t∈Icc (0:ℝ) 1 :=
      ⟨(le_max_right a (0:ℝ)).trans ht.le,tc.le.trans center.2⟩
    have cap := threshold_strictMono tmem center tc
    have early := (physical_reset_threshold_law hN L tmem).eventually_lt_const cap
    filter_upwards [early] with n hn
    have hm : t<quantile n := by
      by_contra! contrary
      exact (not_lt_of_ge ((closedMass n).trans (threshold_compare (L n) contrary))) hn
    exact ((le_max_left a (0:ℝ)).trans_lt ht).trans hm
  · intro b hb
    obtain ⟨t,ct,ht⟩ := exists_between (lt_min hb interior.2)
    have tmem : t∈Icc (0:ℝ) 1 :=
      ⟨center.1.trans ct.le,ht.le.trans (min_le_right b (1:ℝ))⟩
    have cap := threshold_strictMono center tmem ct
    have late := (physical_reset_threshold_law hN L tmem).eventually_const_lt cap
    filter_upwards [late] with n hn
    have hm : quantile n≤t := by
      by_contra! contrary
      exact (not_lt_of_ge ((threshold_compare_strict (L n) contrary).trans (strictMass n))) hn
    exact hm.trans_lt (ht.trans_le (min_le_left b (1:ℝ)))

/-- Every choice of median converges to two thirds of the outermost reset location. -/
theorem physical_reset_medians_tendsto {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) (median : ℕ → ℝ)
    (strictMass : ∀ n, (∑ i ∈ Finset.univ.filter (fun i => (L n).location i<median n), (L n).p i)≤1/2)
    (closedMass : ∀ n, 1/2≤∑ i ∈ Finset.univ.filter (fun i => (L n).location i≤median n), (L n).p i) :
    Tendsto median atTop (𝓝 (2/3:ℝ)) :=
  physical_reset_quantiles_tendsto hN L (by constructor <;> norm_num) median
    (by simpa only [threshold_median_value] using strictMass)
    (by simpa only [threshold_median_value] using closedMass)

/-- At any fixed probability level in `(0,1)`, all choices of finite
quantiles converge to the inverse of the limiting cumulative law. -/
theorem physical_reset_quantile_level_tendsto {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) {p : ℝ} (level : p∈Ioo 0 1)
    (quantile : ℕ → ℝ)
    (strictMass : ∀ n, (∑ i ∈ Finset.univ.filter (fun i => (L n).location i<quantile n),
      (L n).p i)≤p)
    (closedMass : ∀ n, p≤∑ i ∈ Finset.univ.filter (fun i => (L n).location i≤quantile n),
      (L n).p i) :
    Tendsto quantile atTop (𝓝 ((2/Real.pi)*Real.arccos (1-p))) := by
  let q := (2/Real.pi)*Real.arccos (1-p)
  have hpi : 0<Real.pi := Real.pi_pos
  have hpos : 0<Real.arccos (1-p) := Real.arccos_pos.mpr (by linarith [level.1])
  have hupper : Real.arccos (1-p)<Real.pi/2 :=
    Real.arccos_lt_pi_div_two.mpr (by linarith [level.2])
  have mem : q∈Ioo 0 1 := by
    refine ⟨mul_pos (by positivity) hpos,?_⟩
    have h := mul_lt_mul_of_pos_left hupper (div_pos (by norm_num : (0:ℝ)<2) hpi)
    have prod : (2/Real.pi)*(Real.pi/2)=1 := by field_simp
    rw [prod] at h
    exact h
  have angle : (Real.pi/2)*q=Real.arccos (1-p) := by
    dsimp [q]
    field_simp
  have cdf : 1-Real.cos ((Real.pi/2)*q)=p := by
    rw [angle,Real.cos_arccos (by linarith [level.2]) (by linarith [level.1])]
    ring
  exact physical_reset_quantiles_tendsto hN L mem quantile
    (by simpa only [cdf] using strictMass)
    (by simpa only [cdf] using closedMass)

end ResetSpan
