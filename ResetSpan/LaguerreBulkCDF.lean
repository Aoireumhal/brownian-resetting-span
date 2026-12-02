import ResetSpan.LaguerreBulkWeak
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CDF

/-! The continuous distribution function of the normalized Laguerre zero law. -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology ENNReal BoundedContinuousFunction
namespace ResetSpan.HardEdge

private def bulkAngle (t : ℝ) : ℝ := Real.sin t ^ 2
private def bulkWeight (t : ℝ) : ℝ := 2 / Real.pi * Real.cos t ^ 2
private def bulkBase : Measure ℝ := volume.restrict (Ioc 0 Real.pi)
private def bulkAngles : Measure ℝ := bulkBase.withDensity (fun t => ENNReal.ofReal (bulkWeight t))

private theorem bulkAngle_continuous : Continuous bulkAngle := by unfold bulkAngle; fun_prop
private theorem bulkWeight_continuous : Continuous bulkWeight := by unfold bulkWeight; fun_prop
private theorem bulkWeight_nonneg (t : ℝ) : 0 ≤ bulkWeight t := by unfold bulkWeight; positivity

private theorem bulkAngles_univ : bulkAngles univ = 1 := by
  have hmass : (∫ t in 0..Real.pi, bulkWeight t) = 1 := by
    simp [bulkWeight]
  rw [intervalIntegral.integral_of_le Real.pi_pos.le] at hmass
  have hi : Integrable bulkWeight bulkBase :=
    (bulkWeight_continuous.intervalIntegrable 0 Real.pi).1
  simp only [bulkAngles, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall bulkWeight_nonneg)]
  exact congrArg ENNReal.ofReal hmass |>.trans ENNReal.ofReal_one

/-- The limiting beta law, as the pushforward of its nonsingular angular representation. -/
def laguerreBulkLaw : ProbabilityMeasure ℝ :=
  ⟨bulkAngles.map bulkAngle, ⟨by
    rw [Measure.map_apply bulkAngle_continuous.measurable MeasurableSet.univ, preimage_univ,
      bulkAngles_univ]⟩⟩

theorem laguerreBulkLaw_integral (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂(laguerreBulkLaw : Measure ℝ)) = laguerreBulkIntegral f := by
  change (∫ x, f x ∂bulkAngles.map bulkAngle) = _
  rw [integral_map bulkAngle_continuous.measurable.aemeasurable hf.aestronglyMeasurable]
  unfold bulkAngles
  have hw : Measurable (fun t => ENNReal.ofReal (bulkWeight t)) :=
    (ENNReal.continuous_ofReal.comp bulkWeight_continuous).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hw
    (Eventually.of_forall (fun t => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (bulkWeight_nonneg _), smul_eq_mul]
  exact (intervalIntegral.integral_of_le Real.pi_pos.le).symm

private theorem bulkAngle_inj_half : InjOn bulkAngle (Icc 0 (Real.pi/2)) := by
  intro x hx y hy he
  have hxsin := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans (by linarith [Real.pi_pos]))
  have hysin := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 (hy.2.trans (by linarith [Real.pi_pos]))
  change Real.sin x ^ 2 = Real.sin y ^ 2 at he
  have hsin : Real.sin x = Real.sin y := (sq_eq_sq_iff_eq_or_eq_neg.mp he).elim id
    (fun hn => by linarith)
  exact Real.strictMonoOn_sin.injOn
    ⟨(show -(Real.pi / 2) ≤ 0 by linarith [Real.pi_pos]).trans hx.1, hx.2⟩
    ⟨(show -(Real.pi / 2) ≤ 0 by linarith [Real.pi_pos]).trans hy.1, hy.2⟩ hsin

private theorem bulkAngle_inj_other_half : InjOn bulkAngle (Icc (Real.pi/2) Real.pi) := by
  intro x hx y hy he
  have hm (t : ℝ) (ht : t ∈ Icc (Real.pi/2) Real.pi) :
      Real.pi - t ∈ Icc 0 (Real.pi/2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h := bulkAngle_inj_half (hm x hx) (hm y hy)
    (by simpa [bulkAngle, Real.sin_pi_sub] using he)
  linarith

theorem laguerreBulkLaw_singleton (x : ℝ) : (laguerreBulkLaw : Measure ℝ) {x} = 0 := by
  let s := bulkAngle ⁻¹' ({x} : Set ℝ)
  have hm : MeasurableSet s := bulkAngle_continuous.measurable (measurableSet_singleton _)
  have hf : (s ∩ Ioc 0 Real.pi).Finite := by
    apply Set.Finite.subset
      ((Set.Subsingleton.finite (s := s ∩ Icc 0 (Real.pi/2)) (by
        intro a ha b hb
        exact bulkAngle_inj_half ha.2 hb.2 ((mem_singleton_iff.mp ha.1).trans
          (mem_singleton_iff.mp hb.1).symm))).union
      (Set.Subsingleton.finite (s := s ∩ Icc (Real.pi/2) Real.pi) (by
        intro a ha b hb
        exact bulkAngle_inj_other_half ha.2 hb.2 ((mem_singleton_iff.mp ha.1).trans
          (mem_singleton_iff.mp hb.1).symm))))
    intro a ha
    by_cases hb : a ≤ Real.pi/2
    · exact Or.inl ⟨ha.1, ha.2.1.le, hb⟩
    · exact Or.inr ⟨ha.1, le_of_not_ge hb, ha.2.2⟩
  change (bulkAngles.map bulkAngle) {x} = 0
  rw [Measure.map_apply bulkAngle_continuous.measurable (measurableSet_singleton _)]
  change bulkAngles s = 0
  apply (withDensity_absolutelyContinuous _ _)
  rw [bulkBase, Measure.restrict_apply hm]
  exact hf.measure_zero volume

def laguerreBulkCDF (t : ℝ) : ℝ := ProbabilityTheory.cdf (laguerreBulkLaw : Measure ℝ) t

theorem continuous_laguerreBulkCDF : Continuous laguerreBulkCDF := by
  let c := ProbabilityTheory.cdf (laguerreBulkLaw : Measure ℝ)
  apply continuous_iff_continuousAt.mpr
  intro x
  change ContinuousAt c x
  apply (c.mono.continuousAt_iff_leftLim_eq_rightLim).mpr
  rw [c.rightLim_eq]
  have h := laguerreBulkLaw_singleton x
  rw [← ProbabilityTheory.measure_cdf (laguerreBulkLaw : Measure ℝ), StieltjesFunction.measure_singleton] at h
  have hh := ENNReal.ofReal_eq_zero.mp h
  have hb := c.mono.leftLim_le (x := x) (y := x) le_rfl
  exact le_antisymm hb (sub_nonpos.mp hh)

private def laguerreEmpiricalMeasure (n : ℕ) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • ∑ x ∈ laguerreBulkRoots n, Measure.dirac (x / (4 * (n : ℝ)))

private theorem laguerreEmpiricalMeasure_univ {n : ℕ} (hn : n ≠ 0) :
    laguerreEmpiricalMeasure n univ = 1 := by
  have hnn : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  simp [laguerreEmpiricalMeasure, (laguerreBulkRoots_spec n).1,
    ENNReal.inv_mul_cancel hnn (ENNReal.natCast_ne_top n)]

private def laguerreEmpirical : ℕ → ProbabilityMeasure ℝ
  | 0 => ⟨Measure.dirac 0, by infer_instance⟩
  | n+1 => ⟨laguerreEmpiricalMeasure (n+1), ⟨laguerreEmpiricalMeasure_univ (Nat.succ_ne_zero _)⟩⟩

private theorem laguerreEmpirical_coe {n : ℕ} (hn : n ≠ 0) :
    (laguerreEmpirical n : Measure ℝ) = laguerreEmpiricalMeasure n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rfl

private theorem laguerreEmpirical_integral {n : ℕ} (hn : n ≠ 0) (f : ℝ →ᵇ ℝ) :
    (∫ x, f x ∂(laguerreEmpirical n : Measure ℝ)) = laguerreBulkAverage n f := by
  rw [laguerreEmpirical_coe hn, laguerreEmpiricalMeasure]
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp [laguerreBulkAverage, ENNReal.toReal_inv, smul_eq_mul, div_eq_mul_inv, mul_comm]
  · intro x hx
    exact f.integrable _

private theorem tendsto_laguerreEmpirical :
    Tendsto laguerreEmpirical atTop (𝓝 laguerreBulkLaw) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  rw [laguerreBulkLaw_integral f f.continuous]
  exact (tendsto_laguerreBulk_average f f.continuous).congr'
    (by filter_upwards [eventually_ne_atTop 0] with n hn
        using (laguerreEmpirical_integral hn f).symm)

theorem tendsto_laguerreBulkCDF (t : ℝ) :
    Tendsto (fun n => (((laguerreBulkRoots n).filter (fun x => x ≤ 4 * (n : ℝ) * t)).card : ℝ) /
      (n : ℝ)) atTop (𝓝 (laguerreBulkCDF t)) := by
  classical
  have hb : ((laguerreBulkLaw : Measure ℝ) (frontier (Iic t))) = 0 := by
    rw [frontier_Iic]
    exact laguerreBulkLaw_singleton t
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' tendsto_laguerreEmpirical hb
  have h' := (ENNReal.continuousAt_toReal (measure_ne_top (laguerreBulkLaw : Measure ℝ) (Iic t))).tendsto.comp h
  rw [laguerreBulkCDF, ProbabilityTheory.cdf_eq_real]
  apply h'.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hscale (x : ℝ) : x / (4*(n:ℝ)) ∈ Iic t ↔ x ≤ 4*(n:ℝ)*t := by
    rw [Set.mem_Iic, div_le_iff₀ (by positivity), mul_comm t]
  simp only [Function.comp_apply, laguerreEmpirical_coe hn, laguerreEmpiricalMeasure,
    smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply, Measure.dirac_apply',
    measurableSet_Iic, Set.indicator_apply, Pi.one_apply, hscale]
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [div_eq_mul_inv, mul_comm]


theorem laguerreBulkCDF_zero : laguerreBulkCDF 0 = 0 := by
  have h := tendsto_laguerreBulkCDF 0
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr
  intro n
  classical
  have hfilter : (laguerreBulkRoots n).filter (fun x => x ≤ 4*(n:ℝ)*0) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro x hx
    simpa using ((laguerreBulkRoots_spec n).2.1 x hx).not_ge
  rw [hfilter]
  simp

theorem laguerreBulkCDF_one : laguerreBulkCDF 1 = 1 := by
  have h := tendsto_laguerreBulkCDF 1
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hfilter : (laguerreBulkRoots n).filter (fun x => x ≤ 4*(n:ℝ)*1) = laguerreBulkRoots n := by
    apply Finset.filter_eq_self.mpr
    intro x hx
    have hu := (laguerreBulkRoots_normalized_mem n hx).2
    rw [div_le_iff₀ (by positivity), mul_comm 1] at hu
    exact hu
  rw [hfilter, (laguerreBulkRoots_spec n).1, div_self hn'.ne']

theorem strictMonoOn_laguerreBulkCDF : StrictMonoOn laguerreBulkCDF (Icc 0 1) := by
  intro x hx y hy hxy
  let w (t : ℝ) := ENNReal.ofReal (bulkWeight t)
  have hw : Measurable w :=
    (ENNReal.continuous_ofReal.comp bulkWeight_continuous).measurable
  let U := bulkAngle ⁻¹' Ioo x y ∩ Ioo 0 (Real.pi/2)
  have hU : IsOpen U := (isOpen_Ioo.preimage bulkAngle_continuous).inter isOpen_Ioo
  have hNonempty : U.Nonempty := by
    let m := (x+y)/2
    have hm0 : 0 < m := by dsimp [m]; linarith [hx.1]
    have hm1 : m < 1 := by dsimp [m]; linarith [hy.2]
    let a := Real.arcsin (Real.sqrt m)
    have hs0 := Real.sqrt_pos.2 hm0
    have hs1 : Real.sqrt m < 1 := by nlinarith [Real.sq_sqrt hm0.le]
    have ha1 : 0 < a := Real.arcsin_pos.2 hs0
    have ha2 : a < Real.pi/2 := Real.arcsin_lt_pi_div_two.2 hs1
    have hm : bulkAngle a = m := by
      unfold bulkAngle a
      rw [Real.sin_arcsin (by linarith) hs1.le, Real.sq_sqrt hm0.le]
    exact ⟨a, ⟨by change bulkAngle a ∈ Ioo x y; rw [hm]; exact ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩,
      ha1, ha2⟩⟩
  have hvolume : 0 < (volume : Measure ℝ) U := hU.measure_pos volume hNonempty
  have hLaw : 0 < (laguerreBulkLaw : Measure ℝ) (Ioc x y) := by
    change 0 < (bulkAngles.map bulkAngle) (Ioc x y)
    rw [Measure.map_apply bulkAngle_continuous.measurable measurableSet_Ioc]
    let s := bulkAngle ⁻¹' Ioc x y
    have hs : MeasurableSet s := bulkAngle_continuous.measurable measurableSet_Ioc
    change 0 < bulkBase.withDensity w s
    rw [withDensity_apply w hs, setLIntegral_pos_iff hw, bulkBase,
      Measure.restrict_apply ((measurableSet_support hw).inter hs)]
    apply hvolume.trans_le (measure_mono ?_)
    intro t ht
    have ht₀ := ht.2.1
    have htπ : t < Real.pi := by linarith [ht.2.2, Real.pi_pos]
    have hct : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht.2.2⟩
    have hwt : 0 < w t := by
      dsimp [w, bulkWeight]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    exact ⟨⟨hwt.ne', ⟨ht.1.1, ht.1.2.le⟩⟩, ⟨ht₀, htπ.le⟩⟩
  rw [← ProbabilityTheory.measure_cdf (laguerreBulkLaw : Measure ℝ),
    StieltjesFunction.measure_Ioc, ENNReal.ofReal_pos] at hLaw
  exact sub_pos.mp hLaw

end ResetSpan.HardEdge
