import ResetSpan.SiteDistributionLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Closed cumulative distribution of the uniformly sampled physical sites. -/
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace ResetSpan.HardEdge

private theorem angular_threshold (y : ℝ) :
    laguerreBulkCDF y = ∫ t in (0:ℝ)..Real.pi,
      (if Real.sin t ^ 2≤y then (2/Real.pi)*Real.cos t^2 else 0) := by
  let w := fun t : ℝ => (2/Real.pi)*Real.cos t^2
  let s := fun t : ℝ => Real.sin t^2
  have ws : Continuous w := by dsimp [w];fun_prop
  have sm : Continuous s := by dsimp [s];fun_prop
  have nm (t : ℝ) : 0≤w t := by dsimp [w];positivity
  let f := (Iic y).indicator (fun _ : ℝ => (1:ℝ))
  have fm : Measurable f := measurable_const.indicator measurableSet_Iic
  rw [laguerreBulkCDF,ProbabilityTheory.cdf_eq_real,←integral_indicator_one measurableSet_Iic]
  change (∫ x, f x ∂(((volume.restrict (Ioc 0 Real.pi)).withDensity
      (fun x => ENNReal.ofReal (w x))).map s))=_
  have wd : Measurable (fun t => ENNReal.ofReal (w t)) := (ENNReal.continuous_ofReal.comp ws).measurable
  rw [integral_map sm.measurable.aemeasurable fm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      wd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le Real.pi_pos.le]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [ENNReal.toReal_ofReal (nm t)]
  by_cases h : s t≤y <;> simp [f,w,Set.indicator_apply,s,smul_eq_mul] at h ⊢

theorem laguerreBulkCDF_closed {y : ℝ} (hy : y∈Icc 0 1) :
    laguerreBulkCDF y=(2/Real.pi)*
      (Real.arcsin (Real.sqrt y)+Real.sqrt (1-y)*Real.sqrt y) := by
  let b := Real.arcsin (Real.sqrt y)
  let a := Real.pi/2
  let w (t : ℝ) := (2/Real.pi)*Real.cos t^2
  let f (t : ℝ) := if Real.sin t^2≤y then w t else 0
  have h₀ := Real.sqrt_nonneg y
  have h₁ : Real.sqrt y≤1 := (Real.sqrt_le_one).mpr hy.2
  have hb : b∈Icc 0 a := ⟨Real.arcsin_nonneg.mpr h₀,Real.arcsin_le_pi_div_two _⟩
  have ha : 0≤a := by dsimp [a];positivity
  have bs : Real.sin b=Real.sqrt y := Real.sin_arcsin (by linarith) h₁
  have order (t : ℝ) (ht : t∈Icc 0 a) : Real.sin t^2≤y ↔ t≤b := by
    have st := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by dsimp [a] at ht;linarith [ht.2,Real.pi_pos])
    have rad := Real.sq_sqrt hy.1
    have c := Real.strictMonoOn_sin.le_iff_le
      (show t∈Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by dsimp [a] at ht;linarith [ht.1,Real.pi_pos],ht.2⟩)
      (show b∈Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [hb.1,Real.pi_pos],hb.2⟩)
    rw [bs] at c
    exact (show Real.sin t^2≤y ↔ Real.sin t≤Real.sqrt y by simpa only [rad] using sq_le_sq₀ st h₀).trans c
  have wm : Continuous w := by dsimp [w];fun_prop
  have integrable (l r : ℝ) : IntervalIntegrable f volume l r := by
    rw [intervalIntegrable_iff]
    have he : f = {t : ℝ | Real.sin t^2≤y}.indicator w := by funext t;simp [f,Set.indicator_apply]
    rw [he]
    exact (intervalIntegrable_iff.mp (wm.intervalIntegrable l r)).indicator (by measurability)
  have symm (t : ℝ) : f (Real.pi-t)=f t := by simp [f,w,Real.sin_pi_sub,Real.cos_pi_sub]
  have second : (∫ t in a..Real.pi,f t)=∫ t in (0:ℝ)..a,f t := by
    have e := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=a) f Real.pi
    simp_rw [symm] at e
    simpa [a,show Real.pi-Real.pi/2=Real.pi/2 by ring] using e.symm
  have first : (∫ t in (0:ℝ)..a,f t)=∫ t in (0:ℝ)..b,w t := by
    rw [←intervalIntegral.integral_indicator hb]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ha] at ht
    simp [f,Set.indicator_apply,order t ht]
  rw [angular_threshold]
  change (∫ t in (0:ℝ)..Real.pi,f t)=_
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable 0 a) (integrable a Real.pi),
    second,first]
  simp only [w,intervalIntegral.integral_const_mul,integral_cos_sq,Real.cos_zero,Real.sin_zero,
    mul_zero,sub_zero,bs,b,Real.cos_arcsin,Real.sq_sqrt hy.1]
  ring
end ResetSpan.HardEdge
