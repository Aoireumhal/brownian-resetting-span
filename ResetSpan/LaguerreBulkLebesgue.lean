import ResetSpan.LaguerreBulkWeak

/-! The beta integral in the ordinary coordinate on the unit interval. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Interval Topology
namespace ResetSpan.HardEdge

theorem laguerreBulkIntegral_density (f : ℝ → ℝ) (hf : Continuous f) :
    laguerreBulkIntegral f =
      ∫ x in (0:ℝ)..1, (2 / Real.pi) * Real.sqrt ((1-x)/x) * f x := by
  let g (t : ℝ) := (2/Real.pi) * Real.cos t^2 * f (Real.sin t^2)
  let d (x : ℝ) := (2/Real.pi) * Real.sqrt ((1-x)/x) * f x
  let a := Real.pi/2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hap : a ≤ Real.pi := by dsimp [a]; linarith [Real.pi_pos]
  have hgc : Continuous g := by dsimp [g]; fun_prop
  have hsymm (t : ℝ) : g (Real.pi-t) = g t := by
    simp [g, Real.sin_pi_sub, Real.cos_pi_sub]
  have hr : (∫ t in a..Real.pi, g t) = ∫ t in 0..a, g t := by
    have hz := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := a) g Real.pi
    simp_rw [hsymm] at hz
    simpa [a, show Real.pi - Real.pi/2 = Real.pi/2 by ring] using hz.symm
  have hc : (∫ t in 0..Real.pi, g t) = ∫ t in 0..a, 2 * g t := by
    rw [intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable 0 a)
        (hgc.intervalIntegrable a Real.pi)] at *
    linarith
  let s (t : ℝ) := Real.sin t ^ 2
  let v (t : ℝ) := 2 * Real.sin t * Real.cos t
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0:ℝ)) (b := a) (f := s) (f' := v) (g := d)
    (by apply Continuous.continuousOn; dsimp [s]; fun_prop)
    (fun t _ => by
      convert (Real.hasDerivAt_sin t).pow 2 using 1
      simp [v])
    (fun t ht => by
      rw [min_eq_left ha, max_eq_right ha] at ht
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le
        (ht.2.le.trans hap))) (Real.cos_nonneg_of_mem_Icc
        ⟨by dsimp [a] at *; linarith [ht.1, Real.pi_pos], ht.2.le⟩))
  change (∫ t in 0..a, d (s t) * v t) = _ at hsub
  have hsub' : (∫ t in 0..a, d (s t) * v t) = ∫ x in (0:ℝ)..1, d x := by
    simpa [s, a, Real.sin_pi_div_two] using hsub
  change (∫ t in 0..Real.pi, g t) = ∫ x in (0:ℝ)..1, d x
  rw [hc, ← hsub']
  apply intervalIntegral.integral_congr_Ioo_of_le ha
  intro t ht
  have hsn := Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_le hap)
  have hcs := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩
  have hs2 : 1 - Real.sin t^2 = Real.cos t^2 := by
    linarith only [Real.sin_sq_add_cos_sq t]
  dsimp [d, s, v, g]
  rw [hs2, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hcs, Real.sqrt_sq hsn.le]
  field_simp

/-- Weak convergence to the beta density, in the usual coordinate on `[0,1]`. -/
theorem tendsto_laguerreBulk_density (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n => laguerreBulkAverage n f) atTop
      (𝓝 (∫ x in (0:ℝ)..1, (2 / Real.pi) * Real.sqrt ((1-x)/x) * f x)) := by
  rw [← laguerreBulkIntegral_density f hf]
  exact tendsto_laguerreBulk_average f hf

end ResetSpan.HardEdge
