import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

noncomputable section
open Filter
open scoped Topology
namespace ResetSpan

private theorem probability_bulk_factor_full (z : ℂ) :
    Tendsto (fun m : ℕ => ‖((m : ℂ)-z)/((m : ℂ)+z)‖^(2*m)) atTop
      (𝓝 (Real.exp (-4*z.re))) := by
  let g (m : ℕ) := (-2*z)/((m : ℂ)+z)
  have hi : Tendsto (fun m : ℕ => (m : ℂ)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop :
      Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0))
  have hden : Tendsto (fun m : ℕ => 1+z*(m : ℂ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hi :
      Tendsto (fun m : ℕ => z*(m : ℂ)⁻¹) atTop (𝓝 (z*0)))
  have hg : Tendsto (fun m : ℕ => (m : ℂ)*g m) atTop (𝓝 (-2*z)) := by
    have ht := (tendsto_const_nhds (x := -2*z)).div hden one_ne_zero
    rw [div_one] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hmn : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    dsimp [g]
    rw [show 1+z*(m:ℂ)⁻¹ = ((m:ℂ)+z)*(m:ℂ)⁻¹ by rw [add_mul,mul_inv_cancel₀ hmn]]
    by_cases h : (m : ℂ)+z = 0
    · simp [h]
    · field_simp
  have hp := (Complex.tendsto_one_add_pow_exp_of_tendsto hg).norm.pow 2
  rw [Complex.norm_exp, ← Real.exp_nat_mul] at hp
  convert hp.congr' ?_ using 1
  · congr 2
    simp [Complex.mul_re]
    ring
  have hne : ∀ᶠ m : ℕ in atTop, (m : ℂ)+z ≠ 0 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-z.re))] with m hm
    intro he
    have hr := congrArg Complex.re he
    simp at hr
    linarith
  filter_upwards [hne] with m hm
  rw [show 1+g m=((m:ℂ)-z)/((m:ℂ)+z) by dsimp [g]; field_simp; ring]
  rw [norm_pow, ← pow_mul, mul_comm]

/-- The repeated half-plane Schwarz factor has the sharp fixed-frequency limit. -/
theorem probability_bulk_factor_tendsto {ι : Type*} {F : Filter ι} {m k : ι → ℕ}
    (hm : Tendsto m F atTop) (hk : ∀ᶠ i in F, m i-1 ≤ k i ∧ k i ≤ m i) (z : ℂ) :
    Tendsto (fun i => ‖((m i : ℂ)-z)/((m i : ℂ)+z)‖^(2*k i)) F
      (𝓝 (Real.exp (-4*z.re))) := by
  let r (n : ℕ) := ‖((n : ℂ)-z)/((n : ℂ)+z)‖
  have hi : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0))
  have hr : Tendsto r atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ => 1-z*(n : ℂ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hi :
        Tendsto (fun n : ℕ => z*(n : ℂ)⁻¹) atTop (𝓝 (z*0)))
    have hadd : Tendsto (fun n : ℕ => 1+z*(n : ℂ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hi :
        Tendsto (fun n : ℕ => z*(n : ℂ)⁻¹) atTop (𝓝 (z*0)))
    have ht := (hsub.div hadd one_ne_zero).norm
    rw [div_one,norm_one] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnn : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    congr 1
    change (1-z*(n:ℂ)⁻¹)/(1+z*(n:ℂ)⁻¹) = _
    rw [show 1-z*(n:ℂ)⁻¹ = ((n:ℂ)-z)*(n:ℂ)⁻¹ by rw [sub_mul,mul_inv_cancel₀ hnn]]
    rw [show 1+z*(n:ℂ)⁻¹ = ((n:ℂ)+z)*(n:ℂ)⁻¹ by rw [add_mul,mul_inv_cancel₀ hnn]]
    rw [mul_div_mul_right _ _ (inv_ne_zero hnn)]
  have hh : Tendsto (fun i => r (m i)^(2*(m i-k i))) F (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun i => min 1 (r (m i)^2)) (h := fun i => max 1 (r (m i)^2))
    · have hmin := (tendsto_const_nhds (x := (1:ℝ))).min ((hr.comp hm).pow 2)
      norm_num [Function.comp_def] at hmin
      exact hmin
    · have hmax := (tendsto_const_nhds (x := (1:ℝ))).max ((hr.comp hm).pow 2)
      norm_num [Function.comp_def] at hmax
      exact hmax
    all_goals
      filter_upwards [hk] with i hi
      have hcase : m i - k i = 0 ∨ m i - k i = 1 := by omega
      rcases hcase with hc|hc
      · simp only [hc,mul_zero,pow_zero]; first | exact min_le_left _ _ | exact le_max_left _ _
      · simp only [hc,mul_one]; first | exact min_le_right _ _ | exact le_max_right _ _
  have hfull := (probability_bulk_factor_full z).comp hm
  have hquot := hfull.div hh one_ne_zero
  rw [div_one] at hquot
  apply hquot.congr'
  filter_upwards [hk,(hr.comp hm).eventually (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))]
    with i hi hri
  change r (m i)^(2*m i) / r (m i)^(2*(m i-k i)) = r (m i)^(2*k i)
  rw [show 2*m i = 2*k i+2*(m i-k i) by omega, pow_add]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (show r (m i) ≠ 0 from hri.ne'))

end ResetSpan
