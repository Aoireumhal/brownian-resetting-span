import ResetSpan.LaguerreBulk
import ResetSpan.LaguerreBulkDensity
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Polynomial approximation upgrades moment convergence to continuous test functions. -/

noncomputable section
open MeasureTheory Polynomial Set Filter Finset
open scoped Topology Interval
namespace ResetSpan.HardEdge

private theorem laguerreBulkIntegral_poly (p : ℝ[X]) :
    laguerreBulkIntegral p.eval =
      ∑ i ∈ p.support, p.coeff i * laguerreBulkIntegral (fun x => x^i) := by
  simp only [laguerreBulkIntegral, eval_eq_sum, Polynomial.sum]
  simp_rw [mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    ring
  · intro i _
    apply Continuous.intervalIntegrable
    fun_prop

private theorem laguerreBulkAverage_poly (p : ℝ[X]) (n : ℕ) :
    laguerreBulkAverage n p.eval =
      ∑ i ∈ p.support, p.coeff i * laguerreBulkAverage n (fun x => x^i) := by
  simp only [laguerreBulkAverage, eval_eq_sum, Polynomial.sum]
  rw [Finset.sum_comm, sum_div]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, mul_div_assoc]

theorem tendsto_laguerreBulk_poly (p : ℝ[X]) :
    Tendsto (fun n => laguerreBulkAverage n p.eval) atTop (𝓝 (laguerreBulkIntegral p.eval)) := by
  rw [laguerreBulkIntegral_poly]
  simp_rw [laguerreBulkAverage_poly, laguerreBulkIntegral_monomial]
  exact tendsto_finsetSum _ (fun i _ => (tendsto_laguerreBulk_monomial i).const_mul (p.coeff i))

private theorem laguerreBulkAverage_dist {p f : ℝ → ℝ} {ε : ℝ}
    (he : 0 ≤ ε) (h : ∀ x ∈ Icc (0:ℝ) 1, |p x - f x| ≤ ε) (n : ℕ) :
    dist (laguerreBulkAverage n f) (laguerreBulkAverage n p) ≤ ε := by
  rw [dist_comm, Real.dist_eq]
  simp only [laguerreBulkAverage]
  rw [← sub_div, abs_div, ← sum_sub_distrib, show |(n:ℝ)| = (n:ℝ) from abs_of_nonneg (by positivity)]
  apply le_trans (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg n))
  have hb := Finset.sum_le_sum (s := laguerreBulkRoots n)
    (fun x hx => h _ (laguerreBulkRoots_normalized_mem n hx))
  apply le_trans (div_le_div_of_nonneg_right hb (Nat.cast_nonneg n))
  simp only [sum_const, (laguerreBulkRoots_spec n).1, nsmul_eq_mul]
  by_cases hn : n=0
  · simpa [hn] using he
  · rw [mul_comm, mul_div_cancel_right₀]
    exact_mod_cast hn

private theorem laguerreBulkIntegral_dist {p f : ℝ → ℝ} (hp : Continuous p) (hf : Continuous f)
    {ε : ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, |p x - f x| ≤ ε) :
    dist (laguerreBulkIntegral p) (laguerreBulkIntegral f) ≤ ε := by
  have hsin (t : ℝ) : Real.sin t ^ 2 ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, by nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.cos t)]⟩
  let w (t : ℝ) : ℝ := 2 / Real.pi * Real.cos t^2
  have hw (t : ℝ) : 0 ≤ w t := by dsimp [w]; positivity
  rw [Real.dist_eq]
  change |(∫ t in 0..Real.pi, w t * p (Real.sin t^2)) -
      (∫ t in 0..Real.pi, w t * f (Real.sin t^2))| ≤ ε
  rw [← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; dsimp [w]; fun_prop)
    (by apply Continuous.intervalIntegrable; dsimp [w]; fun_prop)]
  have hab : (0:ℝ) ≤ Real.pi := Real.pi_pos.le
  apply le_trans (intervalIntegral.abs_integral_le_integral_abs hab)
  calc
    _ ≤ ∫ t in 0..Real.pi, ε * w t := by
      apply intervalIntegral.integral_mono_on hab
      · apply Continuous.intervalIntegrable
        dsimp [w]
        fun_prop
      · apply Continuous.intervalIntegrable
        dsimp [w]
        fun_prop
      · intro t _
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw t), mul_comm ε]
        exact mul_le_mul_of_nonneg_left (h _ (hsin t)) (hw t)
    _ = ε := by
      rw [intervalIntegral.integral_const_mul]
      have hone : (∫ t in 0..Real.pi, w t) = 1 := by
        simp [laguerreBulkIntegral, w]
      rw [hone, mul_one]

/-- The empirical measures of all parameter-one Laguerre zeros, normalized by 4n,
converge weakly to the beta law with parameters 1/2 and 3/2. -/
theorem tendsto_laguerreBulk_average (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n => laguerreBulkAverage n f) atTop (𝓝 (laguerreBulkIntegral f)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn (ε/4) (by positivity)
  have h := fun x hx => (hp x hx).le
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_laguerreBulk_poly p) (ε/4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := laguerreBulkAverage_dist (by positivity : 0 ≤ ε/4) h n
  have h2 := laguerreBulkIntegral_dist p.continuous hf h
  have h3 := hN n hn
  have ht := dist_triangle (laguerreBulkAverage n f) (laguerreBulkAverage n p.eval)
    (laguerreBulkIntegral f)
  have ht' := dist_triangle (laguerreBulkAverage n p.eval) (laguerreBulkIntegral p.eval)
    (laguerreBulkIntegral f)
  linarith

end ResetSpan.HardEdge
