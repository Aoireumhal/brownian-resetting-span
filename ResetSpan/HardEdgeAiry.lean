import ResetSpan.LaguerreLargestZero
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.ODE.Gronwall

/-! Differential equation at the ordinary Laguerre soft edge. -/

noncomputable section
open Polynomial Filter Set
open scoped Topology

namespace ResetSpan.HardEdge

private theorem laguerre_coeff_ode (n k : ℕ) :
    ((k : ℝ)+1)*((k : ℝ)+2)*(laguerrePolyOne n).coeff (k+1) +
      ((n : ℝ)-(k : ℝ))*(laguerrePolyOne n).coeff k = 0 := by
  rw [coeff_laguerrePolyOne, coeff_laguerrePolyOne]
  by_cases hk : k ≤ n
  · have h := Nat.choose_succ_right_eq (n+1) (k+1)
    have h' : ((n+1).choose (k+1+1) : ℝ) * ((k : ℝ)+2) =
        ((n+1).choose (k+1) : ℝ) * ((n : ℝ)-(k : ℝ)) := by
      have ht := congrArg (fun a : ℕ => (a : ℝ)) h
      push_cast [Nat.cast_sub (Nat.succ_le_succ hk)] at ht
      rw [Nat.cast_sub hk] at ht
      linear_combination ht
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    field_simp
    linear_combination - ((-1 : ℝ)^k) * h'
  · rw [Nat.choose_eq_zero_of_lt (show n+1 < k+1+1 by omega),
      Nat.choose_eq_zero_of_lt (show n+1 < k+1 by omega)]
    simp

/-- The classical generalized Laguerre differential equation at parameter one. -/
theorem laguerrePolyOne_ode (n : ℕ) :
    X * (laguerrePolyOne n).derivative.derivative +
      (C 2-X)*(laguerrePolyOne n).derivative + C (n : ℝ)*laguerrePolyOne n = 0 := by
  ext k
  rw [sub_mul]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_zero]
  cases k with
  | zero =>
    simpa only [coeff_X_mul_zero, coeff_derivative, Nat.cast_zero, zero_add, one_mul,
      mul_one, sub_zero] using laguerre_coeff_ode n 0
  | succ k =>
    simp only [coeff_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]
    have h := laguerre_coeff_ode n (k+1)
    push_cast at h
    have he : k+1+1 = k+2 := by omega
    simp only [he] at *
    linear_combination h

private def signedLaguerreDerivative (n : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ)^n * (laguerrePolyOne n).derivative.eval x

private def signedLaguerreSecond (n : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ)^n * (laguerrePolyOne n).derivative.derivative.eval x

private theorem signedLaguerre_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (signedLaguerre n) (signedLaguerreDerivative n x) x :=
  ((laguerrePolyOne n).hasDerivAt x).const_mul _

private theorem signedLaguerreDerivative_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (signedLaguerreDerivative n) (signedLaguerreSecond n x) x :=
  (((laguerrePolyOne n).derivative).hasDerivAt x).const_mul _

private theorem signedLaguerre_ode (n : ℕ) (x : ℝ) :
    x * signedLaguerreSecond n x + (2-x) * signedLaguerreDerivative n x +
      (n : ℝ) * signedLaguerre n x = 0 := by
  have h := congrArg (Polynomial.eval x) (laguerrePolyOne_ode n)
  simp only [eval_add, eval_mul, eval_X, eval_sub, eval_C, eval_zero] at h
  unfold signedLaguerreSecond signedLaguerreDerivative signedLaguerre
  linear_combination (-1 : ℝ)^n * h

/-- The Laguerre solution after the change eliminating the first-derivative term. -/
def laguerreGauge (n : ℕ) (x : ℝ) : ℝ :=
  x * Real.exp (-x/2) * signedLaguerre n x

private def laguerreGaugeDerivative (n : ℕ) (x : ℝ) : ℝ :=
  ((1-x/2)*signedLaguerre n x + x*signedLaguerreDerivative n x) * Real.exp (-x/2)

private theorem half_exp_hasDerivAt (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x/2)) ((-1/2)*Real.exp (-x/2)) x := by
  have h : HasDerivAt (fun y : ℝ => -y/2) (-1/2) x := by
    exact (((hasDerivAt_id x).neg).div_const 2)
  simpa only [mul_comm] using h.exp

private theorem laguerreGauge_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (laguerreGauge n) (laguerreGaugeDerivative n x) x := by
  unfold laguerreGauge laguerreGaugeDerivative
  convert (((hasDerivAt_id x).fun_mul (half_exp_hasDerivAt x)).fun_mul
    (signedLaguerre_hasDerivAt n x)) using 1
  all_goals simp only [id]
  ring

private theorem laguerreGaugeDerivative_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (laguerreGaugeDerivative n)
      ((x/4-((n:ℝ)+1))*Real.exp (-x/2)*signedLaguerre n x) x := by
  unfold laguerreGaugeDerivative
  have hx : HasDerivAt (fun z : ℝ => 1-z/2) (-1/2) x := by
    have hy : HasDerivAt (fun z : ℝ => z/2) (1/2) x := (hasDerivAt_id x).div_const 2
    simpa only [neg_div] using hy.const_sub 1
  convert (((hx.fun_mul (signedLaguerre_hasDerivAt n x)).fun_add
    ((hasDerivAt_id x).fun_mul (signedLaguerreDerivative_hasDerivAt n x))).fun_mul
    (half_exp_hasDerivAt x)) using 1
  all_goals simp only [id]
  linear_combination -(Real.exp (-x/2)) * signedLaguerre_ode n x

/-- The normal form has its turning point at 4(n+1). -/
theorem laguerreGauge_ode (n : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (laguerreGauge n)) x = (1/4-((n:ℝ)+1)/x)*laguerreGauge n x := by
  have he : deriv (laguerreGauge n) = laguerreGaugeDerivative n :=
    funext fun t => (laguerreGauge_hasDerivAt n t).deriv
  rw [he, (laguerreGaugeDerivative_hasDerivAt n x).deriv, laguerreGauge]
  field_simp

/-- The turning-point location used in the Airy scaling. -/
def laguerreTurningPoint (n : ℕ) : ℝ := 4*((n:ℝ)+1)

/-- The natural Airy scale δ=(16(n+1))^(1/3). -/
def laguerreAiryScale (n : ℕ) : ℝ := (16*((n:ℝ)+1)) ^ (1/3 : ℝ)

theorem laguerreAiryScale_pos (n : ℕ) : 0 < laguerreAiryScale n := by
  unfold laguerreAiryScale
  positivity

theorem laguerreAiryScale_cube (n : ℕ) :
    laguerreAiryScale n ^ 3 = 4 * laguerreTurningPoint n := by
  unfold laguerreAiryScale laguerreTurningPoint
  rw [← Real.rpow_mul_natCast (by positivity), show (1/3 : ℝ)*(3:ℕ) = 1 by norm_num,
    Real.rpow_one]
  ring

/-- The first-derivative-free Laguerre wave in turning-point coordinates. -/
def laguerreAiryWave (n : ℕ) (t : ℝ) : ℝ :=
  laguerreGauge n (laguerreTurningPoint n + laguerreAiryScale n * t)

theorem laguerreAiryWave_ode (n : ℕ) {t : ℝ}
    (ht : 0 < laguerreTurningPoint n + laguerreAiryScale n*t) :
    deriv (deriv (laguerreAiryWave n)) t =
      (t/(1+(laguerreAiryScale n/laguerreTurningPoint n)*t))*laguerreAiryWave n t := by
  let a := laguerreTurningPoint n
  let δ := laguerreAiryScale n
  let x (t : ℝ) := a+δ*t
  have hδ : 0 < δ := laguerreAiryScale_pos n
  have ha : 0 < a := by dsimp [a, laguerreTurningPoint]; positivity
  have hx (s : ℝ) : HasDerivAt x δ s := by
    simpa only [x, id_eq, mul_one] using (((hasDerivAt_id s).const_mul δ).const_add a)
  have h1 : deriv (laguerreAiryWave n) = fun s => laguerreGaugeDerivative n (x s)*δ := by
    funext s
    exact ((laguerreGauge_hasDerivAt n (x s)).comp s (hx s)).deriv
  have h2 : deriv (deriv (laguerreAiryWave n)) t =
      δ^2*((x t/4-((n:ℝ)+1))*Real.exp (-x t/2)*signedLaguerre n (x t)) := by
    rw [h1]
    have hd := (((laguerreGaugeDerivative_hasDerivAt n (x t)).comp t (hx t)).mul_const δ).deriv
    change deriv (fun s => laguerreGaugeDerivative n (x s)*δ) t = _ at hd
    rw [hd]
    ring
  have ha' : a = 4*((n:ℝ)+1) := rfl
  have hdc : δ^3 = 4*a := laguerreAiryScale_cube n
  have htt : 0 < x t := ht
  have hden : 0 < 1 + (δ/a)*t := by
    have he : 1 + (δ/a)*t = x t/a := by dsimp [x]; field_simp
    rw [he]
    exact div_pos htt ha
  rw [h2]
  change δ^2*((x t/4-((n:ℝ)+1))*Real.exp (-x t/2)*signedLaguerre n (x t)) =
    (t/(1+(δ/a)*t))*laguerreGauge n (x t)
  have hcoef : δ^2*(x t/4-((n:ℝ)+1)) = (t/(1+(δ/a)*t))*x t := by
    have he : 1 + (δ/a)*t = x t/a := by dsimp [x]; field_simp
    rw [he, div_div_eq_mul_div, div_mul_cancel₀ _ htt.ne']
    dsimp only [x]
    linear_combination (t/4)*hdc + (δ^2/4)*ha'
  unfold laguerreGauge
  rw [← mul_assoc, ← mul_assoc, hcoef]
  ring

theorem tendsto_laguerreAiryScale : Tendsto laguerreAiryScale atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (tendsto_atTop_add_const_right atTop (1:ℝ) hn).const_mul_atTop
    (show (0:ℝ)<16 by norm_num)
  exact (tendsto_rpow_atTop (show (0:ℝ)<1/3 by norm_num)).comp h

theorem tendsto_laguerreAiryScale_div_turningPoint :
    Tendsto (fun n : ℕ => laguerreAiryScale n / laguerreTurningPoint n) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp tendsto_laguerreAiryScale)).const_mul (4 : ℝ)
  rw [mul_zero] at h
  apply h.congr
  intro n
  have hs := laguerreAiryScale_cube n
  have ha : 0 < laguerreTurningPoint n := by unfold laguerreTurningPoint; positivity
  have hδ := laguerreAiryScale_pos n
  change (4 : ℝ) * (laguerreAiryScale n^2)⁻¹ = laguerreAiryScale n/laguerreTurningPoint n
  field_simp
  linarith

/-- The potential in the rescaled Laguerre equation converges uniformly to the
Airy potential on every bounded interval in the turning-point coordinate. -/
theorem laguerreAiryPotential_uniform {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ R →
      0 < laguerreTurningPoint n + laguerreAiryScale n*t ∧
      |t/(1+(laguerreAiryScale n/laguerreTurningPoint n)*t) - t| < ε := by
  let r (n : ℕ) := laguerreAiryScale n/laguerreTurningPoint n
  have hlim : Tendsto r atTop (𝓝 0) := tendsto_laguerreAiryScale_div_turningPoint
  have hsmall : 0 < min (1/(2*(R+1))) (ε/(2*R^2+1)) :=
    lt_min (by positivity) (by positivity)
  filter_upwards [hlim.eventually (gt_mem_nhds hsmall)] with n hn t ht
  have ha : 0 < laguerreTurningPoint n := by unfold laguerreTurningPoint; positivity
  have hδ := laguerreAiryScale_pos n
  have hr : 0 < r n := div_pos hδ ha
  have hhalf := (lt_div_iff₀ (by positivity : 0 < 2*(R+1))).mp (hn.trans_le (min_le_left _ _))
  have he := (lt_div_iff₀ (by positivity : 0 < 2*R^2+1)).mp (hn.trans_le (min_le_right _ _))
  have htlo := (abs_le.mp ht).1
  have hden : 1/2 < 1 + r n*t := by
    nlinarith only [hhalf, hr, mul_le_mul_of_nonneg_left htlo hr.le]
  have hdp : 0 < 1+r n*t := by linarith
  constructor
  · have h := mul_pos ha hdp
    dsimp [r] at h
    rwa [mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ ha.ne'] at h
  · change |t/(1+r n*t)-t| < ε
    rw [show t/(1+r n*t)-t = -(r n*t^2)/(1+r n*t) by
        apply (eq_div_iff hdp.ne').2
        rw [sub_mul, div_mul_cancel₀ _ hdp.ne']
        ring,
      abs_div, abs_neg, abs_of_nonneg (mul_nonneg hr.le (sq_nonneg _)), abs_of_pos hdp]
    apply (div_lt_iff₀ hdp).2
    have ht' : t^2 ≤ R^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
    have hle := mul_le_mul_of_nonneg_left ht' hr.le
    nlinarith only [he, hle, hr, mul_lt_mul_of_pos_left hden hε]

private theorem laguerreAiryWave_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt (laguerreAiryWave n)
      (laguerreGaugeDerivative n (laguerreTurningPoint n+laguerreAiryScale n*t)*laguerreAiryScale n) t := by
  have hx : HasDerivAt (fun s : ℝ => laguerreTurningPoint n+laguerreAiryScale n*s)
      (laguerreAiryScale n) t := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id t).const_mul (laguerreAiryScale n)).const_add (laguerreTurningPoint n))
  exact (laguerreGauge_hasDerivAt n _).comp t hx

private theorem laguerreAiryWave_differentiable (n : ℕ) :
    Differentiable ℝ (laguerreAiryWave n) :=
  fun t => (laguerreAiryWave_hasDerivAt n t).differentiableAt

private theorem laguerreAiryWave_deriv_differentiable (n : ℕ) :
    Differentiable ℝ (deriv (laguerreAiryWave n)) := by
  have he : deriv (laguerreAiryWave n) = fun t =>
      laguerreGaugeDerivative n (laguerreTurningPoint n+laguerreAiryScale n*t)*laguerreAiryScale n :=
    funext fun t => (laguerreAiryWave_hasDerivAt n t).deriv
  rw [he]
  have h₁ : Differentiable ℝ (laguerreGaugeDerivative n) :=
    fun t => (laguerreGaugeDerivative_hasDerivAt n t).differentiableAt
  exact (h₁.comp (by fun_prop)).mul_const _

/-- The polynomial solution, with the sign of its leading coefficient removed,
has positive gauged values to the right of the turning point. -/
theorem laguerreAiryWave_pos (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < laguerreAiryWave n t := by
  let x := laguerreTurningPoint n+laguerreAiryScale n*t
  have ha : 0 < laguerreTurningPoint n := by unfold laguerreTurningPoint; positivity
  have hxt : laguerreTurningPoint n ≤ x := le_add_of_nonneg_right
    (mul_nonneg (laguerreAiryScale_pos n).le ht)
  have hsign : 0 < signedLaguerre n x := by
    cases n with
    | zero => simp [signedLaguerre_zero]
    | succ n =>
      apply positive_after_root (largestLaguerreZero_spec n).1
      apply lt_of_lt_of_le (largestLaguerreZero_spec n).2.2.1
      apply le_trans _ hxt
      unfold laguerreTurningPoint
      push_cast
      linarith
  exact mul_pos (mul_pos (ha.trans_le hxt) (Real.exp_pos _)) hsign

/-- The gauge makes the polynomial solution decay at positive infinity. -/
theorem laguerreAiryWave_tendsto_zero (n : ℕ) :
    Tendsto (laguerreAiryWave n) atTop (𝓝 0) := by
  let P : ℝ[X] := (X*C ((-1:ℝ)^n)*laguerrePolyOne n).comp (C 2 * X)
  let x (t : ℝ) := laguerreTurningPoint n+laguerreAiryScale n*t
  have ht : Tendsto x atTop atTop := tendsto_atTop_add_const_left _ _
    (tendsto_id.const_mul_atTop (laguerreAiryScale_pos n))
  have hx : Tendsto (fun t => x t / 2) atTop atTop := by
    simpa only [div_eq_mul_inv, mul_comm] using ht.const_mul_atTop (show 0 < (2:ℝ)⁻¹ by norm_num)
  apply (P.tendsto_div_exp_atTop.comp hx).congr
  intro t
  unfold P laguerreAiryWave laguerreGauge signedLaguerre
  change (((X*C ((-1:ℝ)^n)*laguerrePolyOne n).comp (C 2 * X)).eval (x t/2)) /
    Real.exp (x t/2) = x t * Real.exp (-x t/2) * ((-1:ℝ)^n*(laguerrePolyOne n).eval (x t))
  have he : ((C (2:ℝ))*X).eval (x t/2) = x t := by
    simp only [eval_mul, eval_C, eval_X]
    ring
  rw [eval_comp, he]
  simp only [eval_mul, eval_X, eval_C, div_eq_mul_inv, ← Real.exp_neg]
  rw [neg_mul]
  ring

private theorem laguerreAiryWave_deriv_mono (n : ℕ) :
    MonotoneOn (deriv (laguerreAiryWave n)) (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _) (laguerreAiryWave_deriv_differentiable n).continuous.continuousOn
  · exact (laguerreAiryWave_deriv_differentiable n).differentiableOn
  · intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    have ha : 0 < laguerreTurningPoint n := by unfold laguerreTurningPoint; positivity
    have hδ := laguerreAiryScale_pos n
    rw [laguerreAiryWave_ode n (by positivity)]
    have hw := laguerreAiryWave_pos n ht'
    positivity

theorem laguerreAiryWave_deriv_nonpos (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    deriv (laguerreAiryWave n) t ≤ 0 := by
  by_contra! hd
  have hpos := laguerreAiryWave_pos n ht
  obtain ⟨b, hb, hl⟩ := ((eventually_gt_atTop t).and
    ((laguerreAiryWave_tendsto_zero n).eventually (gt_mem_nhds hpos))).exists
  have hdiff := laguerreAiryWave_differentiable n
  obtain ⟨c, hc, hcs⟩ := exists_deriv_eq_slope (laguerreAiryWave n) hb
    hdiff.continuous.continuousOn hdiff.differentiableOn
  have hmono := laguerreAiryWave_deriv_mono n (show t ∈ Set.Ici 0 from ht)
    (show c ∈ Set.Ici 0 from ht.trans hc.1.le) hc.1.le
  have hp := hd.trans_le hmono
  rw [hcs] at hp
  have hdiffp := (lt_div_iff₀ (sub_pos.mpr hb)).mp hp
  linarith

/-- On the positive side of the turning point this solution is the
positive decreasing branch. -/
theorem laguerreAiryWave_antitone (n : ℕ) : AntitoneOn (laguerreAiryWave n) (Set.Ici 0) := by
  have hdiff := laguerreAiryWave_differentiable n
  exact antitoneOn_of_deriv_nonpos (convex_Ici _) hdiff.continuous.continuousOn hdiff.differentiableOn
    fun t ht => laguerreAiryWave_deriv_nonpos n (interior_subset ht)

/-- Turn the positive decreasing Laguerre branch into a solution with value one at zero. -/
def normalizedLaguerreAiryWave (n : ℕ) (t : ℝ) : ℝ :=
  laguerreAiryWave n t / laguerreAiryWave n 0

theorem normalizedLaguerreAiryWave_zero (n : ℕ) : normalizedLaguerreAiryWave n 0 = 1 :=
  div_self (laguerreAiryWave_pos n le_rfl).ne'

theorem normalizedLaguerreAiryWave_pos (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 < normalizedLaguerreAiryWave n t :=
  div_pos (laguerreAiryWave_pos n ht) (laguerreAiryWave_pos n le_rfl)

theorem normalizedLaguerreAiryWave_differentiable (n : ℕ) :
    Differentiable ℝ (normalizedLaguerreAiryWave n) :=
  (laguerreAiryWave_differentiable n).div_const _

private theorem normalizedLaguerreAiryWave_deriv (n : ℕ) :
    deriv (normalizedLaguerreAiryWave n) =
      fun t => deriv (laguerreAiryWave n) t / laguerreAiryWave n 0 := by
  funext t
  exact (((laguerreAiryWave_differentiable n t).hasDerivAt).div_const _).deriv

theorem normalizedLaguerreAiryWave_deriv_differentiable (n : ℕ) :
    Differentiable ℝ (deriv (normalizedLaguerreAiryWave n)) := by
  rw [normalizedLaguerreAiryWave_deriv]
  exact (laguerreAiryWave_deriv_differentiable n).div_const _

theorem normalizedLaguerreAiryWave_ode (n : ℕ) {t : ℝ}
    (ht : 0 < laguerreTurningPoint n + laguerreAiryScale n*t) :
    deriv (deriv (normalizedLaguerreAiryWave n)) t =
      (t/(1+(laguerreAiryScale n/laguerreTurningPoint n)*t))*normalizedLaguerreAiryWave n t := by
  rw [normalizedLaguerreAiryWave_deriv]
  have h := (((laguerreAiryWave_deriv_differentiable n t).hasDerivAt).div_const
    (laguerreAiryWave n 0)).deriv
  rw [h, laguerreAiryWave_ode n ht, normalizedLaguerreAiryWave]
  ring

private theorem normalizedLaguerreAiryWave_deriv_nonpos (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    deriv (normalizedLaguerreAiryWave n) t ≤ 0 := by
  rw [normalizedLaguerreAiryWave_deriv]
  exact div_nonpos_of_nonpos_of_nonneg (laguerreAiryWave_deriv_nonpos n ht)
    (laguerreAiryWave_pos n le_rfl).le

theorem normalizedLaguerreAiryWave_antitone (n : ℕ) :
    AntitoneOn (normalizedLaguerreAiryWave n) (Set.Ici 0) := by
  intro a ha b hb hab
  exact div_le_div_of_nonneg_right (laguerreAiryWave_antitone n ha hb hab)
    (laguerreAiryWave_pos n le_rfl).le

theorem normalizedLaguerreAiryWave_tendsto_zero (n : ℕ) :
    Tendsto (normalizedLaguerreAiryWave n) atTop (𝓝 0) := by
  change Tendsto (fun t => laguerreAiryWave n t / laguerreAiryWave n 0) atTop (𝓝 0)
  simpa only [zero_div] using (laguerreAiryWave_tendsto_zero n).div_const (laguerreAiryWave n 0)

theorem normalizedLaguerreAiryWave_deriv_tendsto_zero (n : ℕ) :
    Tendsto (deriv (normalizedLaguerreAiryWave n)) atTop (𝓝 0) := by
  let f := normalizedLaguerreAiryWave n
  have hstep : Tendsto (fun t : ℝ => t-1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1:ℝ) tendsto_id
  have hf := normalizedLaguerreAiryWave_tendsto_zero n
  have hlow := hf.sub (hf.comp hstep)
  rw [sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have hdiff := normalizedLaguerreAiryWave_differentiable n
    obtain ⟨z, hz, hz'⟩ := exists_deriv_eq_slope f (show t-1 < t by linarith)
      hdiff.continuous.continuousOn hdiff.differentiableOn
    have hmono := laguerreAiryWave_deriv_mono n
      (show z ∈ Set.Ici 0 from (sub_nonneg.mpr ht).trans hz.1.le)
      (show t ∈ Set.Ici 0 from zero_le_one.trans ht) hz.2.le
    have hmono' : deriv f z ≤ deriv f t := by
      change deriv (normalizedLaguerreAiryWave n) z ≤ deriv (normalizedLaguerreAiryWave n) t
      rw [normalizedLaguerreAiryWave_deriv]
      exact div_le_div_of_nonneg_right hmono (laguerreAiryWave_pos n le_rfl).le
    rw [hz', show t-(t-1)=1 by ring, div_one] at hmono'
    exact hmono'
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact normalizedLaguerreAiryWave_deriv_nonpos n ht

/-- The initial logarithmic slopes of the normalized Laguerre branches stay
between −2 and 0, independently of degree. -/
theorem normalizedLaguerreAiryWave_slope_mem (n : ℕ) :
    deriv (normalizedLaguerreAiryWave n) 0 ∈ Set.Icc (-2) 0 := by
  let f := normalizedLaguerreAiryWave n
  have hf := normalizedLaguerreAiryWave_differentiable n
  have hfd := normalizedLaguerreAiryWave_deriv_differentiable n
  have h0 : f 0 = 1 := normalizedLaguerreAiryWave_zero n
  have h1 : 0 < f 1 := normalizedLaguerreAiryWave_pos _ zero_le_one
  obtain ⟨z,hz,hdz⟩ := exists_deriv_eq_slope f (show (0:ℝ)<1 by norm_num)
    hf.continuous.continuousOn hf.differentiableOn
  obtain ⟨w,hw,hdw⟩ := exists_deriv_eq_slope (deriv f) hz.1
    hfd.continuous.continuousOn hfd.differentiableOn
  have hwa : 0 < laguerreTurningPoint n + laguerreAiryScale n*w := by
    have hδ := laguerreAiryScale_pos n
    have hp : 0 < laguerreTurningPoint n := by unfold laguerreTurningPoint; positivity
    positivity [hw.1]
  have hbound : deriv (deriv f) w ≤ 1 := by
    have hfpos : 0 < f w := normalizedLaguerreAiryWave_pos n hw.1.le
    have hfle : f w ≤ 1 := by
      rw [← h0]
      exact normalizedLaguerreAiryWave_antitone n (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr (le_refl _)) hw.1.le hw.1.le
    change deriv (deriv (normalizedLaguerreAiryWave n)) w ≤ 1
    rw [normalizedLaguerreAiryWave_ode n hwa]
    have hden : 0 ≤ (laguerreAiryScale n/laguerreTurningPoint n)*w := by
      have hδ := laguerreAiryScale_pos n
      have hp : 0 < laguerreTurningPoint n := by unfold laguerreTurningPoint; positivity
      positivity [hw.1]
    have hw1 : w ≤ 1 := (hw.2.trans hz.2).le
    have hpot : w/(1+(laguerreAiryScale n/laguerreTurningPoint n)*w) ≤ 1 :=
      (div_le_one (by linarith)).2 (by linarith)
    exact (mul_le_of_le_one_left hfpos.le hpot).trans hfle
  rw [hdw, sub_zero] at hbound
  have hbound' := (div_le_iff₀ hz.1).mp hbound
  rw [hdz, h0, sub_zero, div_one, one_mul] at hbound'
  exact ⟨by linarith [hz.2], normalizedLaguerreAiryWave_deriv_nonpos n le_rfl⟩

private theorem laguerreAiryRatio_antitone :
    Antitone (fun n => laguerreAiryScale n/laguerreTurningPoint n) := by
  have hscale : Monotone laguerreAiryScale := by
    intro m n hmn
    unfold laguerreAiryScale
    have hm : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have he (n : ℕ) : laguerreAiryScale n/laguerreTurningPoint n =
      4/laguerreAiryScale n^2 := by
    have ha : 0 < laguerreTurningPoint n := by unfold laguerreTurningPoint; positivity
    have hδ := laguerreAiryScale_pos n
    have heq := laguerreAiryScale_cube n
    field_simp
    linarith
  intro m n hmn
  simp only [he]
  exact div_le_div_of_nonneg_left (by norm_num)
    (sq_pos_of_pos (laguerreAiryScale_pos m))
    (pow_le_pow_left₀ (laguerreAiryScale_pos m).le (hscale hmn) _)

private theorem laguerreAiryPotential_mono (t : ℝ) (ht : 0 ≤ t) :
    Monotone (fun n => t/(1+(laguerreAiryScale n/laguerreTurningPoint n)*t)) := by
  intro m n hmn
  apply div_le_div_of_nonneg_left ht
  · have ha : 0 < laguerreTurningPoint n := by unfold laguerreTurningPoint; positivity
    have hδ := laguerreAiryScale_pos n
    positivity
  · simpa only [add_comm _ (1:ℝ)] using
      add_le_add_left (mul_le_mul_of_nonneg_right (laguerreAiryRatio_antitone hmn) ht) 1

/-- The initial slope is monotone in degree by comparison of Wronskians. -/
theorem normalizedLaguerreAiryWave_slope_antitone :
    Antitone (fun n => deriv (normalizedLaguerreAiryWave n) 0) := by
  intro m n hmn
  let f := normalizedLaguerreAiryWave m
  let g := normalizedLaguerreAiryWave n
  let W (t : ℝ) := deriv f t * g t - f t * deriv g t
  have hf := normalizedLaguerreAiryWave_differentiable m
  have hg := normalizedLaguerreAiryWave_differentiable n
  have hfd := normalizedLaguerreAiryWave_deriv_differentiable m
  have hgd := normalizedLaguerreAiryWave_deriv_differentiable n
  have hW (t : ℝ) : HasDerivAt W
      ((deriv (deriv f) t*g t + deriv f t*deriv g t) -
        (deriv f t*deriv g t + f t*deriv (deriv g) t)) t := by
    exact (((hfd t).hasDerivAt.fun_mul (hg t).hasDerivAt).fun_sub
      ((hf t).hasDerivAt.fun_mul (hgd t).hasDerivAt)).congr_deriv (by ring)
  have hWd : Differentiable ℝ W := fun t => (hW t).differentiableAt
  have hWa : AntitoneOn W (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hWd.continuous.continuousOn hWd.differentiableOn
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    have hx (j : ℕ) : 0 < laguerreTurningPoint j+laguerreAiryScale j*t := by
      have ha : 0 < laguerreTurningPoint j := by unfold laguerreTurningPoint; positivity
      have hδ := laguerreAiryScale_pos j
      positivity
    let Vm := t/(1+(laguerreAiryScale m/laguerreTurningPoint m)*t)
    let Vn := t/(1+(laguerreAiryScale n/laguerreTurningPoint n)*t)
    have he : deriv W t = (Vm-Vn)*(f t*g t) := by
      rw [(hW t).deriv]
      dsimp only [f,g]
      rw [normalizedLaguerreAiryWave_ode _ (hx m), normalizedLaguerreAiryWave_ode _ (hx n)]
      dsimp [Vm,Vn]
      ring
    rw [he]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (laguerreAiryPotential_mono t ht' hmn))
      (mul_nonneg (normalizedLaguerreAiryWave_pos _ ht').le (normalizedLaguerreAiryWave_pos _ ht').le)
  have hlim : Tendsto W atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using
      ((normalizedLaguerreAiryWave_deriv_tendsto_zero m).mul
        (normalizedLaguerreAiryWave_tendsto_zero n)).sub
        ((normalizedLaguerreAiryWave_tendsto_zero m).mul
          (normalizedLaguerreAiryWave_deriv_tendsto_zero n))
  have hW0 : 0 ≤ W 0 := le_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hWa (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr (le_refl _)) ht ht)
  dsimp [W, f, g] at hW0
  rw [normalizedLaguerreAiryWave_zero, normalizedLaguerreAiryWave_zero, mul_one,
    one_mul, sub_nonneg] at hW0
  exact hW0

/-- Limiting initial slope of the normalized recessive Laguerre solutions. -/
def laguerreAirySlope : ℝ := ⨅ n : ℕ, deriv (normalizedLaguerreAiryWave n) 0

theorem tendsto_normalizedLaguerreAiryWave_slope :
    Tendsto (fun n => deriv (normalizedLaguerreAiryWave n) 0) atTop (𝓝 laguerreAirySlope) := by
  apply tendsto_atTop_ciInf normalizedLaguerreAiryWave_slope_antitone
  refine ⟨-2, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (normalizedLaguerreAiryWave_slope_mem n).1

def airyLaguerrePhase (n : ℕ) (t : ℝ) : ℝ × ℝ :=
  (normalizedLaguerreAiryWave n t, deriv (normalizedLaguerreAiryWave n) t)

private def airyLinearField (c : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (u.2, c*u.1)

def laguerreAiryPotential (n : ℕ) (t : ℝ) : ℝ :=
  t/(1+(laguerreAiryScale n/laguerreTurningPoint n)*t)

private theorem airyLaguerrePhase_hasDerivAt (n : ℕ) {t : ℝ}
    (ht : 0 < laguerreTurningPoint n+laguerreAiryScale n*t) :
    HasDerivAt (airyLaguerrePhase n)
      (airyLinearField (laguerreAiryPotential n t) (airyLaguerrePhase n t)) t := by
  have h := ((normalizedLaguerreAiryWave_differentiable n t).hasDerivAt).prodMk
    ((normalizedLaguerreAiryWave_deriv_differentiable n t).hasDerivAt)
  rw [normalizedLaguerreAiryWave_ode n ht] at h
  exact h

private theorem airyLaguerrePhase_continuous (n : ℕ) :
    Continuous (airyLaguerrePhase n) :=
  (normalizedLaguerreAiryWave_differentiable n).continuous.prodMk
    (normalizedLaguerreAiryWave_deriv_differentiable n).continuous

private theorem norm_airyLinearField_le {c K : ℝ} (hK : 1 ≤ K) (hc : |c| ≤ K) (p : ℝ × ℝ) :
    ‖airyLinearField c p‖ ≤ K*‖p‖ := by
  rw [airyLinearField, Prod.norm_def, max_le_iff]
  have h1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
  have h2 : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
  constructor
  · exact h2.trans (le_mul_of_one_le_left (norm_nonneg _) hK)
  · rw [norm_mul, Real.norm_eq_abs c]
    exact mul_le_mul hc h1 (norm_nonneg _) (zero_le_one.trans hK)

private theorem norm_airyLinearField_sub_le (c d : ℝ) (u v : ℝ × ℝ) :
    ‖airyLinearField c u - airyLinearField d v‖ ≤
      ‖airyLinearField c (u-v)‖ + |c-d| * ‖v‖ := by
  have he : airyLinearField c u - airyLinearField d v =
      airyLinearField c (u-v) + (0, (c-d)*v.1) := by
    ext <;> simp [airyLinearField]
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add_right
  rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_mul, Real.norm_eq_abs (c-d)]
  exact mul_le_mul_of_nonneg_left (le_max_left ‖v.1‖ ‖v.2‖) (abs_nonneg _)

private theorem airyLaguerrePhase_time_hasDerivAt (n : ℕ) (σ : ℝ) {t : ℝ}
    (ht : 0 < laguerreTurningPoint n + laguerreAiryScale n*(σ*t)) :
    HasDerivAt (fun t : ℝ => airyLaguerrePhase n (σ*t))
      (σ • airyLinearField (laguerreAiryPotential n (σ*t)) (airyLaguerrePhase n (σ*t))) t := by
  have hs : HasDerivAt (fun t : ℝ => σ*t) σ t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul σ
  exact (airyLaguerrePhase_hasDerivAt n ht).scomp t hs

private theorem airyLaguerrePhase_norm_zero_le (n : ℕ) : ‖airyLaguerrePhase n 0‖ ≤ 2 := by
  rw [airyLaguerrePhase, normalizedLaguerreAiryWave_zero, Prod.norm_def,
    norm_one, Real.norm_eq_abs, max_le_iff, abs_le]
  have h := normalizedLaguerreAiryWave_slope_mem n
  exact ⟨by norm_num, h.1, h.2.trans (by norm_num)⟩

private theorem airyLaguerrePhase_norm_le {R K σ : ℝ} (hK : 1 ≤ K) (hσ : |σ| = 1)
    (n : ℕ)
    (hpot : ∀ t : ℝ, |t| ≤ R →
      0 < laguerreTurningPoint n + laguerreAiryScale n*t ∧ |laguerreAiryPotential n t| ≤ K) :
    ∀ t ∈ Set.Icc 0 R, ‖airyLaguerrePhase n (σ*t)‖ ≤ 2*Real.exp (K*R) := by
  let f (t : ℝ) := airyLaguerrePhase n (σ*t)
  let f' (t : ℝ) := σ • airyLinearField (laguerreAiryPotential n (σ*t)) (f t)
  have hfc : Continuous f := (airyLaguerrePhase_continuous n).comp (by fun_prop)
  have habs (t : ℝ) (ht : t ∈ Set.Ico 0 R) : |σ*t| ≤ R := by
    rw [abs_mul, hσ, one_mul, abs_of_nonneg ht.1]
    exact ht.2.le
  have hd (t : ℝ) (ht : t ∈ Set.Ico 0 R) : HasDerivWithinAt f (f' t) (Set.Ici t) t :=
    (airyLaguerrePhase_time_hasDerivAt n σ (hpot _ (habs t ht)).1).hasDerivWithinAt
  have h0 : ‖f 0‖ ≤ 2 := by simpa only [f, mul_zero] using airyLaguerrePhase_norm_zero_le n
  have hbound (t : ℝ) (ht : t ∈ Set.Ico 0 R) : ‖f' t‖ ≤ K*‖f t‖+0 := by
    change ‖σ • airyLinearField (laguerreAiryPotential n (σ*t)) (f t)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs σ, hσ, one_mul, add_zero]
    exact norm_airyLinearField_le hK (hpot _ (habs t ht)).2 (f t)
  intro t ht
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le hfc.continuousOn hd h0 hbound t ht
  have hKp : 0 < K := zero_lt_one.trans_le hK
  rw [gronwallBound_of_K_ne_0 hKp.ne'] at hh
  simp only [sub_zero, zero_div, zero_mul, add_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hKp.le)) (by norm_num))

theorem airyLaguerrePhase_dist_le {R K σ Δ E : ℝ} (_hR : 0 ≤ R) (hK : 1 ≤ K)
    (hσ : |σ| = 1) (hΔ : 0 ≤ Δ) (hE : 0 ≤ E) (m n : ℕ)
    (hpot : ∀ j ∈ ({m,n}:Set ℕ), ∀ t : ℝ, |t| ≤ R →
      0 < laguerreTurningPoint j + laguerreAiryScale j*t ∧ |laguerreAiryPotential j t| ≤ K)
    (hinit : ‖airyLaguerrePhase m 0 - airyLaguerrePhase n 0‖ ≤ Δ)
    (hclose : ∀ t : ℝ, |t| ≤ R → |laguerreAiryPotential m t-laguerreAiryPotential n t| ≤ E) :
    ∀ t ∈ Set.Icc 0 R, dist (airyLaguerrePhase m (σ*t)) (airyLaguerrePhase n (σ*t)) ≤
      (Δ + E*(2*Real.exp (K*R)))*Real.exp (K*R) := by
  let M := 2*Real.exp (K*R)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let w (j : ℕ) (t : ℝ) := airyLaguerrePhase j (σ*t)
  let v (j : ℕ) (t : ℝ) := σ • airyLinearField (laguerreAiryPotential j (σ*t)) (w j t)
  let f (t : ℝ) := w m t - w n t
  let f' (t : ℝ) := v m t - v n t
  have hm : m ∈ ({m,n}:Set ℕ) := by simp
  have hn : n ∈ ({m,n}:Set ℕ) := by simp
  have hfc (j : ℕ) : Continuous (w j) := (airyLaguerrePhase_continuous j).comp (by fun_prop)
  have hf : Continuous f := (hfc m).sub (hfc n)
  have habs (t : ℝ) (ht : t ∈ Set.Ico 0 R) : |σ*t| ≤ R := by
    rw [abs_mul, hσ, one_mul, abs_of_nonneg ht.1]
    exact ht.2.le
  have hda (j : ℕ) (hj : j ∈ ({m,n}:Set ℕ)) (t : ℝ) (ht : t ∈ Set.Ico 0 R) :
      HasDerivAt (w j) (v j t) t :=
    airyLaguerrePhase_time_hasDerivAt j σ ((hpot j hj _ (habs t ht)).1)
  have hd (t : ℝ) (ht : t ∈ Set.Ico 0 R) : HasDerivWithinAt f (f' t) (Set.Ici t) t :=
    ((hda m hm t ht).fun_sub (hda n hn t ht)).hasDerivWithinAt
  have h0 : ‖f 0‖ ≤ Δ := by simpa only [f,w,mul_zero] using hinit
  have hbound (t : ℝ) (ht : t ∈ Set.Ico 0 R) : ‖f' t‖ ≤ K*‖f t‖+E*M := by
    let c := laguerreAiryPotential m (σ*t)
    let d := laguerreAiryPotential n (σ*t)
    have hB : ‖w n t‖ ≤ M :=
      airyLaguerrePhase_norm_le hK hσ n (hpot n hn) t ⟨ht.1, ht.2.le⟩
    change ‖σ • airyLinearField c (w m t) - σ • airyLinearField d (w n t)‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs σ, hσ, one_mul]
    exact (norm_airyLinearField_sub_le c d _ _).trans (add_le_add
      (norm_airyLinearField_le hK (hpot m hm _ (habs t ht)).2 _)
      (mul_le_mul (hclose _ (habs t ht)) hB (norm_nonneg _) hE))
  intro t ht
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le hf.continuousOn hd h0 hbound t ht
  have hKp : 0 < K := zero_lt_one.trans_le hK
  rw [gronwallBound_of_K_ne_0 hKp.ne', sub_zero] at hh
  have hExp : Real.exp (K*t) ≤ Real.exp (K*R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hKp.le)
  have hsub : 0 ≤ Real.exp (K*t)-1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.2 (mul_nonneg hKp.le ht.1))
  have hdiv : E*M/K ≤ E*M := div_le_self (mul_nonneg hE hM) hK
  rw [dist_eq_norm]
  apply hh.trans
  calc
    _ ≤ Δ*Real.exp (K*R) + (E*M)*Real.exp (K*R) :=
      add_le_add (mul_le_mul_of_nonneg_left hExp hΔ)
        (mul_le_mul hdiv (by linarith) hsub (mul_nonneg hE hM))
    _ = _ := by ring

private theorem airyLaguerrePhase_uniformCauchy (R : ℝ) (hR : 0 ≤ R) :
    UniformCauchySeqOn airyLaguerrePhase atTop (Set.Icc (-R) R) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  let K := R+1
  let G := Real.exp (K*R)
  let B := 2*G
  let η := min 1 (ε/(4*(1+B)*G))
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hG : 0 < G := Real.exp_pos _
  have hB : 0 < B := mul_pos (by norm_num) hG
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η ≤ ε/(4*(1+B)*G) := min_le_right _ _
  have hpot := laguerreAiryPotential_uniform hR hη
  have hslope := Metric.tendsto_nhds.mp tendsto_normalizedLaguerreAiryWave_slope η hη
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hpot.and hslope)
  refine ⟨N, fun m hm n hn t ht => ?_⟩
  have hM := hN m hm
  have hN' := hN n hn
  have hinit : ‖airyLaguerrePhase m 0 - airyLaguerrePhase n 0‖ ≤ 2*η := by
    simp only [airyLaguerrePhase, normalizedLaguerreAiryWave_zero, Prod.sub_def, sub_self,
      Prod.norm_def, norm_zero, max_le_iff, Real.norm_eq_abs]
    have hh := dist_triangle (deriv (normalizedLaguerreAiryWave m) 0) laguerreAirySlope
      (deriv (normalizedLaguerreAiryWave n) 0)
    rw [dist_comm laguerreAirySlope] at hh
    simp only [Real.dist_eq] at hh
    have hmδ := hM.2
    have hnδ := hN'.2
    simp only [Real.dist_eq] at hmδ hnδ
    exact ⟨by positivity, hh.trans (by linarith)⟩
  have hp (j : ℕ) (hj : j ∈ ({m,n}:Set ℕ)) (x : ℝ) (hx : |x|≤R) :
      0 < laguerreTurningPoint j+laguerreAiryScale j*x ∧ |laguerreAiryPotential j x| ≤ K := by
    have h : 0 < laguerreTurningPoint j+laguerreAiryScale j*x ∧
        |laguerreAiryPotential j x-x| < η := by
      rcases (Set.mem_insert_iff).mp hj with rfl | h
      · exact hM.1 x hx
      · rw [Set.mem_singleton_iff] at h
        subst j
        exact hN'.1 x hx
    refine ⟨h.1, ?_⟩
    have ht := abs_add_le (laguerreAiryPotential j x-x) x
    rw [sub_add_cancel] at ht
    dsimp [K]
    linarith [h.2]
  have hpclose (x : ℝ) (hx : |x| ≤ R) :
      |laguerreAiryPotential m x-laguerreAiryPotential n x| ≤ 2*η := by
    have ht := abs_sub_le (laguerreAiryPotential m x) x (laguerreAiryPotential n x)
    rw [abs_sub_comm x] at ht
    have hmδ : |laguerreAiryPotential m x-x| < η := (hM.1 x hx).2
    have hnδ : |laguerreAiryPotential n x-x| < η := (hN'.1 x hx).2
    exact ht.trans (by linarith)
  obtain ⟨σ,s,hσ,hs,he⟩ : ∃ σ s : ℝ, |σ| = 1 ∧ s ∈ Set.Icc 0 R ∧ σ*s=t := by
    by_cases h : 0 ≤ t
    · exact ⟨1,t,abs_one, ⟨h,ht.2⟩, one_mul _⟩
    · refine ⟨-1,-t,by norm_num, ⟨by linarith,by linarith [ht.1]⟩, ?_⟩
      ring
  rw [← he]
  have hb := airyLaguerrePhase_dist_le (K := K) hR hK hσ
    (by positivity : 0 ≤ 2*η) (by positivity : 0 ≤ 2*η) m n hp hinit hpclose s hs
  change _ ≤ (2*η+2*η*B)*G at hb
  apply hb.trans_lt
  have he' := (le_div_iff₀ (show 0 < 4*(1+B)*G by positivity)).mp hηε
  nlinarith only [he', hε]

private theorem airyLaguerrePhase_tendsto_exists (t : ℝ) :
    ∃ z : ℝ × ℝ, Tendsto (fun n => airyLaguerrePhase n t) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp
    (airyLaguerrePhase_uniformCauchy |t| (abs_nonneg t)) ε hε
  exact ⟨N, fun m hm n hn => hN m hm n hn t (abs_le.mp (le_refl |t|))⟩

def airyPhaseLimit (t : ℝ) : ℝ × ℝ :=
  Classical.choose (airyLaguerrePhase_tendsto_exists t)

theorem tendsto_airyPhaseLimit (t : ℝ) :
    Tendsto (fun n => airyLaguerrePhase n t) atTop (𝓝 (airyPhaseLimit t)) :=
  Classical.choose_spec (airyLaguerrePhase_tendsto_exists t)

private theorem tendstoUniformlyOn_airyPhaseLimit (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn airyLaguerrePhase airyPhaseLimit atTop (Set.Icc (-R) R) :=
  (airyLaguerrePhase_uniformCauchy R hR).tendstoUniformlyOn_of_tendsto fun t _ =>
    tendsto_airyPhaseLimit t

private theorem tendstoUniformlyOn_airyPhaseLimit_derivative (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun n t => airyLinearField (laguerreAiryPotential n t) (airyLaguerrePhase n t))
      (fun t => airyLinearField t (airyPhaseLimit t)) atTop (Set.Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let K := R+1
  let M := 2*Real.exp (K*R)
  let η := min 1 (ε/(2*(K+M)))
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hM : 0 < M := by dsimp [M]; positivity
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η ≤ ε/(2*(K+M)) := min_le_right _ _
  filter_upwards [laguerreAiryPotential_uniform hR hη,
    Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_airyPhaseLimit R hR) η hη]
    with n hpot hphase t ht
  have hb (x : ℝ) (hx : |x| ≤ R) : 0 < laguerreTurningPoint n+laguerreAiryScale n*x ∧
      |laguerreAiryPotential n x| ≤ K := by
    refine ⟨(hpot x hx).1, ?_⟩
    have h : |laguerreAiryPotential n x-x| < η := (hpot x hx).2
    have hh := abs_add_le (laguerreAiryPotential n x-x) x
    rw [sub_add_cancel] at hh
    dsimp [K]
    linarith
  have ht' : |t| ≤ R := abs_le.mpr ht
  have hn : ‖airyLaguerrePhase n t‖ ≤ M := by
    by_cases h : 0 ≤ t
    · simpa only [one_mul] using
        airyLaguerrePhase_norm_le hK (σ := 1) abs_one n hb t ⟨h,ht.2⟩
    · have hs : -t ∈ Set.Icc 0 R := ⟨by linarith,by linarith [ht.1]⟩
      simpa only [neg_mul,one_mul,neg_neg] using
        airyLaguerrePhase_norm_le hK (σ := -1) (by norm_num) n hb (-t) hs
  have htK : |t| ≤ K := ht'.trans (by dsimp [K]; linarith)
  have hd := hphase t ht
  rw [dist_eq_norm] at hd ⊢
  have hnE : |t-laguerreAiryPotential n t| < η := by
    rw [abs_sub_comm]
    exact (hpot t ht').2
  have hf := norm_airyLinearField_sub_le t (laguerreAiryPotential n t)
    (airyPhaseLimit t) (airyLaguerrePhase n t)
  have hnorm := norm_airyLinearField_le hK htK (airyPhaseLimit t-airyLaguerrePhase n t)
  apply hf.trans_lt
  have hη' := (le_div_iff₀ (show 0 < 2*(K+M) by positivity)).mp hηε
  nlinarith only [hη', hε, hnorm,
    mul_lt_mul_of_pos_left hd hK0,
    mul_le_mul hnE.le hn (norm_nonneg _) hη.le]

private theorem airyPhaseLimit_hasDerivAt (t : ℝ) :
    HasDerivAt airyPhaseLimit (airyLinearField t (airyPhaseLimit t)) t := by
  let R := |t|+1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have ht : t ∈ Set.Ioo (-R) R := by
    have h : |t| < R := lt_add_one _
    exact abs_lt.mp h
  have hu := (tendstoUniformlyOn_airyPhaseLimit_derivative R hR).mono Ioo_subset_Icc_self
  refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hu ?_ (fun x _ => tendsto_airyPhaseLimit x) ht
  filter_upwards [laguerreAiryPotential_uniform hR zero_lt_one] with n hn x hx
  exact airyLaguerrePhase_hasDerivAt n (hn x (abs_le.mpr ⟨hx.1.le,hx.2.le⟩)).1

/-- The real Airy solution normalized to have value one at zero, constructed
from the recessive Laguerre branches in turning-point coordinates. -/
def normalizedAirySolution (t : ℝ) : ℝ := (airyPhaseLimit t).1

private theorem normalizedAirySolution_hasDerivAt (t : ℝ) :
    HasDerivAt normalizedAirySolution (airyPhaseLimit t).2 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (airyPhaseLimit_hasDerivAt t)

theorem normalizedAirySolution_ode (t : ℝ) :
    deriv (deriv normalizedAirySolution) t = t*normalizedAirySolution t := by
  have hd : deriv normalizedAirySolution = fun x => (airyPhaseLimit x).2 :=
    funext fun x => (normalizedAirySolution_hasDerivAt x).deriv
  have he := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (airyPhaseLimit_hasDerivAt t)
  rw [hd]
  exact he.deriv

theorem normalizedAirySolution_deriv_differentiable :
    Differentiable ℝ (deriv normalizedAirySolution) := by
  have hd : deriv normalizedAirySolution = fun x => (airyPhaseLimit x).2 :=
    funext fun x => (normalizedAirySolution_hasDerivAt x).deriv
  rw [hd]
  intro t
  exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (airyPhaseLimit_hasDerivAt t)).differentiableAt

theorem tendsto_normalizedAirySolution (t : ℝ) :
    Tendsto (fun n => normalizedLaguerreAiryWave n t) atTop (𝓝 (normalizedAirySolution t)) :=
  by
    change Tendsto (fun n => (airyLaguerrePhase n t).1) atTop (𝓝 (airyPhaseLimit t).1)
    exact continuous_fst.tendsto _ |>.comp (tendsto_airyPhaseLimit t)

/-- The normalized gauged Laguerre waves converge to the normalized Airy solution
uniformly on every compact interval. -/
theorem tendstoUniformlyOn_normalizedAirySolution (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn normalizedLaguerreAiryWave normalizedAirySolution atTop (Set.Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_airyPhaseLimit R hR) ε hε]
    with n hn t ht
  have h := hn t ht
  rw [Prod.dist_eq] at h
  exact (le_max_left _ _).trans_lt h

theorem normalizedAirySolution_zero : normalizedAirySolution 0 = 1 := by
  apply tendsto_nhds_unique (tendsto_normalizedAirySolution 0)
  simpa only [normalizedLaguerreAiryWave_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))

theorem normalizedAirySolution_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ normalizedAirySolution t :=
  ge_of_tendsto (tendsto_normalizedAirySolution t)
    (Eventually.of_forall fun n => (normalizedLaguerreAiryWave_pos n ht).le)

theorem normalizedAirySolution_antitone :
    AntitoneOn normalizedAirySolution (Set.Ici 0) := by
  intro t ht s hs hts
  apply le_of_tendsto_of_tendsto' (tendsto_normalizedAirySolution s)
    (tendsto_normalizedAirySolution t)
  exact fun n => normalizedLaguerreAiryWave_antitone n ht hs hts

private theorem airy_eq_zero_of_initial {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hfd : Differentiable ℝ (deriv f)) (hode : ∀ t, deriv (deriv f) t = t*f t)
    {a : ℝ} (ha : f a = 0) (had : deriv f a = 0) : f = 0 := by
  funext t
  obtain ⟨σ, R, hσ, hR, he⟩ : ∃ σ R : ℝ, |σ| = 1 ∧ 0 ≤ R ∧ a+σ*R=t := by
    by_cases h : a ≤ t
    · exact ⟨1, t-a, abs_one, sub_nonneg.mpr h, by ring⟩
    · exact ⟨-1, a-t, by norm_num, sub_nonneg.mpr (le_of_not_ge h), by ring⟩
  let x (s : ℝ) := a+σ*s
  let w (s : ℝ) := (f (x s), deriv f (x s))
  let K := |a|+R+1
  have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg a]
  have hW : Continuous w := (hf.continuous.prodMk hfd.continuous).comp (by fun_prop)
  have h0 : w 0 = 0 := by simp [w,x,ha,had]
  have hD (s : ℝ) : HasDerivAt w (σ • airyLinearField (x s) (w s)) s := by
    have hx : HasDerivAt x σ s := by
      simpa only [x,id_eq,mul_one] using (((hasDerivAt_id s).const_mul σ).const_add a)
    have h := ((hf (x s)).hasDerivAt).prodMk ((hfd (x s)).hasDerivAt)
    rw [hode] at h
    exact h.scomp s hx
  have hBd (s : ℝ) (hs : s ∈ Set.Ico 0 R) :
      ‖σ • airyLinearField (x s) (w s)‖ ≤ K*‖w s‖ := by
    rw [norm_smul, Real.norm_eq_abs σ, hσ, one_mul]
    apply norm_airyLinearField_le hK
    have h := abs_add_le a (σ*s)
    rw [abs_mul,hσ,one_mul,abs_of_nonneg hs.1] at h
    dsimp [K,x]
    linarith [hs.2]
  have h := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hW.continuousOn (fun s _ => (hD s).hasDerivWithinAt) h0 hBd R ⟨hR,le_rfl⟩
  have hz := congrArg Prod.fst h
  change f (a+σ*R) = 0 at hz
  rw [he] at hz
  exact hz

theorem normalizedAirySolution_differentiable : Differentiable ℝ normalizedAirySolution :=
  fun t => (normalizedAirySolution_hasDerivAt t).differentiableAt

theorem normalizedAirySolution_pos {t : ℝ} (ht : 0 ≤ t) : 0 < normalizedAirySolution t := by
  by_contra! hp
  have hz : normalizedAirySolution t = 0 :=
    le_antisymm hp (normalizedAirySolution_nonneg ht)
  have he : normalizedAirySolution =ᶠ[𝓝 (t+1)] (fun _ => (0:ℝ)) := by
    filter_upwards [lt_mem_nhds (lt_add_one t)] with s hs
    exact le_antisymm (hz ▸ normalizedAirySolution_antitone ht (ht.trans hs.le) hs.le)
      (normalizedAirySolution_nonneg (ht.trans hs.le))
  have h0 : normalizedAirySolution (t+1) = 0 := he.eq_of_nhds
  have hd : deriv normalizedAirySolution (t+1) = 0 := by rw [he.deriv_eq, deriv_const]
  have hconst := airy_eq_zero_of_initial normalizedAirySolution_differentiable
    normalizedAirySolution_deriv_differentiable normalizedAirySolution_ode h0 hd
  have ho := congrFun hconst 0
  rw [normalizedAirySolution_zero] at ho
  norm_num at ho

theorem normalizedAirySolution_deriv_nonpos {t : ℝ} (ht : 0 ≤ t) :
    deriv normalizedAirySolution t ≤ 0 := by
  rw [(normalizedAirySolution_hasDerivAt t).deriv]
  have hlim : Tendsto (fun n => (airyLaguerrePhase n t).2) atTop (𝓝 (airyPhaseLimit t).2) :=
    continuous_snd.tendsto _ |>.comp (tendsto_airyPhaseLimit t)
  exact le_of_tendsto hlim (Eventually.of_forall fun n => normalizedLaguerreAiryWave_deriv_nonpos n ht)

theorem normalizedAirySolution_tendsto_zero :
    Tendsto normalizedAirySolution atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hx : ∃ t ≥ (0:ℝ), normalizedAirySolution t < ε := by
    by_contra! hn
    let b := 1+(1-deriv normalizedAirySolution 1)/ε
    have hb : 1 < b := by
      have h : deriv normalizedAirySolution 1 ≤ 0 := normalizedAirySolution_deriv_nonpos zero_le_one
      exact lt_add_of_pos_right _ (div_pos (by linarith) hε)
    obtain ⟨c,hc,hcs⟩ := exists_deriv_eq_slope (deriv normalizedAirySolution) hb
      normalizedAirySolution_deriv_differentiable.continuous.continuousOn
      normalizedAirySolution_deriv_differentiable.differentiableOn
    have hc' : 1 ≤ c := hc.1.le
    have hfc := hn c (zero_le_one.trans hc')
    have hprod : ε ≤ c*normalizedAirySolution c := by
      exact hfc.trans (le_mul_of_one_le_left
        (normalizedAirySolution_nonneg (zero_le_one.trans hc')) hc')
    rw [← normalizedAirySolution_ode, hcs] at hprod
    have hineq := (le_div_iff₀ (sub_pos.mpr hb)).mp hprod
    have hb' : ε * (b-1) = 1-deriv normalizedAirySolution 1 := by
      dsimp [b]
      field_simp
      ring
    rw [hb'] at hineq
    have hbd := normalizedAirySolution_deriv_nonpos (zero_le_one.trans hb.le)
    linarith
  obtain ⟨t,ht,ht'⟩ := hx
  filter_upwards [eventually_ge_atTop t] with s hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (normalizedAirySolution_nonneg (ht.trans hs))]
  exact (normalizedAirySolution_antitone ht (ht.trans hs) hs).trans_lt ht'

theorem normalizedAirySolution_deriv_tendsto_zero :
    Tendsto (deriv normalizedAirySolution) atTop (𝓝 0) := by
  let f := normalizedAirySolution
  have hf := normalizedAirySolution_differentiable
  have hfd := normalizedAirySolution_deriv_differentiable
  have hFlim := normalizedAirySolution_tendsto_zero
  have hstep : Tendsto (fun t : ℝ => t-1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1:ℝ) tendsto_id
  have hlow := hFlim.sub (hFlim.comp hstep)
  rw [sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    obtain ⟨z,hz,hzs⟩ := exists_deriv_eq_slope f (show t-1 < t by linarith)
      hf.continuous.continuousOn hf.differentiableOn
    have hmono : MonotoneOn (deriv f) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) hfd.continuous.continuousOn hfd.differentiableOn
      intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      change 0 ≤ deriv (deriv normalizedAirySolution) x
      rw [normalizedAirySolution_ode]
      exact mul_nonneg hx' (normalizedAirySolution_nonneg hx')
    have h := hmono ((sub_nonneg.mpr ht).trans hz.1.le) (zero_le_one.trans ht) hz.2.le
    rw [hzs, show t-(t-1)=1 by ring, div_one] at h
    exact h
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact normalizedAirySolution_deriv_nonpos ht

/-- Uniqueness of the normalized recessive Airy solution with both function
and derivative decaying at positive infinity. This characterizes Ai up to its
value at zero, so it has the conventional Ai zeros. -/
theorem eq_normalizedAirySolution_of_recessive {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hgd : Differentiable ℝ (deriv g))
    (hode : ∀ t, deriv (deriv g) t = t*g t) (h0 : g 0 = 1)
    (hlim : Tendsto g atTop (𝓝 0)) (hlimd : Tendsto (deriv g) atTop (𝓝 0)) :
    g = normalizedAirySolution := by
  let f := normalizedAirySolution
  have hf := normalizedAirySolution_differentiable
  have hfd := normalizedAirySolution_deriv_differentiable
  have hFlim := normalizedAirySolution_tendsto_zero
  have hFld := normalizedAirySolution_deriv_tendsto_zero
  let W (t : ℝ) := deriv g t * f t - g t * deriv f t
  have hd (t : ℝ) : HasDerivAt W 0 t := by
    apply (((hgd t).hasDerivAt.fun_mul (hf t).hasDerivAt).fun_sub
      ((hg t).hasDerivAt.fun_mul (hfd t).hasDerivAt)).congr_deriv
    rw [hode, show deriv (deriv f) t = t*f t from normalizedAirySolution_ode t]
    ring
  have hw : W = fun _ => W 0 := by
    funext t
    exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv) t 0
  have hWd : Tendsto W atTop (𝓝 0) := by
    have h := (hlimd.mul hFlim).sub (hlim.mul hFld)
    simpa only [mul_zero,sub_zero] using h
  have hw0 : W 0 = 0 := tendsto_nhds_unique
    (show Tendsto W atTop (𝓝 (W 0)) by rw [hw]; exact tendsto_const_nhds) hWd
  have hs : deriv g 0 = deriv f 0 := by
    dsimp only [W] at hw0
    rw [h0, show f 0=1 from normalizedAirySolution_zero, mul_one, one_mul,
      sub_eq_zero] at hw0
    exact hw0
  have hsub : deriv (g-f) = deriv g - deriv f := by
    funext t
    exact deriv_sub (hg t) (hf t)
  have hsol (t : ℝ) : deriv (deriv (g-f)) t = t*(g-f) t := by
    rw [hsub, deriv_sub (hgd t) (hfd t), hode,
      show deriv (deriv f) t = t*f t from normalizedAirySolution_ode t]
    simp only [Pi.sub_apply]
    ring
  have he := airy_eq_zero_of_initial (hg.sub hf) (by rw [hsub]; exact hgd.sub hfd) hsol
    (a := 0) (by change g 0-normalizedAirySolution 0=0; rw [h0,normalizedAirySolution_zero,sub_self])
    (by rw [hsub,Pi.sub_apply,hs,sub_self])
  exact sub_eq_zero.mp he

private theorem normalizedAirySolution_exists_negative_zero :
    ∃ t < (0:ℝ), normalizedAirySolution t = 0 := by
  let f := normalizedAirySolution
  have hf := normalizedAirySolution_differentiable
  have hfd := normalizedAirySolution_deriv_differentiable
  have h0 : f 0 = 1 := normalizedAirySolution_zero
  by_contra! hn
  have hpos (t : ℝ) (ht : t ≤ 0) : 0 < f t := by
    by_contra! h
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc ht hf.continuous.continuousOn
      (show (0:ℝ) ∈ Set.Icc (f t) (f 0) from ⟨h,by rw [h0]; norm_num⟩)
    have hz0 : z < 0 := lt_of_le_of_ne hz.2 (by
      rintro rfl
      rw [normalizedAirySolution_zero] at hz'
      norm_num at hz')
    exact hn z hz0 hz'
  have hmono : AntitoneOn (deriv f) (Set.Iic 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic _) hfd.continuous.continuousOn hfd.differentiableOn
    intro t ht
    have ht' : t ≤ 0 := interior_subset ht
    change deriv (deriv normalizedAirySolution) t ≤ 0
    rw [normalizedAirySolution_ode]
    exact mul_nonpos_of_nonpos_of_nonneg ht' (hpos t ht').le
  have hv (a : ℝ) (ha : a ≤ 0) : deriv f a ≤ 0 := by
    by_contra! h
    let b := a-(f a+1)/deriv f a
    have hab : b < a := sub_lt_self _ (div_pos (by linarith [hpos a ha]) h)
    obtain ⟨c,hc,hcs⟩ := exists_deriv_eq_slope f hab hf.continuous.continuousOn hf.differentiableOn
    have hp := hmono (hc.2.le.trans ha) ha hc.2.le
    rw [hcs] at hp
    have hh := (le_div_iff₀ (sub_pos.mpr hab)).mp hp
    have he : deriv f a*(a-b) = f a+1 := by
      dsimp [b]
      field_simp
      ring
    rw [he] at hh
    linarith [hpos b (hab.le.trans ha)]
  have hA : AntitoneOn f (Set.Iic 0) :=
    antitoneOn_of_deriv_nonpos (convex_Iic _) hf.continuous.continuousOn hf.differentiableOn
      (fun t ht => hv t (interior_subset ht))
  let b := -1-(1-deriv f (-1))
  have hb : b < -1 := by
    have h := hv (-1) (by norm_num)
    dsimp [b]
    linarith
  obtain ⟨c,hc,hcs⟩ := exists_deriv_eq_slope (deriv f) hb
    hfd.continuous.continuousOn hfd.differentiableOn
  have hc' : c ≤ 0 := hc.2.le.trans (by norm_num)
  have hle : 1 ≤ f c := h0 ▸ hA hc' (show (0:ℝ) ∈ Set.Iic 0 from Set.mem_Iic.mpr (le_refl _)) hc'
  have hbnd : deriv (deriv f) c ≤ -1 := by
    change deriv (deriv normalizedAirySolution) c ≤ -1
    rw [normalizedAirySolution_ode]
    exact (mul_le_mul_of_nonpos_left hle hc').trans (by simpa only [mul_one] using hc.2.le)
  rw [hcs] at hbnd
  have hh := (div_le_iff₀ (sub_pos.mpr hb)).mp hbnd
  have hneg := hv b (hb.le.trans (by norm_num))
  dsimp [b] at hh
  linarith

private theorem normalizedAirySolution_exists_greatest_zero :
    ∃ t : ℝ, IsGreatest {x : ℝ | normalizedAirySolution x = 0} t := by
  obtain ⟨z,hz,hz'⟩ := normalizedAirySolution_exists_negative_zero
  let roots := (Set.Icc z 0) ∩ (normalizedAirySolution ⁻¹' {0})
  have hcomp : IsCompact roots := isCompact_Icc.inter_right
    (isClosed_singleton.preimage normalizedAirySolution_differentiable.continuous)
  have hnonempty : roots.Nonempty := ⟨z, ⟨le_rfl,hz.le⟩, hz'⟩
  obtain ⟨r,hr⟩ := hcomp.exists_isGreatest hnonempty
  refine ⟨r,hr.1.2,fun t ht => ?_⟩
  by_cases h : t ≤ z
  · exact h.trans hr.1.1.1
  · have hneg : t < 0 := by
      by_contra! hn
      exact (normalizedAirySolution_pos hn).ne' ht
    exact hr.2 ⟨⟨le_of_not_ge h,hneg.le⟩,ht⟩

/-- The largest negative zero of the normalized recessive Airy solution. -/
def firstAiryAiZero : ℝ := Classical.choose normalizedAirySolution_exists_greatest_zero

theorem firstAiryAiZero_isGreatest :
    IsGreatest {x : ℝ | normalizedAirySolution x = 0} firstAiryAiZero :=
  Classical.choose_spec normalizedAirySolution_exists_greatest_zero

theorem firstAiryAiZero_neg : firstAiryAiZero < 0 := by
  by_contra! h
  exact (normalizedAirySolution_pos h).ne' firstAiryAiZero_isGreatest.1

private theorem normalizedAirySolution_pos_of_firstAiryAiZero_lt
    {t : ℝ} (ht : firstAiryAiZero < t) : 0 < normalizedAirySolution t := by
  by_cases hz : 0 ≤ t
  · exact normalizedAirySolution_pos hz
  · by_contra! h
    obtain ⟨z,hz',he⟩ := intermediate_value_Icc (le_of_not_ge hz)
      normalizedAirySolution_differentiable.continuous.continuousOn
      (show (0:ℝ) ∈ Set.Icc (normalizedAirySolution t) (normalizedAirySolution 0) from
        ⟨h,by rw [normalizedAirySolution_zero]; norm_num⟩)
    exact (not_lt_of_ge (firstAiryAiZero_isGreatest.2 he)) (ht.trans_le hz'.1)

theorem firstAiryAiZero_deriv_pos : 0 < deriv normalizedAirySolution firstAiryAiZero := by
  have hne : deriv normalizedAirySolution firstAiryAiZero ≠ 0 := by
    intro h
    have he := airy_eq_zero_of_initial normalizedAirySolution_differentiable
      normalizedAirySolution_deriv_differentiable normalizedAirySolution_ode
      firstAiryAiZero_isGreatest.1 h
    have h₀ := congrFun he 0
    rw [normalizedAirySolution_zero] at h₀
    norm_num at h₀
  apply lt_of_le_of_ne _ hne.symm
  have h := (normalizedAirySolution_differentiable firstAiryAiZero).hasDerivAt.tendsto_slope_zero_right
  apply ge_of_tendsto h
  filter_upwards [@self_mem_nhdsWithin ℝ _ 0 (Set.Ioi 0)] with t ht
  have ht' : 0 < t := ht
  rw [firstAiryAiZero_isGreatest.1,sub_zero,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht'.le)
    (normalizedAirySolution_pos_of_firstAiryAiZero_lt (lt_add_of_pos_right _ ht')).le

private theorem exists_negative_value_left_of_firstAiryAiZero {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Set.Ioo (firstAiryAiZero-ε) firstAiryAiZero, normalizedAirySolution r < 0 := by
  have h := (normalizedAirySolution_differentiable firstAiryAiZero).hasDerivAt.tendsto_slope_zero_left
  have h₁ := h.eventually (lt_mem_nhds firstAiryAiZero_deriv_pos)
  have h₂ : ∀ᶠ t in 𝓝[<] (0:ℝ), -ε < t :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (neg_lt_zero.mpr hε))
  obtain ⟨t,ht,htl,htr⟩ := (h₁.and (h₂.and (@self_mem_nhdsWithin ℝ _ 0 (Set.Iio 0)))).exists
  have htr' : t < 0 := htr
  have hval : normalizedAirySolution (firstAiryAiZero+t) < 0 := by
    rw [firstAiryAiZero_isGreatest.1,sub_zero,smul_eq_mul] at ht
    exact neg_of_mul_pos_right ht (inv_nonpos.mpr htr'.le)
  exact ⟨firstAiryAiZero+t,⟨by linarith,by linarith⟩,hval⟩

theorem normalizedLaguerreAiryWave_eq_zero_iff (n : ℕ) {t : ℝ}
    (hp : 0 < laguerreTurningPoint n+laguerreAiryScale n*t) :
    normalizedLaguerreAiryWave n t = 0 ↔
      (laguerrePolyOne n).IsRoot (laguerreTurningPoint n+laguerreAiryScale n*t) := by
  have h0 := (laguerreAiryWave_pos n (t := 0) le_rfl).ne'
  have hm : (-1 : ℝ)^n ≠ 0 := by positivity
  simp only [normalizedLaguerreAiryWave, div_eq_zero_iff, h0, or_false]
  simp [laguerreAiryWave, laguerreGauge, signedLaguerre, IsRoot, hp.ne', hm, Real.exp_ne_zero]

/-- The largest parameter-one Laguerre root converges, in turning-point coordinates,
to the largest negative zero of the normalized recessive Airy solution. -/
theorem tendsto_largestLaguerreZero_airy :
    Tendsto (fun n : ℕ => (largestLaguerreZero n-laguerreTurningPoint n)/laguerreAiryScale n)
      atTop (𝓝 firstAiryAiZero) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let a := firstAiryAiZero
  have ha : a < 0 := firstAiryAiZero_neg
  obtain ⟨r,hr,hrv⟩ := exists_negative_value_left_of_firstAiryAiZero hε
  let s := min (a+ε/2) (a/2)
  have hsa : a < s := lt_min (by linarith) (by linarith)
  have hs0 : s < 0 := (min_le_right _ _).trans_lt (by linarith)
  have hsε : s < a+ε := (min_le_left _ _).trans_lt (by linarith)
  have hrs : r ≤ s := hr.2.le.trans hsa.le
  let R := -r
  have hR : 0 ≤ R := by dsimp [R]; linarith [hr.2,ha]
  have hmem : Set.Icc r 0 ⊆ Set.Icc (-R) R := by
    intro t ht
    exact ⟨by simpa only [R,neg_neg] using ht.1, ht.2.trans hR⟩
  obtain ⟨v,hv,hmin⟩ := (isCompact_Icc (a := s) (b := (0:ℝ))).exists_isMinOn
    ⟨s,le_rfl,hs0.le⟩ normalizedAirySolution_differentiable.continuous.continuousOn
  have hvp : 0 < normalizedAirySolution v :=
    normalizedAirySolution_pos_of_firstAiryAiZero_lt (hsa.trans_le hv.1)
  let η := min (-normalizedAirySolution r) (normalizedAirySolution v)
  have hη : 0 < η := lt_min (neg_pos.mpr hrv) hvp
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_normalizedAirySolution R hR) η hη,
    laguerreAiryPotential_uniform hR zero_lt_one, eventually_gt_atTop (0:ℕ)]
    with n hun hdom hn
  have hnr : normalizedLaguerreAiryWave n r < 0 := by
    have h := hun r (hmem ⟨le_rfl,(hr.2.trans ha).le⟩)
    rw [Real.dist_eq] at h
    have hη' : η ≤ -normalizedAirySolution r := min_le_left _ _
    linarith [(abs_lt.mp h).1]
  have hnp (t : ℝ) (ht : t ∈ Set.Icc s 0) : 0 < normalizedLaguerreAiryWave n t := by
    have h := hun t (hmem ⟨hrs.trans ht.1,ht.2⟩)
    rw [Real.dist_eq] at h
    have hη' : η ≤ normalizedAirySolution v := min_le_right _ _
    have hx : normalizedAirySolution v ≤ normalizedAirySolution t := hmin ht
    linarith [(abs_lt.mp h).2]
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hrs
    (normalizedLaguerreAiryWave_differentiable n).continuous.continuousOn
    (show (0:ℝ) ∈ Set.Icc (normalizedLaguerreAiryWave n r) (normalizedLaguerreAiryWave n s)
      from ⟨hnr.le,(hnp s ⟨le_rfl,hs0.le⟩).le⟩)
  have hzdom := (hdom z (abs_le.mpr (hmem ⟨hz.1,hz.2.trans hs0.le⟩))).1
  have hzroot := (normalizedLaguerreAiryWave_eq_zero_iff n hzdom).mp hz'
  let τ := (largestLaguerreZero n-laguerreTurningPoint n)/laguerreAiryScale n
  have hδ := laguerreAiryScale_pos n
  have hzle : z ≤ τ := by
    apply (le_div_iff₀ hδ).2
    have h := (largestLaguerreZero_isGreatest n hn).2 hzroot
    change laguerreTurningPoint n+laguerreAiryScale n*z ≤ largestLaguerreZero n at h
    rw [mul_comm]
    linarith
  have hrootp : 0 < largestLaguerreZero n ∧ largestLaguerreZero n < laguerreTurningPoint n := by
    cases n with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | succ k =>
      refine ⟨(largestLaguerreZero_spec k).2.1, (largestLaguerreZero_spec k).2.2.1.trans ?_⟩
      unfold laguerreTurningPoint
      push_cast
      linarith
  have hτ0 : τ < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hrootp.2) hδ
  have hτeq : laguerreTurningPoint n+laguerreAiryScale n*τ = largestLaguerreZero n := by
    dsimp [τ]
    rw [mul_comm (laguerreAiryScale n), div_mul_cancel₀ _ hδ.ne']
    ring
  have hτle : τ ≤ s := by
    by_contra! h
    have hpos := hnp τ ⟨h.le,hτ0.le⟩
    have hdomτ : 0 < laguerreTurningPoint n+laguerreAiryScale n*τ := by rw [hτeq]; exact hrootp.1
    have hrt : (laguerrePolyOne n).IsRoot (laguerreTurningPoint n+laguerreAiryScale n*τ) := by
      rw [hτeq]
      exact (largestLaguerreZero_isGreatest n hn).1
    exact hpos.ne' ((normalizedLaguerreAiryWave_eq_zero_iff n hdomτ).2 hrt)
  change dist τ a < ε
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith [hr.1,hz.1],by linarith [hsε]⟩

/-- The Airy correction coefficient for the largest ordinary parameter-one Laguerre zero. -/
theorem tendsto_largestLaguerreZero_airy_coefficient :
    Tendsto (fun n : ℕ => (largestLaguerreZero n-4*(n:ℝ))/(n:ℝ)^(1/3 : ℝ))
      atTop (𝓝 ((16 : ℝ)^(1/3:ℝ)*firstAiryAiZero)) := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcast
  have hratio : Tendsto (fun n : ℕ => ((n:ℝ)+1)/n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add hinv
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change 1+(n:ℝ)⁻¹ = ((n:ℝ)+1)/n
    field_simp
  have hscaled : Tendsto (fun n : ℕ => laguerreAiryScale n/(n:ℝ)^(1/3:ℝ))
      atTop (𝓝 ((16:ℝ)^(1/3:ℝ))) := by
    have ht := hratio.const_mul (16:ℝ)
    rw [mul_one] at ht
    have h := ((Real.continuous_rpow_const (q := (1/3:ℝ))).tendsto _).comp ht
    apply h.congr
    intro n
    change ((16:ℝ)*(((n:ℝ)+1)/n))^(1/3:ℝ) = laguerreAiryScale n/(n:ℝ)^(1/3:ℝ)
    rw [← mul_div_assoc, Real.div_rpow (by positivity) (Nat.cast_nonneg _)]
    rfl
  have hsmall : Tendsto (fun n : ℕ => (4:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (show 0<(1/3:ℝ) by norm_num)).comp hcast)).const_mul (4:ℝ)
    simpa only [Function.comp_apply, mul_zero, div_eq_mul_inv] using h
  have ht := (tendsto_largestLaguerreZero_airy.mul hscaled).add hsmall
  rw [add_zero,mul_comm firstAiryAiZero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := laguerreAiryScale_pos n
  have hh : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hn' _
  change (largestLaguerreZero n-laguerreTurningPoint n)/laguerreAiryScale n*
      (laguerreAiryScale n/(n:ℝ)^(1/3:ℝ))+4/(n:ℝ)^(1/3:ℝ) =
    (largestLaguerreZero n-4*(n:ℝ))/(n:ℝ)^(1/3:ℝ)
  field_simp
  unfold laguerreTurningPoint
  ring

end ResetSpan.HardEdge
