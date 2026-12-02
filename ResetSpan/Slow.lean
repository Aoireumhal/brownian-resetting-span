import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace ResetSpan

private theorem slow_exp (q : ℝ) (hq : 1≤q) :
    1+1.4*q^2 ≤ 0.97*Real.exp q := by
  let h := q-1
  have hp : 0≤h := sub_nonneg.mpr hq
  have ht := Real.sum_le_exp_of_nonneg hp 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at ht
  have hpoly : 1+1.4*(1+h)^2 ≤ 0.97*(2.7*(1+h+h^2/2+h^3/6)) := by
    by_cases hs : h≤1/2
    · have h2 := sq_nonneg h
      have h3 := pow_nonneg hp 3
      nlinarith only [hs,mul_nonneg (sub_nonneg.mpr hs) hp,h3]
    · have hh : 0 ≤ h-1/2 := by linarith
      nlinarith only [hh,sq_nonneg (h-1/2),pow_nonneg hh 3]
  have he : (2.7:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hq' : q=1+h := by dsimp [h]; ring
  rw [hq',Real.exp_add]
  apply hpoly.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul he _ (by positivity) (Real.exp_pos 1).le
  linarith

/-- The lower C face is strictly negative across the whole slow search interval. -/
theorem slow_lower_face {p v q : ℝ} (hp : p≤1) (hv : v≤0.001) (hql : 1≤q) (hqh : q≤3) :
    (1+1.4*q^2)*(p*Real.exp (-q)+v)<1 := by
  have h := slow_exp q hql
  have ht : (1+1.4*q^2)*Real.exp (-q) ≤ 0.97 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    exact h
  have hu : q^2≤9 := by nlinarith [mul_nonneg (sub_nonneg.mpr hqh) (by linarith : 0≤3+q)]
  have hV : (1+1.4*q^2)*v≤(1+1.4*9)*0.001 :=
    (mul_le_mul_of_nonneg_left hv (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith) (by norm_num))
  have hP := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-q)).le
  nlinarith only [ht,hV,mul_le_mul_of_nonneg_left hP (by positivity : 0≤1+1.4*q^2)]

/-- The upper C face is positive already at q=3/2. -/
theorem slow_upper_face {p v : ℝ} (hp : 0.995≤p) (hv : 0≤v) :
    1 < (1+1.6*(3/2:ℝ)^2)*(p*Real.exp (-(3/2:ℝ))+v) := by
  have he : Real.exp 1 < (2.72:ℝ) := by linarith [Real.exp_one_lt_d9]
  have e3 : Real.exp 3=(Real.exp 1)^3 := by rw [← Real.exp_nat_mul]; norm_num
  have es : Real.exp (3/2)^2 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hp3 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide : 3≠0)
  have hbound : Real.exp (3/2)<4.5 := by nlinarith [e3,es,Real.exp_pos (3/2)]
  have he' : 1 < 4.6*(p*Real.exp (-(3/2:ℝ))) := by
    rw [Real.exp_neg,← div_eq_mul_inv,← mul_div_assoc,lt_div_iff₀ (Real.exp_pos _)]
    linarith
  nlinarith

theorem slow_endpoints {p C v : ℝ} (hp : 0≤p) (hp' : p≤1) (hc : 0≤C) (hc' : C≤1.6)
    (hv : 0≤v) (hv' : v≤0.001) :
    (1+C)*(p*Real.exp (-1)+v)<1 ∧ (1+C*3^2)*(p*Real.exp (-3)+v)<1 := by
  have he : (2.7:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have e3 : Real.exp 3=(Real.exp 1)^3 := by rw [← Real.exp_nat_mul]; norm_num
  have he3 : (19:ℝ)<Real.exp 3 := by
    have h := pow_lt_pow_left₀ he (by norm_num : (0:ℝ)≤2.7) (by decide : 3≠0)
    rw [e3]; linarith
  have hneg (q d : ℝ) (hd : 0<d) (hh : d < Real.exp q) :
      p*Real.exp (-q)+v ≤ 1/d+0.001 := by
    apply add_le_add _ hv'
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right hp' (Real.exp_pos _).le).trans (one_div_le_one_div_of_le hd hh.le)
  constructor
  · have hh := mul_le_mul (by linarith : 1+C≤2.6) (hneg 1 2.7 (by norm_num) he)
      (add_nonneg (mul_nonneg hp (Real.exp_pos _).le) hv) (by norm_num)
    linarith
  · have hh := mul_le_mul (by linarith : 1+C*3^2≤15.4) (hneg 3 19 (by norm_num) he3)
      (add_nonneg (mul_nonneg hp (Real.exp_pos _).le) hv) (by norm_num)
    linarith
end ResetSpan
