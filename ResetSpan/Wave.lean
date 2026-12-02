import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
noncomputable section
open MeasureTheory Set
namespace ResetSpan.Quadrature

/-- Here τ=ε/√C; the physical target kernel divided by y tends to 1/C. -/
def wave (C τ y : ℝ) := Real.sin (τ*y)/(C*τ)

theorem wave_abs_le {C τ y : ℝ} (hc : 1≤C) (ht : 0<τ) (hy : 0≤y) :
    |wave C τ y|≤y := by
  have h := Real.abs_sin_le_abs (x := τ*y)
  rw [abs_of_nonneg (mul_nonneg ht.le hy)] at h
  rw [wave,abs_div,abs_of_pos (by positivity : 0<C*τ),div_le_iff₀ (by positivity)]
  nlinarith only [h,mul_le_mul_of_nonneg_right hc (mul_nonneg ht.le hy)]

theorem wave_comparison {C τ y : ℝ} (hc : 1.4≤C) (hc' : C≤1.6) (ht : 0<τ) (hy : 0≤y)
    (hsmall : τ*y≤1/8) : 0.6*y≤wave C τ y ∧ wave C τ y≤0.72*y := by
  have hu := mul_nonneg ht.le hy
  have hcu : (τ*y)^3≤(1/8:ℝ)^2*(τ*y) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hsmall 2) hu
  have hl := Real.sin_ge_sub_cube hu
  have hh := (le_abs_self _).trans (Real.abs_sin_le_abs (x := τ*y))
  rw [abs_of_nonneg hu] at hh
  have hct : 0<C*τ := mul_pos (by linarith) ht
  rw [wave,le_div_iff₀ hct,div_le_iff₀ hct]
  constructor
  · nlinarith only [hu,hl,hcu,mul_le_mul_of_nonneg_right hc' hu]
  · nlinarith only [hu,hh,mul_le_mul_of_nonneg_right hc hu]

theorem exp_tail_one {y : ℝ} (hy : 0≤y) :
    y*Real.exp (-(3/4)*y) ≤ 4*Real.exp (-(1/2)*y) := by
  have h := Real.add_one_le_exp (y/4)
  have hh := mul_le_mul_of_nonneg_right (by linarith : y≤4*Real.exp (y/4)) (Real.exp_pos (-(3/4)*y)).le
  rwa [mul_assoc,← Real.exp_add,show y/4+-(3/4)*y=-(1/2)*y by ring] at hh

theorem exp_tail_two {y : ℝ} (hy : 0≤y) :
    y^2*Real.exp (-(3/4)*y) ≤ 32*Real.exp (-(1/2)*y) := by
  have h := Real.pow_div_factorial_le_exp (x := y/4) (show 0≤y/4 by positivity) 2
  norm_num at h
  have hh := mul_le_mul_of_nonneg_right (by nlinarith : y^2≤32*Real.exp (y/4)) (Real.exp_pos (-(3/4)*y)).le
  rwa [mul_assoc,← Real.exp_add,show y/4+-(3/4)*y=-(1/2)*y by ring] at hh

theorem tail_budget {L b : ℝ} (hL : 200≤L) (hb : L≤b) :
    (∫ y in Ioi L, 4*Real.exp (-(1/2)*y)) + b^2*Real.exp (-(3/4)*b) ≤ 0.01 := by
  have hi := integral_exp_mul_Ioi (a := -(1/2:ℝ)) (by norm_num) L
  rw [integral_const_mul,hi]
  have h100 : 4000 ≤ Real.exp 100 := by
    have h := Real.pow_div_factorial_le_exp (x := 100) (show (0:ℝ)≤100 by norm_num) 2
    norm_num at h
    linarith
  have he : Real.exp (-100)≤1/4000 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h100
  have h1 : Real.exp (-(1/2)*L)≤Real.exp (-100) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(1/2)*b)≤Real.exp (-100) := Real.exp_le_exp.mpr (by linarith)
  have h3 := exp_tail_two (show 0≤b by linarith)
  linarith
end ResetSpan.Quadrature
