import ResetSpan.SincMoment
import ResetSpan.SharpConstructionMass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Algebra.Order.Floor.Semiring

/-! The positivity of successive signed moments bounds the contact frequency. -/

noncomputable section
open Polynomial Set MeasureTheory

namespace ResetSpan

private theorem angle_bound_of_positive_sines {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ ≤ Real.pi) (h : ∀ j < n, 0 < Real.sin ((j+1 : ℕ) * θ)) :
    (n : ℝ) * θ < Real.pi := by
  by_contra! hn
  let m : ℕ := ⌈Real.pi / θ⌉₊
  have hm1 : 1 ≤ m := Nat.one_le_ceil_iff.mpr (div_pos Real.pi_pos hθ)
  have hm2 : m ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ hθ).mpr hn)
  have hpi : Real.pi ≤ (m : ℝ) * θ := (div_le_iff₀ hθ).mp (Nat.le_ceil _)
  have hpi' : (m : ℝ) * θ < Real.pi + θ := by
    have hm := (lt_div_iff₀ hθ).2 (show (m : ℝ) * θ < (Real.pi + θ) from
      by
        have ht : (m : ℝ) < Real.pi / θ + 1 := Nat.ceil_lt_add_one (by positivity)
        have he := mul_lt_mul_of_pos_right ht hθ
        rwa [add_mul, div_mul_cancel₀ _ hθ.ne', one_mul] at he)
    exact (lt_div_iff₀ hθ).mp hm
  have hm3 : m - 1 < n := by omega
  have hv := h (m-1) hm3
  rw [show m-1+1 = m by omega] at hv
  rw [show (m : ℝ)*θ = ((m : ℝ)*θ - Real.pi) + Real.pi by ring, Real.sin_add_pi] at hv
  have hsin := Real.sin_nonneg_of_mem_Icc (show (m : ℝ)*θ - Real.pi ∈
    Set.Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
  linarith

private theorem inverse_polar (ν : ℝ) :
    ((1 : ℂ) - (ν : ℂ) * Complex.I)⁻¹ =
      (Real.cos (Real.arctan ν) : ℂ) * Complex.exp ((Real.arctan ν : ℂ) * Complex.I) := by
  let θ := Real.arctan ν
  have hsin : Real.sin θ = ν * Real.cos θ := by
    dsimp [θ]
    rw [Real.sin_arctan, Real.cos_arctan]
    ring
  have hpyth := Real.sin_sq_add_cos_sq θ
  apply inv_eq_of_mul_eq_one_right
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re]
    change (Real.cos θ * Real.cos θ) + ν * (Real.cos θ * Real.sin θ) = 1
    linear_combination hpyth - (Real.sin θ) * hsin
  · simp [Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re]
    change (Real.cos θ * Real.sin θ) + -(ν * (Real.cos θ * Real.cos θ)) = 0
    linear_combination (Real.cos θ) * hsin

private theorem inverse_polar_im_pow (ν : ℝ) (n : ℕ) :
    (((1 : ℂ) - (ν : ℂ) * Complex.I)⁻¹ ^ n).im =
      (Real.cos (Real.arctan ν))^n * Real.sin ((n : ℝ) * Real.arctan ν) := by
  rw [inverse_polar, mul_pow, ← Complex.exp_nat_mul, Complex.mul_im]
  have he : (n : ℂ) * ((Real.arctan ν : ℂ) * Complex.I) =
      (((n : ℝ) * Real.arctan ν : ℝ) : ℂ) * Complex.I := by simp [mul_assoc]
  rw [he, ← Complex.ofReal_pow]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]

private theorem contactFrequency_bound_of_arctan {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 2 ≤ n)
    (ha : (2 * (n : ℝ)) * Real.arctan (contactFrequency u) < Real.pi) :
    (n : ℝ) * contactFrequency u < Real.pi := by
  let θ := Real.arctan (contactFrequency u)
  have hθ : 0 < θ := Real.arctan_pos.2 (contactFrequency_pos hu)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ4 : θ ≤ Real.pi / 4 := by
    have hh := mul_le_mul_of_nonneg_right hn' hθ.le
    change 2*(n : ℝ)*θ < _ at ha
    linarith
  have hcos : (1 : ℝ) / 2 ≤ Real.cos θ := by
    have h := Real.antitoneOn_cos
      (show θ ∈ Set.Icc 0 Real.pi from ⟨hθ.le, by linarith [Real.pi_pos]⟩)
      (show Real.pi / 4 ∈ Set.Icc 0 Real.pi from ⟨by positivity, by linarith [Real.pi_pos]⟩)
      hθ4
    rw [Real.cos_pi_div_four] at h
    have hs : (1 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith
  have htan : contactFrequency u ≤ 2 * θ := by
    rw [show contactFrequency u = Real.tan θ from (Real.tan_arctan _).symm, Real.tan_eq_sin_div_cos]
    apply (div_le_iff₀ (by linarith : 0 < Real.cos θ)).2
    have hsin := Real.sin_le hθ.le
    nlinarith [mul_nonneg hθ.le (show 0 ≤ Real.cos θ - 1/2 by linarith)]
  have hmul := mul_le_mul_of_nonneg_left htan (by positivity : 0 ≤ (n : ℝ))
  change 2 * (n : ℝ) * θ < _ at ha
  linarith

private theorem expPolyIntegral_X_pow (ν : ℝ) (j : ℕ) :
    Newton.expPolyIntegral ν (X^j) =
      (j.factorial : ℂ) * ((1 : ℂ) - (ν : ℂ)*Complex.I)⁻¹^(j+1) := by
  let β := ((1 : ℂ) - (ν : ℂ) * Complex.I)⁻¹
  have hβ : (-Newton.sinePole ν)⁻¹ = β := by
    unfold β Newton.sinePole
    congr 1
    ring
  change _ = (j.factorial : ℂ) * β^(j+1)
  induction j with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, one_mul]
    unfold Newton.expPolyIntegral
    simp only [eval_one, Complex.ofReal_one, mul_one]
    rw [integral_exp_mul_complex_Ioi (a := Newton.sinePole ν) (by simp [Newton.sinePole]) 0]
    rw [← hβ]
    simp [div_eq_mul_inv]
  | succ j ih =>
    rw [Newton.expPoly_recur, hβ, eval_pow, eval_X, zero_pow (Nat.succ_ne_zero j),
      Complex.ofReal_zero, zero_add, derivative_X_pow_succ]
    have he : Newton.expPolyIntegral ν (C (↑(j+1) : ℝ) * X^j) =
        ((j+1 : ℕ) : ℂ) * Newton.expPolyIntegral ν (X^j) := by
      unfold Newton.expPolyIntegral
      rw [← integral_const_mul]
      congr 1
      funext x
      rw [eval_mul, eval_C, Complex.ofReal_mul, Complex.ofReal_natCast]
      ring
    push_cast at he
    rw [he, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast
    ring

/-- Closed expression for every signed monomial moment in the angular parameter. -/
theorem sincMoment_X_pow {ν : ℝ} (hν : 0 < ν) (j : ℕ) :
    Quadrature.sincMoment ν (X^j) =
      ((j.factorial : ℝ) * Real.cos (Real.arctan ν)^(j+1) *
        Real.sin (((j+1 : ℕ) : ℝ) * Real.arctan ν)) / ν := by
  have hi (x : ℝ) : (Complex.exp (Newton.sinePole ν*(x:ℂ)) *
      Complex.ofReal ((X^j : ℝ[X]).eval x)).im =
        Real.exp (-x) * Real.sin (ν*x) * x^j := by
    rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
      eval_pow, eval_X, Complex.exp_im]
    simp [Complex.mul_re, Complex.mul_im, Newton.sinePole]
  have he := integral_im (Newton.exp_poly_integrable ν (X^j))
  change (∫ x in Ioi (0:ℝ), RCLike.im (Complex.exp (Newton.sinePole ν*(x:ℂ)) *
    Complex.ofReal ((X^j : ℝ[X]).eval x))) = RCLike.im (Newton.expPolyIntegral ν (X^j)) at he
  simp only [RCLike.im_to_complex, hi] at he
  calc
    _ = ∫ x in Ioi (0:ℝ), (Real.exp (-x) * Real.sin (ν*x) * x^j) / ν := by
      unfold Quadrature.sincMoment
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx' : 0 < x := hx
      change Real.sinc (ν*x)*Quadrature.gammaDensity 1 (X^j) x = _
      rw [Real.sinc_of_ne_zero (mul_pos hν hx').ne']
      simp only [Quadrature.gammaDensity, pow_one, eval_pow, eval_X]
      field_simp
    _ = (Newton.expPolyIntegral ν (X^j)).im / ν := by rw [integral_div, he]
    _ = _ := by
      rw [expPolyIntegral_X_pow, Complex.mul_im]
      have ha (j : ℕ) : (j : ℂ).im = 0 := by simp
      simp only [Complex.natCast_re, ha, zero_mul, add_zero, inverse_polar_im_pow]
      ring

/-- Positivity of the first 2n signed moments forces the contact angle below π/(2n). -/
theorem contact_arctan_bound {u : ℝ} (hu : 0 < u) {n : ℕ}
    (h : ∀ j < 2*n, 0 < contactMoment hu (X^j)) :
    (2 * (n : ℝ)) * Real.arctan (contactFrequency u) < Real.pi := by
  let ν := contactFrequency u
  have hv := contactFrequency_pos hu
  have hh := angle_bound_of_positive_sines (n := 2*n) (θ := Real.arctan ν) (Real.arctan_pos.2 hv)
    (by linarith [Real.arctan_lt_pi_div_two ν, Real.pi_pos]) (by
      intro j hj
      have he := (h j hj)
      rw [contactMoment_eq_sinc hu, sincMoment_X_pow hv] at he
      push_cast at *
      have hpos := pos_of_mul_pos_right he (inv_nonneg.mpr hu.le)
      have hf := (lt_div_iff₀ hv).mp hpos
      rw [zero_mul] at hf
      exact pos_of_mul_pos_right hf (by positivity [Real.cos_arctan_pos ν]))
  push_cast at hh
  exact hh

/-- A finite bound sufficient to make the contact frequency of order one over contact degree. -/
theorem contactFrequency_le_pi_div_degree {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ j < 2*n, 0 < contactMoment hu (X^j)) :
    (n : ℝ) * contactFrequency u < Real.pi :=
  contactFrequency_bound_of_arctan hu hn (contact_arctan_bound hu h)

/-- Positivity and a positive lower Rayleigh bound imply positivity of all truncated monomial
moments, so the frequency bound applies without having to name the underlying atoms. -/
theorem contactFrequency_bound_of_rayleigh {u l : ℝ} (hu : 0 < u) (hl : 0 < l)
    {n : ℕ} (hn : 2 ≤ n)
    (hr : ∀ P : ℝ[X], P ≠ 0 → P.natDegree < n →
      0 < contactMoment hu (P^2) ∧
      l ≤ contactMoment hu (X * P^2) / contactMoment hu (P^2)) :
    (n : ℝ) * contactFrequency u < Real.pi := by
  apply contactFrequency_le_pi_div_degree hu hn
  intro j hj
  obtain ⟨k, hk⟩ : ∃ k, j = 2*k ∨ j = 2*k+1 := by
    refine ⟨j/2, ?_⟩
    omega
  have hkn : k < n := by omega
  have hp : (X^k : ℝ[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hd : (X^k : ℝ[X]).natDegree < n := by rwa [natDegree_X_pow]
  have h := hr (X^k) hp hd
  rcases hk with rfl | rfl
  · simpa only [← pow_mul, mul_comm k 2] using h.1
  · have hpos := (mul_pos hl h.1).trans_le ((le_div_iff₀ h.1).mp h.2)
    rw [← pow_mul, ← pow_succ', mul_comm k 2] at hpos
    exact hpos

end ResetSpan
