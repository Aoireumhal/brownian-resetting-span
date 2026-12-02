import ResetSpan.SincMoment
import ResetSpan.HardEdgeOrthogonality

/-! Concentration of the signed moment of a Laguerre extreme-zero trial polynomial. -/

noncomputable section
open Polynomial
namespace ResetSpan.Quadrature

theorem sinc_sub_smul (ν c : ℝ) (P Q : ℝ[X]) :
    sincMoment ν (P-c • Q) = sincMoment ν P - c*sincMoment ν Q := by
  unfold sincMoment
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub
    (sincDensity_integrable ν P) ((sincDensity_integrable ν Q).const_mul c)]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp only [gammaDensity,eval_sub,eval_smul,smul_eq_mul]
  ring

theorem sinc_concentration {ν ξ : ℝ} (hν : 0 ≤ ν) (hξ : 0 < ξ) (P : ℝ[X])
    (hv : gammaMoment 1 ((X-C ξ)^2 * P^2) = ξ * gammaMoment 1 (P^2)) :
    |sincMoment ν (P^2) - Real.sinc (ν*ξ) * gammaMoment 1 (P^2)| ≤
        ν*Real.sqrt ξ * gammaMoment 1 (P^2) ∧
    |sincMoment ν (X*P^2) - ξ * sincMoment ν (P^2)| ≤
        Real.sqrt ξ * gammaMoment 1 (P^2) := by
  let M := gammaMoment 1
  let G := M (P^2)
  let t := Real.sqrt ξ
  let c := Real.sinc (ν*ξ)
  let Q := (2*t)⁻¹ • ((X-C ξ)^2*P^2 + ξ • P^2)
  have ht : 0<t := Real.sqrt_pos.mpr hξ
  have ht2 : t^2=ξ := Real.sq_sqrt hξ.le
  have hQ : M Q = t*G := by
    dsimp only [M,G,Q]
    rw [map_smul,map_add,map_smul,hv]
    simp only [smul_eq_mul]
    field_simp
    nlinarith only [mul_eq_mul_right_iff.mpr (Or.inl ht2 : t^2 = ξ ∨ gammaMoment 1 (P^2) = 0)]
  have hdom (x : ℝ) : |x-ξ| *(P.eval x)^2 ≤ Q.eval x := by
    dsimp only [Q]
    simp only [eval_smul,eval_add,eval_mul,eval_pow,eval_X,eval_sub,eval_C,smul_eq_mul]
    field_simp
    have ha := sq_nonneg (|x-ξ| - t)
    rw [sub_sq,sq_abs,ht2] at ha
    nlinarith only [mul_nonneg (by linarith : 0≤(x-ξ)^2+ξ-2*t* |x-ξ|) (sq_nonneg (P.eval x))]
  have hosc (x : ℝ) : |(Real.sinc (ν*x)-c)*(P.eval x)^2| ≤ ν*Q.eval x := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (P.eval x))]
    have h := abs_sinc_sub_le (ν*x) (ν*ξ)
    rw [← mul_sub,abs_mul,abs_of_nonneg hν] at h
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hdom x) hν)
  have hcent (x : ℝ) : |Real.sinc (ν*x)*((x-ξ)*(P.eval x)^2)| ≤ Q.eval x := by
    rw [abs_mul]
    apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sinc_le_one _))
    simpa only [abs_mul,abs_of_nonneg (sq_nonneg (P.eval x))] using hdom x
  have hi := sinc_integral_le ν (P^2) (c • P^2 + ν • Q) (by
    intro x _
    simp only [eval_add,eval_smul,eval_pow,smul_eq_mul]
    nlinarith only [(abs_le.mp (hosc x)).2])
  have lo := le_sinc_integral ν (P^2) (c • P^2 - ν • Q) (by
    intro x _
    simp only [eval_sub,eval_smul,eval_pow,smul_eq_mul]
    nlinarith only [(abs_le.mp (hosc x)).1])
  have hi' := sinc_integral_le ν (X*P^2 - ξ • P^2) Q (by
    intro x _
    simp only [eval_sub,eval_smul,eval_mul,eval_pow,eval_X,smul_eq_mul]
    simpa only [sub_mul] using (abs_le.mp (hcent x)).2)
  have lo' := le_sinc_integral ν (X*P^2 - ξ • P^2) (-Q) (by
    intro x _
    simp only [eval_neg,eval_sub,eval_smul,eval_mul,eval_pow,eval_X,smul_eq_mul]
    simpa only [sub_mul] using (abs_le.mp (hcent x)).1)
  change gammaMoment 1 Q = t*gammaMoment 1 (P^2) at hQ
  simp only [map_add,map_sub,map_smul,smul_eq_mul,hQ] at hi lo
  simp only [map_neg,hQ,sinc_sub_smul] at hi' lo'
  change |sincMoment ν (P^2) - c*gammaMoment 1 (P^2)| ≤ ν*t*gammaMoment 1 (P^2) ∧ _
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨lo',hi'⟩⟩

end ResetSpan.Quadrature
