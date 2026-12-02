import ResetSpan.Blaschke
import ResetSpan.Model
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open Complex Metric Set
namespace ResetSpan
variable {ι : Type*} [Fintype ι]

def complexLap (p a : ι → ℝ) (z : ℂ) := ∑ i, (p i:ℂ)*Complex.exp (-(a i:ℂ)*z)

theorem complexLap_real (p a : ι → ℝ) (q : ℝ) :
    complexLap p a q = (laplace p a q : ℂ) := by
  simp [complexLap,laplace,Complex.ofReal_exp]

theorem complexLap_norm (p a : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (z : ℂ) :
    ‖complexLap p a z‖ ≤ laplace p a z.re := by
  refine (norm_sum_le ..).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  simp [norm_mul,Complex.norm_exp,abs_of_nonneg (hp i),Complex.mul_re]

def diskError (p a : ι → ℝ) (C S : ℝ) (w : ℂ) :=
  (1+w)^2 * (1-(1+(C:ℂ)*((S:ℂ)*(1+w))^2)*complexLap p a ((S:ℂ)*(1+w)))

theorem disk_differentiable (p a : ι → ℝ) (C S : ℝ) :
    Differentiable ℂ (diskError p a C S) := by
  unfold diskError complexLap
  fun_prop

theorem disk_norm (p a : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    {C S : ℝ} (hc : 0 ≤ C) (hS : 0 < S)
    (hreal : ∀ t, 0 ≤ t → (1+C*t^2)*laplace p a t ≤ 1) (w : ℂ) (hw : ‖w‖=1) :
    ‖diskError p a C S w‖ ≤ 8 := by
  let x : ℂ := 1+w
  let z : ℂ := (S:ℂ)*x
  have ns : ‖x‖^2 = 2*x.re := by
    have hgeometry : w.re*w.re+w.im*w.im=1 := by
      simpa [← Complex.sq_norm,hw] using (Complex.normSq_apply w).symm
    simp [x,Complex.sq_norm,Complex.normSq_apply]
    linarith
  have hxr : 0 ≤ x.re := by nlinarith [sq_nonneg ‖x‖]
  have nx : ‖x‖ ≤ 2 := calc
    ‖1+w‖ ≤ ‖(1:ℂ)‖+‖w‖ := norm_add_le _ _
    _ = 2 := by simp [hw]; norm_num
  have ns4 : ‖x‖^2 ≤ 4 := by nlinarith [norm_nonneg x,sq_nonneg (2-‖x‖)]
  have zr : z.re = S*x.re := by simp [z,Complex.mul_re]
  have zn : ‖z‖ = S*‖x‖ := by simp [z,norm_mul,abs_of_pos hS]
  have hcompare : ‖x‖^2*(1+C*‖z‖^2) ≤ 4*(1+C*z.re^2) := by
    rw [zr,zn]
    nlinarith only [ns4, congrArg (fun t : ℝ => C * S^2 * t^2) ns]
  have hpos : 0 ≤ laplace p a z.re := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le
  have hfactor : ‖1+(C:ℂ)*z^2‖ ≤ 1+C*‖z‖^2 := by
    calc ‖1+(C:ℂ)*z^2‖ ≤ ‖(1:ℂ)‖+‖(C:ℂ)*z^2‖ := norm_add_le _ _
         _ = _ := by rw [Complex.norm_mul]; simp [norm_pow, abs_of_nonneg hc]
  change ‖x^2*(1-(1+(C:ℂ)*z^2)*complexLap p a z)‖ ≤ 8
  rw [norm_mul,norm_pow]
  calc
    _ ≤ ‖x‖^2 * (1+‖1+(C:ℂ)*z^2‖*‖complexLap p a z‖) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have h := norm_sub_le (1:ℂ) ((1+(C:ℂ)*z^2)*complexLap p a z)
      rw [norm_one, norm_mul] at h
      exact h
    _ ≤ ‖x‖^2 * (1+(1+C*‖z‖^2)*laplace p a z.re) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) (mul_le_mul hfactor (complexLap_norm p a hp z) (norm_nonneg _) (by positivity))) (sq_nonneg _)
    _ = ‖x‖^2 + (‖x‖^2*(1+C*‖z‖^2))*laplace p a z.re := by ring
    _ ≤ 4 + (4*(1+C*z.re^2))*laplace p a z.re :=
      add_le_add ns4 (mul_le_mul_of_nonneg_right hcompare hpos)
    _ ≤ 8 := by linarith only [hreal z.re (by rw [zr]; exact mul_nonneg hS.le hxr)]

theorem disk_at_center (p a : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    {C S l : ℝ} (hc : 0 ≤ C) (hS : 0 < S) (hal : ∀ i, l ≤ a i) (hlS : l*S=6)
    (hreal : ∀ t, 0 ≤ t → (1+C*t^2)*laplace p a t ≤ 1) :
    1/2 ≤ ‖diskError p a C S 0‖ := by
  have hlap : laplace p a S ≤ Real.exp (-3)*laplace p a (S/2) := by
    simp only [laplace,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [show Real.exp (-3)*(p i*Real.exp (-a i*(S/2))) =
       p i * Real.exp (-3+ -a i*(S/2)) by rw [Real.exp_add]; ring]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (hal i) hS.le]
  have h8 : 4*Real.exp (-3) ≤ 1/2 := by
    rw [Real.exp_neg]
    have he : Real.exp 3 = (Real.exp 1)^3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he]
    have ht : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have ht' := pow_lt_pow_left₀ ht (by norm_num : (0:ℝ) ≤ 2) (by decide : 3 ≠ 0)
    have hpos : 0 < Real.exp 1 ^ 3 := by positivity
    rw [← div_eq_mul_inv,div_le_iff₀ hpos]
    norm_num at ht' ⊢ <;> linarith
  have hnon : 0 ≤ laplace p a (S/2) := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le
  have hprod : (1+C*S^2)*laplace p a S ≤ 1/2 := by
    calc
      _ ≤ (1+C*S^2)*(Real.exp (-3)*laplace p a (S/2)) :=
        mul_le_mul_of_nonneg_left hlap (by positivity)
      _ ≤ (4*(1+C*(S/2)^2))*(Real.exp (-3)*laplace p a (S/2)) := by
        apply mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg (Real.exp_pos _).le hnon)
      _ = (4*Real.exp (-3))*((1+C*(S/2)^2)*laplace p a (S/2)) := by ring
      _ ≤ (4*Real.exp (-3))*1 := mul_le_mul_of_nonneg_left (hreal _ (by linarith)) (by positivity)
      _ ≤ _ := by simpa using h8
  have hd : diskError p a C S 0 = ((1-(1+C*S^2)*laplace p a S : ℝ):ℂ) := by
    simp [diskError,complexLap_real]
  rw [hd,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  linarith

end ResetSpan
