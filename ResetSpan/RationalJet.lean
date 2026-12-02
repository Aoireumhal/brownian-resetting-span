import ResetSpan.PositiveMoment
import ResetSpan.Transform
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
noncomputable section
open Set MeasureTheory Filter Polynomial
open scoped Topology
namespace ResetSpan.Quadrature
open ResetSpan.Transform

/-- Exact Laplace transform of the signed sine weight. -/
theorem lap_wave {C τ s : ℝ} (hc : 0<C) (ht : 0<τ) (hs : 0<s) :
    lap (wave C τ) s = 1/(C*(s^2+τ^2)) := by
  let a : ℂ := ⟨-s,τ⟩
  have hn : a.re<0 := neg_lt_zero.mpr hs
  have h := congrArg Complex.im (integral_exp_mul_complex_Ioi hn 0)
  have im (x : ℝ) : (Complex.exp (a*(x:ℂ))).im=Real.exp (-s*x)*Real.sin (τ*x) := by
    simp [Complex.exp_im,Complex.mul_re,Complex.mul_im,a]
  have ans : (∫ x in Ioi (0:ℝ), Real.exp (-s*x)*Real.sin (τ*x)) = τ/(s^2+τ^2) := by
    calc
      _ = (∫ x : ℝ in Ioi 0, Complex.exp (a*x)).im := by
        simpa only [← im,RCLike.im_to_complex] using
          (integral_im (integrableOn_exp_mul_complex_Ioi hn 0))
      _ = _ := by
        rw [h]
        simp [Complex.div_im,Complex.normSq_apply,a]
        <;> ring
  have he (x : ℝ) : wave C τ x*kernel s x=(Real.exp (-s*x)*Real.sin (τ*x))/(C*τ) := by
    unfold wave kernel; ring
  unfold lap
  simp_rw [he]
  rw [integral_div,ans]
  have hden : s^2+τ^2≠0 := (by positivity : 0<s^2+τ^2).ne'
  field_simp [hc.ne',ht.ne',hden]
  <;> ring

theorem wave_admissible (C τ : ℝ) : Admissible (wave C τ) := by
  have hw : Continuous (wave C τ) := by unfold wave; fun_prop
  refine ⟨hw,fun s hs => ?_⟩
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul |(C*τ)⁻¹|
  apply hi.mono' (hw.mul (contKernel s)).aestronglyMeasurable
  filter_upwards with x
  change ‖wave C τ x*kernel s x‖ ≤ _
  simp only [wave,kernel,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos (Real.exp_pos _),abs_inv]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [← one_div]
  apply div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

def fastTarget (C τ p₀ b s : ℝ) := 1/(C*(s^2+τ^2))-p₀*b^2*Real.exp (-b*s)
def differentiatedWave (C τ : ℝ) (n : ℕ) (x : ℝ) := (-x)^n*wave C τ x
def targetStage (C τ p₀ b : ℝ) (n : ℕ) (s : ℝ) :=
  lap (differentiatedWave C τ n) s - p₀*b^2*(-b)^n*Real.exp (-b*s)

private theorem wave_zero (C τ : ℝ) : differentiatedWave C τ 0 = wave C τ := by
  funext z; simp [differentiatedWave]

private theorem admissible_iterate (C τ : ℝ) : ∀ n, Admissible (differentiatedWave C τ n)
  | 0 => by rw [wave_zero]; exact wave_admissible C τ
  | n+1 => by
    have hh := mulLinear (admissible_iterate C τ n) 0
    convert hh using 1
    funext x; simp [differentiatedWave,pow_succ]; ring

private theorem stage_deriv (C τ p₀ b : ℝ) (n : ℕ) (s : ℝ) (hs : 0<s) :
    HasDerivAt (targetStage C τ p₀ b n) (targetStage C τ p₀ b (n+1) s) s := by
  have hw := derivLap (admissible_iterate C τ n) hs
  have he := (((hasDerivAt_id s).const_mul (-b)).exp).const_mul (p₀*b^2*(-b)^n)
  have heq : (fun t => (-t)*differentiatedWave C τ n t)=differentiatedWave C τ (n+1) := by
    funext t; simp [differentiatedWave,pow_succ]; ring
  convert hw.sub he using 1
  · rfl
  · simp only [targetStage,heq,id_eq,mul_one,pow_succ]
    ring

theorem target_iterates {C τ : ℝ} (hc : 0<C) (ht : 0<τ) (p₀ b : ℝ) :
    ∀ (n : ℕ) (s : ℝ), 0<s → iteratedDeriv n (fastTarget C τ p₀ b) s=targetStage C τ p₀ b n s
  | 0,s,hs => by simp [fastTarget,targetStage,wave_zero,lap_wave hc ht hs]
  | n+1,s,hs => by
    rw [iteratedDeriv_succ]
    have hh : iteratedDeriv n (fastTarget C τ p₀ b) =ᶠ[𝓝 s] targetStage C τ p₀ b n :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs) (fun y hy => target_iterates hc ht p₀ b n y hy)
    rw [hh.deriv_eq]
    exact (stage_deriv C τ p₀ b n s hs).deriv

theorem target_at_one {C τ : ℝ} (hc : 1≤C) (ht : 0<τ) (p₀ b : ℝ) (n : ℕ) :
    iteratedDeriv n (fastTarget C τ p₀ b) 1 = (-1:ℝ)^n*moment hc ht p₀ b (X^n) := by
  rw [target_iterates (by linarith : 0<C) ht p₀ b n 1 zero_lt_one]
  have he (x : ℝ) : differentiatedWave C τ n x*kernel 1 x = (-1:ℝ)^n*waveDensity C τ (X^n) x := by
    simp only [differentiatedWave,kernel,waveDensity,eval_pow,eval_X,neg_one_mul,show (-x)^n=(-1:ℝ)^n*x^n by rw [←mul_pow,neg_one_mul]]
    ring
  unfold targetStage lap
  simp_rw [he]
  rw [integral_const_mul]
  change _ = (-1:ℝ)^n*((∫ x in Ioi 0,waveDensity C τ (X^n) x)-p₀*b^2*Real.exp (-b)*(X^n:ℝ[X]).eval b)
  simp only [eval_pow,eval_X,mul_one,show -b=(-1)*b by ring,mul_pow]
  ring
end ResetSpan.Quadrature
