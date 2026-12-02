import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology

namespace ResetSpan.Transform

def kernel (q t : ℝ) : ℝ := Real.exp ((-q)*t)
def lap (w : ℝ → ℝ) (q : ℝ) := ∫ t in Ioi (0:ℝ), w t * kernel q t

structure Admissible (w : ℝ → ℝ) : Prop where
  cont : Continuous w
  int : ∀ r : ℝ, 0 < r → IntegrableOn (fun t => w t * kernel r t) (Ioi 0)

theorem contKernel (q : ℝ) : Continuous (kernel q) := Real.continuous_exp.comp (continuous_const.mul continuous_id)

theorem minAdmissible (a : ℝ) (ha : 0 < a) : Admissible (fun t => min t a) := by
  refine ⟨continuous_id.min continuous_const, fun r hr => ?_⟩
  have h := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).const_mul a
  apply h.mono' (((continuous_id.min continuous_const).mul (contKernel r)).aestronglyMeasurable)
  filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with t ht
  change 0 < t at ht
  change ‖min t a * Real.exp (-r*t)‖ ≤ a * Real.exp (-r*t)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (le_min ht.le ha.le) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le

/-- One extra polynomial factor can be absorbed by half of the exponential decay. -/
private theorem absorb (b t r : ℝ) (ht : 0 ≤ t) (hr : 0 < r) :
    |b-t| * kernel r t ≤ (|b|+2/r)*kernel (r/2) t := by
  have hx : 0 ≤ (r/2)*t := by positivity
  have hexp := Real.add_one_le_exp ((r/2)*t)
  have he1 : 1 ≤ Real.exp ((r/2)*t) := Real.one_le_exp hx
  have ht' : t ≤ (2/r)*Real.exp ((r/2)*t) := by
    calc t = (2/r)*((r/2)*t) := by field_simp
         _ ≤ (2/r)*Real.exp ((r/2)*t) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hb := mul_le_mul_of_nonneg_left he1 (abs_nonneg b)
  have habs : |b-t| ≤ (|b|+2/r)*Real.exp ((r/2)*t) := by
    have htri := abs_sub b t
    rw [abs_of_nonneg ht] at htri
    nlinarith
  calc |b-t| * kernel r t ≤ ((|b|+2/r)*Real.exp ((r/2)*t))*kernel r t :=
         mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
       _ = (|b|+2/r)*kernel (r/2) t := by
         unfold kernel
         rw [mul_assoc,← Real.exp_add]
         congr 2 <;> ring

theorem mulLinear {w : ℝ → ℝ} (hw : Admissible w) (b : ℝ) :
    Admissible (fun t => (b-t)*w t) := by
  refine ⟨(continuous_const.sub continuous_id).mul hw.cont,fun r hr => ?_⟩
  have h := ((hw.int (r/2) (by linarith)).norm).const_mul (|b|+2/r)
  apply h.mono' ((((continuous_const.sub continuous_id).mul hw.cont).mul (contKernel r)).aestronglyMeasurable)
  filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with t ht
  change 0 < t at ht
  change ‖((b-t)*w t)*kernel r t‖ ≤ (|b|+2/r) * ‖w t*kernel (r/2) t‖
  simp only [Real.norm_eq_abs,abs_mul,kernel,abs_of_pos (Real.exp_pos _)]
  have hh := mul_le_mul_of_nonneg_left (absorb b t r ht.le hr) (abs_nonneg (w t))
  simpa only [kernel,mul_assoc,mul_comm,mul_left_comm] using hh

theorem derivLap {w : ℝ → ℝ} (hw : Admissible w) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (lap w) (lap (fun t => (-t)*w t) q) q := by
  let F := fun (x t : ℝ) => w t * kernel x t
  let F' := fun (x t : ℝ) => ((-t)*w t)*kernel x t
  let bd := fun (t : ℝ) => ‖((-t)*w t)*kernel (q/2) t‖
  have hw' : Admissible (fun t => (-t)*w t) := by simpa only [zero_sub] using mulLinear hw 0
  have hasD (x t : ℝ) : HasDerivAt (fun z => F z t) (F' x t) x := by
    convert (((hasDerivAt_id x).neg.mul_const t).exp.const_mul (w t)) using 1 <;> simp [F,F',kernel] <;> ring
  have hbound : ∀ᵐ t ∂ volume.restrict (Ioi (0:ℝ)), ∀ x ∈ Ioi (q/2), ‖F' x t‖ ≤ bd t := by
    filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with t ht x hx
    change 0 < t at ht
    change q/2 < x at hx
    simp only [F',bd,kernel,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_pos (sub_pos.mpr hx) ht])) (by positivity)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := bd) (μ := volume.restrict (Ioi (0:ℝ)))
    (Ioi_mem_nhds (show q/2 < q by linarith))
    (Eventually.of_forall fun x => (hw.cont.mul (contKernel x)).aestronglyMeasurable)
    (hw.int q hq) ((hw'.cont.mul (contKernel q)).aestronglyMeasurable)
    hbound (hw'.int (q/2) (by linarith)).norm (Eventually.of_forall fun t x _ => hasD x t)).2

end ResetSpan.Transform
