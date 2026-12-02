import ResetSpan.Transform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology Interval
namespace ResetSpan.Transform

theorem lap_min {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    lap (fun t => min t a) q = (1-Real.exp (-a*q))/q^2 := by
  let f := fun t : ℝ => min t a * kernel q t
  have h := (minAdmissible a ha).int q hq
  have hd (t : ℝ) : HasDerivAt (fun t => (-t/q-1/q^2)*kernel q t) (t*kernel q t) t := by
    have h1 := (((hasDerivAt_id t).neg.div_const q).sub_const (1/q^2))
    have h2 := ((hasDerivAt_id t).const_mul (-q)).exp
    convert h1.mul h2 using 1
    · rfl
    · simp [kernel]; field_simp [hq.ne'] <;> ring
  have hsmall : (∫ t in Ioc 0 a, f t) = (-a/q-1/q^2)*kernel q a - (-0/q-1/q^2)*kernel q 0 := by
    calc (∫ t in Ioc 0 a, f t) = ∫ t in Ioc 0 a, t*kernel q t :=
          setIntegral_congr_fun measurableSet_Ioc (fun t ht => by simp [f,min_eq_left ht.2])
         _ = ∫ t in (0:ℝ)..a, t*kernel q t := (intervalIntegral.integral_of_le ha.le).symm
         _ = _ := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
           ((continuous_id.mul (contKernel q)).intervalIntegrable ..)
  have hlarge : (∫ t in Ioi a, f t) = a * (-(Real.exp (-q*a)) / (-q)) := by
    calc (∫ t in Ioi a, f t) = ∫ t in Ioi a, a*kernel q t :=
          setIntegral_congr_fun measurableSet_Ioi (fun t ht => by simp [f,min_eq_right ((show a < t from ht).le)])
         _ = _ := by
           rw [integral_const_mul]
           simp only [kernel,integral_exp_mul_Ioi (neg_lt_zero.mpr hq)]
  change (∫ t in Ioi 0, f t) = _
  rw [← Ioc_union_Ioi_eq_Ioi ha.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (h.mono_set Ioc_subset_Ioi_self) (h.mono_set (Ioi_subset_Ioi ha.le)),hsmall,hlarge]
  simp only [kernel,mul_zero,Real.exp_zero,neg_zero,zero_div,zero_sub,mul_one]
  rw [show -a*q = -q*a by ring]
  field_simp [hq.ne'] <;> ring

theorem transfer {w : ℝ → ℝ} (hw : Admissible w) (b : ℝ) {q : ℝ} (hq : 0 < q) :
    lap (fun t => (b-t)*w t) q = b * lap w q + lap (fun t => (-t)*w t) q := by
  have hi := (hw.int q hq).const_mul b
  have hn := (mulLinear hw 0).int q hq
  simp only [zero_sub] at hn
  unfold lap
  rw [← integral_const_mul, ← integral_add hi hn]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  ring

end ResetSpan.Transform
