import ResetSpan.GlobalSelection
import ResetSpan.FinishPhysical
import ResetSpan.DoubleContact
noncomputable section
namespace ResetSpan

/-- Existence of k+1 distinct support points and the same number of distinct
global optimal positive physical resetting rates, within a quadratic span. -/
theorem tightened_quadratic_construction (k : ℕ) (hk : 0<k) : feasible (k+1) ((18250/59)*(k:ℝ)^2) := by
  obtain ⟨δ,p,C,z,hδ,_,_,hz,hr,hn,hm,hs⟩ := Newton.selected_family hk
  exact Newton.feasible_of_physical_residual hk δ p C (Newton.referenceScale k) z rfl hδ hz hn hm hs hr

/-- The original published construction bound follows from the tightened result. -/
theorem quadratic_construction (k : ℕ) (hk : 0<k) : feasible (k+1) (200000*(k:ℝ)^2) := by
  obtain ⟨p,a,r,ho,ha,hp,hs,hro,hr,hm⟩ := tightened_quadratic_construction k hk
  have cap : (18250/59:ℝ)*(k:ℝ)^2 ≤ 200000*(k:ℝ)^2 :=
    mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  exact ⟨p,a,r,ho,fun i => ⟨(ha i).1,(ha i).2.trans cap⟩,hp,hs,hro,hr,hm⟩

theorem tightened_minimalSpan_upper (m : ℕ) (hm : 2≤m) :
    minimalSpan m ≤ (18250/59)*((m:ℝ)-1)^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have h := tightened_quadratic_construction k (by omega)
  have hb : BddBelow {B | feasible (k+1) B} :=
    ⟨_,fun _ h => quadratic_feasible_lower (by omega : 0<k+1) h⟩
  have hu := csInf_le hb (show (18250/59)*(k:ℝ)^2∈{B | feasible (k+1) B} from h)
  simpa [minimalSpan] using hu

/-- The minimal span has sharp quadratic order as the number of atoms grows. -/
theorem quadratic_growth : QuadraticGrowth := growth_of_construction quadratic_construction

/-- Explicit two-sided span bounds for every integer m ≥ 2. -/
theorem sharp_order_bounds (m : ℕ) (hm : 2≤m) :
    (m:ℝ)*(m+1)/(24*Real.log 16) ≤ minimalSpan m ∧
      minimalSpan m ≤ 200000*((m:ℝ)-1)^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have h := quadratic_construction k (by omega)
  have hb : BddBelow {B | feasible (k+1) B} :=
    ⟨_,fun _ h => quadratic_feasible_lower (by omega : 0<k+1) h⟩
  refine ⟨quadratic_infimum_lower (by omega) ⟨_,h⟩,?_⟩
  have hu := csInf_le hb (show 200000*(k:ℝ)^2∈{B | feasible (k+1) B} from h)
  simpa [minimalSpan] using hu
/-- The double-contact lower bound for the least feasible spatial
span. The positive-rate construction supplies the required feasible set. -/
theorem minimalSpan_sharp_lower (m : ℕ) (hm : 2≤m) :
    ((m:ℝ)*(m+1)-(m:ℝ)*Real.sqrt (m+1))/(3*Real.log 16)≤minimalSpan m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  exact sharp_infimum_lower (by omega : 0<k+1)
    ⟨_,quadratic_construction k (by omega)⟩

/-- Explicit quadratic bounds using the strengthened lower coefficient. -/
theorem strengthened_span_bounds (m : ℕ) (hm : 2≤m) :
    ((m:ℝ)*(m+1)-(m:ℝ)*Real.sqrt (m+1))/(3*Real.log 16)≤minimalSpan m ∧
      minimalSpan m≤200000*((m:ℝ)-1)^2 :=
  ⟨minimalSpan_sharp_lower m hm,(sharp_order_bounds m hm).2⟩

end ResetSpan
