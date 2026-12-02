import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Order.ProjIcc

/-! Empirical probability measures and the distribution-function criterion for weak convergence. -/

noncomputable section
open Filter Finset Set MeasureTheory
open scoped Topology ENNReal
namespace ResetSpan

def empiricalSites {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hs : 0 < s.card) :
    ProbabilityMeasure ℝ :=
  ⟨(s.card:ℝ≥0∞)⁻¹ • ∑ i∈s, Measure.dirac (x i), ⟨by
    have hn : (s.card:ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.ne'
    simp [ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _)]⟩⟩

theorem empiricalSites_integral {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hs : 0 < s.card)
    (f : ℝ → ℝ) :
    ∫ t, f t ∂(empiricalSites s x hs : Measure ℝ) = (∑ i∈s, f (x i))/(s.card:ℝ) := by
  change ∫ t, f t ∂((s.card:ℝ≥0∞)⁻¹ • ∑ i∈s, Measure.dirac (x i)) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp [integral_dirac, div_eq_mul_inv, mul_comm]

theorem empiricalSites_measureReal_Iic {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hs : 0 < s.card) (t : ℝ) :
    (empiricalSites s x hs : Measure ℝ).real (Iic t) =
      ((s.filter fun i => x i ≤ t).card:ℝ)/(s.card:ℝ) := by
  classical
  rw [← integral_indicator_one measurableSet_Iic, empiricalSites_integral]
  congr 1
  simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,mul_one]

/-- Thresholdwise convergence of real-valued probability masses implies weak convergence. -/
theorem probability_tendsto_of_measureReal_Iic {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (h : ∀ t : ℝ, Tendsto (fun n => (μ n : Measure ℝ).real (Iic t)) atTop
      (𝓝 ((ν : Measure ℝ).real (Iic t)))) : Tendsto μ atTop (𝓝 ν) := by
  let S : Set (Set ℝ) := {s | ∃ a b : ℝ, s = Ioc a b}
  have hs : IsPiSystem S := by
    intro s hs t ht _
    obtain ⟨a,b,rfl⟩ := hs
    obtain ⟨c,d,rfl⟩ := ht
    refine ⟨max a c,min b d,?_⟩
    ext x
    simp [max_lt_iff,le_min_iff,and_and_and_comm]
  apply hs.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨a,b,rfl⟩
    exact measurableSet_Ioc
  · intro u hu x hx
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hu x hx
    refine ⟨Ioc (x-δ/2) (x+δ/2),⟨_,_,rfl⟩,Ioc_mem_nhds (by linarith) (by linarith),?_⟩
    intro y hy
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith only [hy.1,hδ],by linarith only [hy.2,hδ]⟩
  · rintro _ ⟨a,b,rfl⟩
    by_cases hab : a≤b
    · have hsub (ρ : ProbabilityMeasure ℝ) :
          (ρ : Measure ℝ).real (Ioc a b) =
          (ρ : Measure ℝ).real (Iic b) - (ρ : Measure ℝ).real (Iic a) := by
        rw [← Iic_sdiff_Iic,measureReal_sdiff (Set.Iic_subset_Iic.mpr hab) measurableSet_Iic]
      have hh := (h b).sub (h a)
      have hv : Tendsto (fun n : ℕ => (μ n : Measure ℝ).real (Ioc a b))
          atTop (𝓝 ((ν : Measure ℝ).real (Ioc a b))) := by simpa only [hsub] using hh
      simpa using hv
    · have hh : Ioc a b = ∅ := Set.Ioc_eq_empty (by linarith)
      simp [hh]

end ResetSpan
