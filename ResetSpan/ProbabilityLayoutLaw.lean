import ResetSpan.DistributionLayout
import ResetSpan.ProbabilityCompactLaplace
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Discrete probability measures on the physical interval and convergence of their transforms. -/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped unitInterval Topology ENNReal
namespace ResetSpan

def layoutLaw {m : ℕ} (L : MinimizingContactLayout m) : ProbabilityMeasure I :=
  ⟨∑ i, ENNReal.ofReal (L.p i) • Measure.dirac (⟨L.location i,L.location_mem i⟩:I), by
    rw [← Measure.sum_fintype]
    have h : HasSum L.p 1 := L.weights_sum ▸ hasSum_fintype L.p
    exact h.isProbabilityMeasure_sum_dirac L.weights_nonneg⟩

theorem layoutLaw_integral {m : ℕ} (L : MinimizingContactLayout m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : I → E) :
    ∫ x, f x ∂(layoutLaw L : Measure I) = ∑ i, (L.p i) • f ⟨L.location i,L.location_mem i⟩ := by
  change (∫ x, f x ∂(∑ i, ENNReal.ofReal (L.p i) • Measure.dirac (⟨L.location i,L.location_mem i⟩:I)))=_
  rw [integral_finsetSum_measure]
  · simp [integral_smul_measure,ENNReal.toReal_ofReal (L.weights_nonneg _)]
  · exact fun _ _ => (integrable_dirac (by simp)).smul_measure (by simp)

private def scaledKernel (z : ℂ) : C(ℝ × I,ℂ) :=
  ⟨fun x => Complex.exp (-((x.1:ℝ):ℂ)*((x.2:ℝ):ℂ)*z),by fun_prop⟩

theorem layout_complexLap_tendsto {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) {μ : ProbabilityMeasure I}
    (hμ : Tendsto (fun n => layoutLaw (L n)) atTop (𝓝 μ)) (z : ℂ) :
    Tendsto (fun n => complexLap (L n).p (fun i => (L n).q*(L n).a i/(N n:ℝ)) z) atTop
      (𝓝 (compactLaplace μ z)) := by
  let R (n : ℕ) := (L n).q*(L n).farthest/(N n:ℝ)
  let K := (scaledKernel z).curry
  have hR := layout_outer_edge hN L
  have hK : Tendsto (fun n => K (R n)) atTop (𝓝 (K 4)) :=
    (K.continuous.tendsto _).comp hR
  have hInt := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ
    (BoundedContinuousFunction.mkOfCompact (K 4))
  have he : ∫ x, (K 4) x ∂(μ:Measure I)=compactLaplace μ z := by
    unfold compactLaplace complexMGF
    congr 1; ext x; dsimp [K,scaledKernel]; push_cast; ring_nf
  change Tendsto (fun n => ∫ x, K 4 x ∂(layoutLaw (L n):Measure I)) atTop (𝓝 _) at hInt
  change Tendsto _ _ (𝓝 (∫ x, K 4 x ∂(μ:Measure I))) at hInt
  rw [he] at hInt
  have heq (n : ℕ) : complexLap (L n).p (fun i => (L n).q*(L n).a i/(N n:ℝ)) z =
      ∫ x, K (R n) x ∂(layoutLaw (L n):Measure I) := by
    rw [layoutLaw_integral]; unfold complexLap
    apply Finset.sum_congr rfl
    intro i _
    have hx : R n*(L n).location i=(L n).q*(L n).a i/(N n:ℝ) := by
      dsimp [R,MinimizingContactLayout.location]
      field_simp [(L n).farthest_pos.ne']
    dsimp [K,scaledKernel]; rw [← hx]; push_cast; ring_nf
  simp only [heq]
  apply Filter.Tendsto.congr_dist (f₁:=fun n => ∫ x, K 4 x ∂(layoutLaw (L n):Measure I)) hInt
  have hdist := (tendsto_const_nhds (x:=K 4)).dist hK
  rw [dist_self] at hdist
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist (fun n => dist_nonneg ..)
  intro n
  change dist (∫ x, K 4 x ∂(layoutLaw (L n):Measure I))
    (∫ x, K (R n) x ∂(layoutLaw (L n):Measure I)) ≤ dist (K 4) (K (R n))
  rw [dist_eq_norm,← integral_sub (compact_interval_integrable _ (K 4).continuous)
    (compact_interval_integrable _ (K (R n)).continuous)]
  have hb : ∀ x : I, ‖K 4 x-K (R n) x‖ ≤ dist (K 4) (K (R n)) := by
    intro x
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist x
  simpa using norm_integral_le_of_norm_le_const
    (μ := (layoutLaw (L n) : Measure I)) (ae_of_all _ hb)

end ResetSpan
