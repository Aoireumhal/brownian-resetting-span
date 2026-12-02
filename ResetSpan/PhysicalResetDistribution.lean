import ResetSpan.ProbabilityLayoutLaw
import ResetSpan.ProbabilitySineLaw
import ResetSpan.ProbabilityTransformRigidity
import ResetSpan.ProbabilityBulkLimit

/-! The weak limit of the physical resetting probabilities of minimizing layouts. -/
noncomputable section
open Filter Set MeasureTheory
open scoped unitInterval Topology
namespace ResetSpan

/-- Simultaneous weak convergence of the normalized physical probability measure
and convergence of the frequency. This holds for every sequence of minimizing
limiting layouts, including both possible contact multiplicity patterns. -/
theorem physical_reset_distribution {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) :
    Tendsto (fun n => ((N n:ℝ)*(L n).frequency, layoutLaw (L n))) atTop
      (𝓝 (Real.pi/8,resetSineLaw)) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  let phase (n : ℕ) := (N n:ℝ)*(L n).frequency
  have hbd : ∀ᶠ n in atTop, phase n ∈ Icc 0 (3/4:ℝ) :=
    (layout_eventually_phase_le hN L).mono fun n hn =>
      ⟨mul_nonneg (Nat.cast_nonneg _) (L n).frequency_pos.le,hn⟩
  obtain ⟨c,hc,φ,hφ,hP⟩ := isCompact_Icc.tendsto_subseq' (x:=phase ∘ ns) (hns.eventually hbd).frequently
  obtain ⟨μ,ψ,hψ,hμ⟩ := CompactSpace.tendsto_subseq (fun j => layoutLaw (L (ns (φ j))))
  let γ := ns ∘ φ ∘ ψ
  have hγ : Tendsto γ atTop atTop := hns.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  have hp : Tendsto (fun n => (N (γ n):ℝ)*(L (γ n)).frequency) atTop (𝓝 c) :=
    hP.comp hψ.tendsto_atTop
  have hM : Tendsto (fun n => layoutLaw (L (γ n))) atTop (𝓝 μ) := hμ
  have hF := layout_complexLap_tendsto (hN.comp hγ) (fun n => L (γ n)) hM
  have ⟨hr,ho⟩ := layout_phase_transform_bounds (hN.comp hγ) (fun n => L (γ n)) hp hF
  obtain ⟨hc',ht⟩ := probability_transform_rigidity (compactLaplace_differentiable μ)
    (compactLaplace_zero μ) hc.1 hc.2 (compactLaplace_pos μ) (fun _ => compactLaplace_left μ) hr ho
  subst c
  have hmeasure := eq_resetSineLaw_of_transform μ ht
  subst μ
  exact ⟨φ ∘ ψ,hp.prodMk_nhds hM⟩

/-- Test-function form on the normalized physical coordinate, with the limiting
density relative to Lebesgue measure written out explicitly. -/
theorem weighted_site_average_tendsto {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n => ∑ i, (L n).p i*f ((L n).location i)) atTop
      (𝓝 (∫ x in (0:ℝ)..1, (Real.pi/2)*Real.sin ((Real.pi/2)*x)*f x)) := by
  have hμ := (physical_reset_distribution hN L).snd_nhds
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
    (BoundedContinuousFunction.mkOfCompact (⟨fun x : I => f x, hf.comp continuous_subtype_val⟩ : C(I,ℝ)))
  change Tendsto (fun n => ∫ x : I, f x ∂(layoutLaw (L n):Measure I)) atTop (𝓝 (∫ x:I, f x ∂resetSineMeasure)) at h
  simpa only [layoutLaw_integral,smul_eq_mul,integral_resetSineMeasure,resetSineDensity] using h

end ResetSpan
