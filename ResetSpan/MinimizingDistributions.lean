import ResetSpan.PhysicalResetDistribution
import ResetSpan.SiteDistributionLaw

/-! Both distribution laws for the original parameters of minimizing sequences. -/

noncomputable section

open Filter
open scoped Topology

namespace ResetSpan

/-- For each site count take any componentwise limit of feasible layouts at the
minimal span. As the count grows, equal sampling and sampling with the original
reset probabilities have the two indicated weak limits. -/
theorem minimizing_layout_distributions {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hsize : ∀ n, 2 ≤ N n) {B : ℕ → ℕ → ℝ}
    (S : ∀ n j, ContactLayout (N n) (B n j)) (L : ∀ n, ContactLimit (N n))
    (hp : ∀ n i, Tendsto (fun j => (S n j).p i) atTop (𝓝 ((L n).p i)))
    (ha : ∀ n i, Tendsto (fun j => (S n j).a i) atTop (𝓝 ((L n).a i)))
    (hx : ∀ n i, Tendsto (fun j => (S n j).x i) atTop (𝓝 ((L n).x i)))
    (hC : ∀ n, Tendsto (fun j => (S n j).C) atTop (𝓝 (L n).C))
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    let y (n : ℕ) (i : Fin (N n)) :=
      (L n).a i / (L n).a ⟨N n - 1, by have := hsize n; omega⟩
    Tendsto (fun n => (∑ i, f (y n i)) / (N n : ℝ)) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, (2 / Real.pi) * Real.sqrt ((1 - x) / x) * f x)) ∧
    Tendsto (fun n => ∑ i, (L n).p i * g (y n i)) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, (Real.pi / 2) * Real.sin ((Real.pi / 2) * x) * g x)) := by
  choose D hD using fun n => layout_of_minimizing_limit (hsize n) (S n) (L n)
    (hp n) (ha n) (hx n) (hC n)
  have hs := tendsto_physicalEqualSite_density hN D f hf
  have hw := weighted_site_average_tendsto hN D g hg
  simpa only [MinimizingContactLayout.location, MinimizingContactLayout.farthest, hD]
    using And.intro hs hw

end ResetSpan
