import ResetSpan.SlowSplit

/-! Regularity, symmetry and contact data of a two-cluster path. -/
noncomputable section
open Filter
open scoped Topology
namespace ResetSpan.Newton

def twoClusterSpacing (i : Fin 2) (t : ℝ) : ℝ := if i=0 then t else t^3

@[simp] theorem spacing_zero (i : Fin 2) : twoClusterSpacing i 0 = 0 := by
  simp [twoClusterSpacing]

/-- Smooth sites, probabilities and centers for the two-cluster perturbation. -/
structure TwoClusterPath {m : ℕ} (p a : Fin (m+1) → ℝ) (b : Fin 2 → ℕ)
    (c : Fin 2 → ℝ) (C : ℝ) where
  mass : ℝ → Fin (m+1) → ℝ
  site : ℝ → Fin (m+1) → ℝ
  center : ℝ → Fin 2 → ℝ
  mass_smooth : ContDiffAt ℝ ⊤ mass 0
  site_smooth : ContDiffAt ℝ ⊤ site 0
  center_smooth : ContDiffAt ℝ ⊤ center 0
  mass0 : mass 0=p
  site0 : site 0=a
  center0 : center 0=c
  fixed : ∀ t, site t 0=a 0
  locally_even : ∀ᶠ t in 𝓝 0, mass (-t)=mass t ∧ site (-t)=site t ∧ center (-t)=center t
  normalized : ∀ᶠ t in 𝓝 0, ∑ j,mass t j=1
  double_roots : ∀ᶠ t in 𝓝 0, ∀ i (j : Fin (b i)),
    let q := center t i + twoClusterSpacing i t*centeredOffset j
    contact (mass t) (site t) C q = 0 ∧ jet (mass t) (site t) C 1 q = 0

end ResetSpan.Newton
