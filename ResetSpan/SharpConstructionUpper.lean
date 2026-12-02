import ResetSpan.SharpConstructionComparison
import ResetSpan.SincGaussian

noncomputable section
open Filter
open scoped Topology
namespace ResetSpan
open HardEdge Quadrature Newton

/-- For every tolerance, a physically normalized family with all (m)
global optimal rates has span at most the sharp leading constant plus tolerance,
after division by (m^2), for all sufficiently large (m). -/
theorem eventual_minimalSpan_upper_sharp :
    ∀ δ : ℝ, 0<δ → ∀ᶠ m : ℕ in atTop,
      minimalSpan m/(m:ℝ)^2 < 16/firstBesselJ1Zero^2 + δ := by
  have hj : 0<firstBesselJ1Zero := firstBesselJ1Zero_isLeast.1.1
  have hlo : Tendsto (fun m : ℕ => (m:ℝ)*smallestLaguerreZero m) atTop
      (𝓝 (firstBesselJ1Zero^2/4)) := by
    refine tendsto_scaledLaguerreFirstZero.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [smallestLaguerreZero,mul_div_cancel₀ _ hm']
  have hu := sharp_upper_limit_of_sinc_gauss smallestLaguerreZero largestLaguerreZero
    (a:=firstBesselJ1Zero^2/4) (b:=4) (by positivity) (by norm_num)
    hlo tendsto_largestLaguerreZero_div eventual_sinc_gauss_comparison
  have hconstant : 4/(firstBesselJ1Zero^2/4)=16/firstBesselJ1Zero^2 := by
    field_simp
    norm_num
  rw [hconstant] at hu
  exact hu

end ResetSpan
