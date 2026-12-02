import ResetSpan.AirySpanTransferGauss
import ResetSpan.SharpConstructionComparison

noncomputable section
open Polynomial Set Filter Finset
open scoped Topology
namespace ResetSpan.Quadrature
open HardEdge

def airyOuterLower (e : ℝ) (m : ℕ) : ℝ :=
  (1-e/(m:ℝ)^2)*smallestLaguerreZero (m+airyPadding m)

def airyOuterUpper (e : ℝ) (m : ℕ) : ℝ :=
  (1+e/(m:ℝ)^2)*largestLaguerreZero (m+airyPadding m)

/-- Actual physical laws realize the outward comparison up to logarithmic
degree padding and relative (O(m^{-2})) distortion. -/
theorem eventual_airy_outer_feasible :
    ∃ e : ℝ,0<e ∧ ∀ᶠ m : ℕ in atTop, feasible m (airyOuterUpper e m/airyOuterLower e m) := by
  obtain ⟨c,hc,hGrid⟩ := eventual_sinc_gauss_quantitative
  let e := 8*Real.exp 6/c
  have he : 0<e := by dsimp [e]; positivity
  refine ⟨e,he,?_⟩
  have hsmall : ∀ᶠ m : ℕ in atTop, e/(m:ℝ)^2<1 := by
    have ht := ((tendsto_pow_atTop (by norm_num : (2:ℕ)≠0)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop))
    have hh := (tendsto_inv_atTop_zero.comp ht).const_mul e
    simp only [mul_zero] at hh
    exact (hh.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1))).mono fun m hm => by
      simpa only [Function.comp_apply,div_eq_mul_inv] using hm
  have hshift : Tendsto (fun m : ℕ => m+airyPadding m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_right _ _) tendsto_id
  have hLo := hshift.eventually eventually_smallestLaguerreZero_spec
  apply Newton.eventual_feasible_of_rayleigh
  filter_upwards [hGrid,hsmall,hLo,eventually_gt_atTop (0:ℕ)] with m hG heta hlo hm
  let η := e/(m:ℝ)^2
  have hp : 0<η := by dsimp [η]; positivity
  have hl : 0<smallestLaguerreZero (m+airyPadding m) := hlo.1.1
  have hu : 0<largestLaguerreZero (m+airyPadding m) := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m+airyPadding m≠0)
    rw [hn]
    exact (largestLaguerreZero_spec n).2.1
  refine ⟨mul_pos (sub_pos.mpr heta) hl,?_⟩
  intro C hC
  dsimp only
  intro f hf hd
  let ν := 1/Real.sqrt C
  have hC1 := (Newton.normalizationLevel_ge_one m).trans hC
  have hCp := zero_lt_one.trans_le hC1
  have hν : 0<ν := one_div_pos.mpr (Real.sqrt_pos.mpr hCp)
  obtain ⟨s,w,hs,hex,hRest⟩ := hG
  obtain ⟨hS,hErr⟩ := hRest ν hν (Newton.level_frequency_le hm hC)
  have hmC : 0<(m:ℝ) := by exact_mod_cast hm
  have E : (η/4)*c=2*Real.exp 6/(m:ℝ)^2 := by
    dsimp [η,e]
    field_simp [hc.ne',hmC.ne']
    ring
  obtain ⟨ht₀,ht₁,ht₂⟩ := Newton.sinc_rayleigh_of_gaussian hp heta hc hl hu s w hs hex hS
    (fun F hF hpos => E.symm ▸ hErr F hF hpos) f hf hd
  simp only [Newton.levelMoment_eq_sinc,airyOuterLower,airyOuterUpper]
  have cpos := inv_pos.mpr hCp
  refine ⟨mul_pos cpos ht₀,?_,?_⟩
  · rw [mul_left_comm ((1-e/(m:ℝ)^2)*smallestLaguerreZero (m+airyPadding m))]
    exact mul_lt_mul_of_pos_left ht₁ cpos
  · rw [mul_left_comm ((1+e/(m:ℝ)^2)*largestLaguerreZero (m+airyPadding m))]
    exact mul_lt_mul_of_pos_left ht₂ cpos

theorem eventual_airy_outer_span :
    ∃ e : ℝ,0<e ∧ ∀ᶠ m : ℕ in atTop, minimalSpan m≤airyOuterUpper e m/airyOuterLower e m := by
  obtain ⟨e,he,hFeas⟩ := eventual_airy_outer_feasible
  refine ⟨e,he,?_⟩
  filter_upwards [hFeas,eventually_gt_atTop (0:ℕ)] with m h hm
  exact csInf_le ⟨_,fun _ hh => quadratic_feasible_lower hm hh⟩ h


end ResetSpan.Quadrature
