import ResetSpan.AiryPhysicalLower
import ResetSpan.AirySpanTransferShift
import ResetSpan.HardEdgeAiryRate

/-! The Airy correction for the minimum physical resetting span. -/

noncomputable section
open Filter Asymptotics
open scoped Topology Asymptotics
namespace ResetSpan
open HardEdge

/-- The two leading terms and a quantitative remainder for the actual Brownian
span. The Airy zero is defined by the uniquely normalized recessive solution. -/
theorem minimalSpan_airy_asymptotic :
    (fun m : ℕ => minimalSpan m-((16/firstBesselJ1Zero^2)*(m:ℝ)^2+
      ((2:ℝ)^(10/3:ℝ)*firstAiryAiZero/firstBesselJ1Zero^2)*(m:ℝ)^(4/3:ℝ))) =O[atTop]
      (fun m : ℕ => (m:ℝ)*Real.log m) := by
  obtain ⟨k,hk,hs⟩ := largestLaguerreZero_airy_error
  exact Quadrature.airy_expansion_of_soft_edge_and_inner_span hk hs
    minimalSpan_eventual_lower_laguerre_ratio

private theorem coefficient_of_log_error {F : ℕ → ℝ} {A B : ℝ}
    (h : (fun m : ℕ => F m-(A*(m:ℝ)^2+B*(m:ℝ)^(4/3:ℝ))) =O[atTop]
      (fun m : ℕ => (m:ℝ)*Real.log m)) :
    Tendsto (fun m : ℕ => (F m-A*(m:ℝ)^2)/(m:ℝ)^(4/3:ℝ)) atTop (𝓝 B) := by
  have hl := (isLittleO_log_rpow_atTop (r:=1/3) (by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hmul := (isBigO_refl (fun m : ℕ => (m:ℝ)) atTop).mul_isLittleO hl
  have he : (fun m : ℕ => (m:ℝ)*Real.log m) =o[atTop] (fun m : ℕ => (m:ℝ)^(4/3:ℝ)) := by
    apply hmul.congr' (Eventually.of_forall fun _ => rfl)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    have hp : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
    change (m:ℝ)*(m:ℝ)^(1/3:ℝ)=(m:ℝ)^(4/3:ℝ)
    rw [show (4/3:ℝ)=1/3+1 by norm_num,Real.rpow_add_one hp]; ring
  have lim := ((h.trans_isLittleO he).tendsto_div_nhds_zero).add_const B
  rw [zero_add] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  have hr := (Real.rpow_pos_of_pos hp (4/3:ℝ)).ne'
  change (F m-(A*(m:ℝ)^2+B*(m:ℝ)^(4/3:ℝ)))/(m:ℝ)^(4/3:ℝ)+B=_
  field_simp
  ring


/-- After subtracting the exact quadratic term, the normalized physical span
converges to the Airy coefficient. -/
theorem minimalSpan_airy_coefficient_tendsto :
    Tendsto (fun m : ℕ => (minimalSpan m-(16/firstBesselJ1Zero^2)*(m:ℝ)^2)/(m:ℝ)^(4/3:ℝ))
      atTop (𝓝 ((2:ℝ)^(10/3:ℝ)*firstAiryAiZero/firstBesselJ1Zero^2)) :=
  coefficient_of_log_error minimalSpan_airy_asymptotic

end ResetSpan
