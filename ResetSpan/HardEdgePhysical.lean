import ResetSpan.HardEdgeOrthogonality
import ResetSpan.HardEdgeAngle

/-! Hard-edge test polynomials constrain the smallest physical site. -/

noncomputable section
open Polynomial Filter
open scoped Topology

namespace ResetSpan

/-- Whenever the signed moments at a contact force every admissible Rayleigh quotient
to be at least `l`, the smallest ordinary Laguerre zero gives a sharp upper bound on `l`. -/
theorem contact_hardEdge_lower_node_bound {u l ξ : ℝ} (hu : 0 < u) (hl : 0 ≤ l)
    {n : ℕ} (hn : 0 < n) (hξ : IsRoot (HardEdge.laguerrePolyOne n) ξ)
    (hr : ∀ P : ℝ[X], P ≠ 0 → P.natDegree < n →
      0 < contactMoment hu (P^2) ∧
        l ≤ contactMoment hu (X * P^2) / contactMoment hu (P^2)) :
    l * (1 - contactFrequency u * ξ) ≤ ξ := by
  obtain ⟨P, hP, hd, hm, _, _⟩ := HardEdge.laguerrePolyOne_mean_variance hn hξ
  let ν := contactFrequency u
  let A := Quadrature.gammaMoment 1 (P^2)
  have hA : 0 < A := Quadrature.gamma_square_pos 1 P hP
  have hν : 0 ≤ ν := (contactFrequency_pos hu).le
  have hshift : Quadrature.gammaMoment 1 (X * P^2) = ξ * A := by
    rw [Quadrature.gamma_shift, hm]
  have hs0 := Quadrature.sinc_square_lower hν P
  have hs1 := Quadrature.sinc_X_square_le ν P
  rw [hshift] at hs0 hs1
  have hhr := hr P hP (by omega)
  have hineq := (le_div_iff₀ hhr.1).1 hhr.2
  rw [contactMoment_eq_sinc hu, contactMoment_eq_sinc hu] at hineq
  have hineq' : l * Quadrature.sincMoment ν (P^2) ≤ Quadrature.sincMoment ν (X * P^2) := by
    apply le_of_mul_le_mul_left _ (inv_pos.mpr hu)
    simpa only [mul_left_comm l] using hineq
  apply le_of_mul_le_mul_right _ hA
  calc
    l * (1 - ν * ξ) * A = l * (A - ν * (ξ * A)) := by ring
    _ ≤ l * Quadrature.sincMoment ν (P^2) := mul_le_mul_of_nonneg_left hs0 hl
    _ ≤ Quadrature.sincMoment ν (X * P^2) := hineq'
    _ ≤ ξ * A := hs1

/-- Along any sequence of increasing contact degrees, the hard-edge bound controls
the smallest rescaled physical site at the Bessel constant. -/
theorem contact_hardEdge_eventually_mul_le {ι : Type*} {F : Filter ι}
    {d : ι → ℕ} {u l : ι → ℝ} (hd : Tendsto d F atTop)
    (hr : ∀ᶠ m in F, ∃ hu : 0 < u m, 0 < l m ∧
      ∀ P : ℝ[X], P ≠ 0 → P.natDegree < d m →
        0 < contactMoment hu (P^2) ∧
        l m ≤ contactMoment hu (X * P^2) / contactMoment hu (P^2))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in F, (d m : ℝ) * l m < HardEdge.firstBesselJ1Zero^2/4 + ε := by
  let C := HardEdge.firstBesselJ1Zero^2/4
  let root (m : ι) := HardEdge.scaledLaguerreFirstZero (d m)
  let ξ (m : ι) := root m / (d m : ℝ)
  let ν (m : ι) := contactFrequency (u m)
  have hd2 := hd.eventually (eventually_ge_atTop (2 : ℕ))
  have hrc : Tendsto root F (𝓝 C) := HardEdge.tendsto_scaledLaguerreFirstZero.comp hd
  have hcast : Tendsto (fun m => (d m : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hd
  have hinv := tendsto_inv_atTop_zero.comp hcast
  have hx : Tendsto ξ F (𝓝 0) := by
    simpa only [ξ, div_eq_mul_inv, mul_zero, Function.comp_apply] using hrc.mul hinv
  have hv : Tendsto ν F (𝓝 0) := by
    have hupp : Tendsto (fun m => Real.pi * (d m : ℝ)⁻¹) F (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using hinv.const_mul Real.pi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
    · filter_upwards [hr] with m hm
      obtain ⟨hu, _, _⟩ := hm
      exact (contactFrequency_pos hu).le
    · filter_upwards [hr, hd2] with m hm hdm
      obtain ⟨hu, hl, hm⟩ := hm
      rw [← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast (show 0 < d m by omega))]
      rw [mul_comm]
      exact (contactFrequency_bound_of_rayleigh hu hl hdm hm).le
  have hden : Tendsto (fun m => 1 - ν m * ξ m) F (𝓝 1) := by
    simpa only [zero_mul, sub_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).sub (hv.mul hx)
  have hdiv : Tendsto (fun m => root m / (1 - ν m * ξ m)) F (𝓝 C) := by
    simpa only [div_one, Pi.div_def] using hrc.div hden (one_ne_zero' ℝ)
  filter_upwards [hr, hd2, hd.eventually HardEdge.eventually_scaledLaguerreFirstZero_isLeast,
    hden.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)), hdiv.eventually (gt_mem_nhds (by linarith : C < C+ε))]
    with m hm hdm hroot hdp hlim
  obtain ⟨hu, hl, hm⟩ := hm
  have hdp' : 0 < 1 - ν m * ξ m := hdp
  have hdmp : 0 < d m := by omega
  have hdmp' : 0 < (d m : ℝ) := by exact_mod_cast hdmp
  have hroot' : (HardEdge.laguerrePolyOne (d m)).IsRoot (ξ m) := by
    have he := hroot.1.2
    rw [HardEdge.laguerreScaled_eq hdmp, div_eq_zero_iff] at he
    rw [IsRoot, HardEdge.eval_laguerrePolyOne]
    exact he.resolve_right (by positivity)
  have hb := contact_hardEdge_lower_node_bound hu hl.le hdmp hroot' hm
  have hbs : (d m : ℝ) * l m ≤ root m / (1 - ν m * ξ m) := by
    apply (le_div_iff₀ hdp').2
    have ht := mul_le_mul_of_nonneg_left hb hdmp'.le
    rwa [← mul_assoc, show (d m : ℝ) * ξ m = root m by
      dsimp [ξ]; field_simp] at ht
  exact hbs.trans_lt hlim

end ResetSpan
