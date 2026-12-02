import ResetSpan.CenterBound

/-!
# Leading lower coefficient for the resetting span

For any positive relative tolerance ε, the ratio D_m / m² is at least
(1 - ε) / (3 log 10) as soon as m ≥ 2 and m ≥ 2 / ε².
The threshold makes the asymptotic lower estimate effective.
Run `lake build` and then `lake env lean Asymptotic.lean`.
-/

namespace ResetSpan
open Filter

theorem normalized_span_lower_of_threshold (m : ℕ) (hm : 2 ≤ m)
    (ε : ℝ) (he : 0 < ε) (ht : 2 / ε ^ 2 ≤ (m : ℝ)) :
    (1 - ε) / (3 * Real.log 10) ≤ minimalSpan m / (m : ℝ) ^ 2 := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have mp : 0 < (m : ℝ) := by linarith
  have h2 : (2 : ℝ) ≤ (m : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos he)).mp ht
  have prod := mul_le_mul_of_nonneg_right h2 mp.le
  have sqbound : (m : ℝ) + 1 ≤ (ε * (m : ℝ)) ^ 2 := by nlinarith only [prod, hm']
  have root : Real.sqrt ((m : ℝ) + 1) ≤ ε * (m : ℝ) :=
    (Real.sqrt_le_iff).2 ⟨mul_nonneg he.le mp.le, sqbound⟩
  have den : 0 < 3 * Real.log 10 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  apply (le_div_iff₀ (sq_pos_of_pos mp)).2
  apply le_trans _ (minimalSpan_center_lower m hm)
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right den]
  nlinarith only [mul_le_mul_of_nonneg_left root mp.le, mp.le]

/-- D_m / m² eventually exceeds any relative lower approximation to 1/(3 log 10). -/
theorem normalized_span_eventually_lower (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (1 - ε) / (3 * Real.log 10) ≤ minimalSpan m / (m : ℝ) ^ 2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / ε ^ 2)
  filter_upwards [eventually_ge_atTop (max 2 N)] with m hm
  have hn : N ≤ m := (Nat.le_max_right _ _).trans hm
  exact normalized_span_lower_of_threshold m ((Nat.le_max_left _ _).trans hm) ε he
    (hN.le.trans (by exact_mod_cast hn))

/-- The explicit asymptotic lower coefficient, without assuming convergence of the ratio. -/
theorem normalized_span_liminf :
    1 / (3 * Real.log 10) ≤ liminf (fun m : ℕ => minimalSpan m / (m : ℝ) ^ 2) atTop := by
  have den : 0 < 3 * Real.log 10 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have upper : ∀ᶠ m : ℕ in atTop, minimalSpan m / (m : ℝ) ^ 2 ≤ 200000 := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < (m : ℝ)))).2
    apply le_trans (center_span_bounds m hm).2
    nlinarith only [hm']
  have lower := normalized_span_eventually_lower 1 (by norm_num)
  apply (le_liminf_iff' (isCoboundedUnder_ge_of_eventually_le atTop upper)
    (show atTop.IsBoundedUnder (· ≥ ·) (fun m : ℕ => minimalSpan m / (m : ℝ)^2) from ⟨_,lower⟩)).2
  intro y hy
  have pos : 0 < 1 - y * (3 * Real.log 10) := sub_pos.mpr ((lt_div_iff₀ den).mp hy)
  have h := normalized_span_eventually_lower _ pos
  simpa only [sub_sub_cancel, mul_div_cancel_right₀ _ den.ne'] using h

#print axioms normalized_span_liminf
#print axioms normalized_span_lower_of_threshold
#print axioms normalized_span_eventually_lower
end ResetSpan
