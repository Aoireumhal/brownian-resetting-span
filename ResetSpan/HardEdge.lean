import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The Laguerre hard edge

We use the entire power series for the order-one Bessel function. In the
hard-edge variable the factor vanishing at the origin is divided out.
-/

namespace ResetSpan.HardEdge

open Filter Finset Set
open scoped Topology

/-- Coefficient of the normalized Laguerre series after rescaling its argument. -/
noncomputable def weight (n k : ℕ) : ℝ :=
  ∏ i ∈ range k, max 0 (1 - (i : ℝ) / n)

/-- The terms of the entire hard-edge power series. -/
noncomputable def term (x : ℝ) (k : ℕ) : ℝ :=
  (-x) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))

/-- The Bessel series with the leading factor removed and argument rescaled. -/
noncomputable def kernel (x : ℝ) : ℝ := ∑' k : ℕ, term x k

/-- The order-one Bessel function of the first kind. -/
noncomputable def besselJ1 (t : ℝ) : ℝ := (t / 2) * kernel (t ^ 2 / 4)

/-- The polynomial L_n^(1)(x/n)/(n+1) in falling-product form. -/
noncomputable def laguerreScaled (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), weight n k * term x k

theorem weight_nonneg (n k : ℕ) : 0 ≤ weight n k := by
  unfold weight
  exact prod_nonneg fun _ _ => le_max_left _ _

theorem weight_le_one (n k : ℕ) : weight n k ≤ 1 := by
  unfold weight
  apply prod_le_one₀
  · intro i _
    exact le_max_left _ _
  · intro i _
    exact max_le (by norm_num) (sub_le_self _ (by positivity))

theorem weight_eq_zero {n k : ℕ} (hn : n ≠ 0) (hk : n < k) : weight n k = 0 := by
  unfold weight
  apply prod_eq_zero (Finset.mem_range.mpr hk)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp [hn']

theorem tendsto_weight (k : ℕ) : Tendsto (fun n : ℕ => weight n k) atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi := tendsto_inv_atTop_zero.comp hn
  have hfactor (i : ℕ) :
      Tendsto (fun n : ℕ => max 0 (1 - (i : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv, mul_zero, sub_zero, max_eq_right (zero_le_one' ℝ)] using
      (tendsto_const_nhds.max (tendsto_const_nhds.sub (tendsto_const_nhds.mul hi)) :
        Tendsto (fun n : ℕ => max (0 : ℝ) (1 - (i : ℝ) * (n : ℝ)⁻¹))
          atTop (𝓝 (max 0 (1 - (i : ℝ) * 0))))
  simpa [weight] using tendsto_finsetProd (range k) (fun i _ => hfactor i)

private theorem norm_term_bound {R x : ℝ} (h : |x| ≤ R) (k : ℕ) :
    ‖term x k‖ ≤ R ^ k / k.factorial := by
  have hp : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hq : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k + 1)
  have hr : 0 ≤ R := (abs_nonneg x).trans h
  rw [term, norm_div, norm_pow, norm_neg, Real.norm_eq_abs x,
    Real.norm_eq_abs (_ * _), abs_of_pos (mul_pos hp (zero_lt_one.trans_le hq)),
    ← div_div]
  apply le_trans (div_le_self (by positivity : 0 ≤ |x| ^ k / k.factorial) hq)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h _) hp.le

theorem summable_term (x : ℝ) : Summable (term x) :=
  (Real.summable_pow_div_factorial |x|).of_norm_bounded (fun k => norm_term_bound le_rfl k)

private theorem laguerreScaled_eq_tsum {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    laguerreScaled n x = ∑' k : ℕ, weight n k * term x k := by
  symm
  apply tsum_eq_sum
  intro k hk
  rw [weight_eq_zero hn (by simpa [Finset.mem_range] using hk), zero_mul]

/-- Locally uniform Mehler–Heine convergence, written on closed centered intervals. -/
theorem laguerreScaled_uniform (R : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |x| ≤ R → |laguerreScaled n x - kernel x| < ε := by
  let majorant : ℕ → ℝ := fun k => R ^ k / k.factorial
  by_cases hR : 0 ≤ R
  · have hsum : Summable majorant := Real.summable_pow_div_factorial R
    have hbound (n k : ℕ) : 0 ≤ 1 - weight n k ∧ 1 - weight n k ≤ 1 :=
      ⟨sub_nonneg.mpr (weight_le_one n k), sub_le_self _ (weight_nonneg n k)⟩
    have hlim : Tendsto (fun n : ℕ => ∑' k, (1 - weight n k) * majorant k)
        atTop (𝓝 0) := by
      have ht := tendsto_tsum_of_dominated_convergence hsum
        (f := fun n k => (1 - weight n k) * majorant k) (g := fun _ => 0)
        (fun k => by simpa using
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_weight k)).mul_const (majorant k))
        (Eventually.of_forall fun n k => by
          have hm : 0 ≤ majorant k := by dsimp [majorant]; positivity
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hbound n k).1 hm)]
          exact mul_le_of_le_one_left hm (hbound n k).2)
      simpa using ht
    filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_gt_atTop (0 : ℕ)]
      with n hn hpos x hx
    rw [laguerreScaled_eq_tsum hpos.ne', kernel]
    have hw : Summable (fun k => weight n k * term x k) :=
      (Real.summable_pow_div_factorial R).of_norm_bounded fun k => by
        rw [norm_mul, Real.norm_eq_abs (weight n k), abs_of_nonneg (weight_nonneg n k)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le_one n k)).trans
          (norm_term_bound hx k)
    rw [← hw.tsum_sub (summable_term x)]
    have hpoint (k : ℕ) :
        ‖weight n k * term x k - term x k‖ ≤ (1 - weight n k) * majorant k := by
      rw [show weight n k * term x k - term x k = -(1 - weight n k) * term x k by ring,
        norm_mul, norm_neg, Real.norm_eq_abs (1 - weight n k), abs_of_nonneg (hbound n k).1]
      exact mul_le_mul_of_nonneg_left (norm_term_bound hx k) (hbound n k).1
    have herror : Summable (fun k => ‖weight n k * term x k - term x k‖) :=
      hsum.of_norm_bounded fun k => by
        rw [norm_norm]
        exact (hpoint k).trans (mul_le_of_le_one_left (by dsimp [majorant]; positivity) (hbound n k).2)
    have hmajor : Summable (fun k => (1 - weight n k) * majorant k) :=
      hsum.of_norm_bounded fun k => by
        have hm : 0 ≤ majorant k := by dsimp [majorant]; positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hbound n k).1 hm)]
        exact mul_le_of_le_one_left hm (hbound n k).2
    exact (norm_tsum_le_tsum_norm herror).trans_lt
      ((herror.tsum_le_tsum hpoint hmajor).trans_lt hn)
  · exact Eventually.of_forall fun _ x hx => False.elim (hR ((abs_nonneg x).trans hx))

private noncomputable def seriesTerm (b : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  x ^ k / ((k.factorial : ℝ) * ((k + b).factorial : ℝ))

private theorem abs_seriesTerm_le {b : ℕ} {x R : ℝ} (h : |x| ≤ R) (k : ℕ) :
    ‖seriesTerm b x k‖ ≤ R ^ k / k.factorial := by
  have hp : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hq : (1 : ℝ) ≤ ((k + b).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k + b)
  rw [seriesTerm, norm_div, norm_pow, Real.norm_eq_abs x, Real.norm_eq_abs (_ * _),
    abs_of_pos (mul_pos hp (zero_lt_one.trans_le hq)),
    ← div_div]
  apply le_trans (div_le_self (by positivity : 0 ≤ |x| ^ k / k.factorial) hq)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h _) hp.le

private theorem seriesTerm_summable (b : ℕ) (x : ℝ) : Summable (seriesTerm b x) :=
  (Real.summable_pow_div_factorial |x|).of_norm_bounded (abs_seriesTerm_le le_rfl)

private theorem seriesTerm_step (b k : ℕ) (x : ℝ) :
    seriesTerm b x (k + 1) =
      seriesTerm b x k * (x / ((k + 1 : ℕ) * (k + b + 1 : ℕ) : ℝ)) := by
  simp only [seriesTerm, show k + 1 + b = k + b + 1 by omega,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [div_mul_div_comm]
  congr 1
  ring

private theorem seriesTerm_tail_antitone (b d : ℕ) (hd : 2 ≤ d) {x : ℝ}
    (hx : x ∈ Set.Icc 0 4) : Antitone (fun k : ℕ => seriesTerm b x (k + d)) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [show k + 1 + d = k + d + 1 by omega, seriesTerm_step]
  apply mul_le_of_le_one_right (by unfold seriesTerm; positivity [hx.1])
  have h₁ : (3 : ℝ) ≤ ((k + d + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ k + d + 1 by omega)
  have h₂ : (3 : ℝ) ≤ ((k + d + b + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ k + d + b + 1 by omega)
  apply (div_le_one (by positivity : 0 < ((k + d + 1 : ℕ) * (k + d + b + 1 : ℕ) : ℝ))).2
  nlinarith [hx.2]

private theorem tail_sign (b d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : x ∈ Set.Icc 0 4) :
    0 ≤ ∑' k : ℕ, (-1 : ℝ) ^ k * seriesTerm b x (k + d) := by
  have hs : Summable (fun k : ℕ => seriesTerm b x (k + d)) :=
    (summable_nat_add_iff d).2 (seriesTerm_summable _ _)
  simpa using (seriesTerm_tail_antitone b d hd hx).alternating_series_le_tendsto
    hs.tendsto_alternating_series_tsum 0

private theorem seriesTerm_neg (b : ℕ) (x : ℝ) (k : ℕ) :
    seriesTerm b (-x) k = (-1 : ℝ) ^ k * seriesTerm b x k := by
  unfold seriesTerm
  rw [← mul_div_assoc, ← mul_pow, neg_one_mul]

private theorem kernel_four_neg : kernel 4 < 0 := by
  unfold kernel
  rw [← (summable_term 4).sum_add_tsum_nat_add 5]
  have ht : (∑' k : ℕ, term 4 (k + 5)) ≤ 0 := by
    have heq (k : ℕ) : term 4 (k + 5) = -((-1 : ℝ) ^ k * seriesTerm 1 4 (k + 5)) := by
      change seriesTerm 1 (-4) (k + 5) = _
      rw [seriesTerm_neg, pow_add]
      norm_num
    simp_rw [heq, tsum_neg]
    exact neg_nonpos.mpr (tail_sign 1 5 (by decide) (by norm_num [Set.mem_Icc]))
  have hsum : ∑ k ∈ range 5, term 4 k < 0 := by
    norm_num [Finset.sum_range_succ, term, Nat.factorial]
  linarith

private theorem kernel_zero : kernel 0 = 1 := by
  rw [kernel, tsum_eq_single 0]
  · norm_num [term, Nat.factorial]
  · intro k hk
    simp [term, zero_pow hk]

set_option maxHeartbeats 1500000 in
private theorem hasDerivAt_kernel {x : ℝ} (hx : x ∈ Set.Icc 0 4) :
    HasDerivAt kernel (∑' k : ℕ, -seriesTerm 2 (-x) k) x := by
  have h0 : Summable (fun k : ℕ => term 0 (k + 1)) :=
    (summable_nat_add_iff 1).2 (summable_term 0)
  have heq : kernel = fun x : ℝ => 1 + ∑' k : ℕ, term x (k + 1) := by
    funext y
    rw [kernel, ← (summable_term y).sum_add_tsum_nat_add 1]
    simp [term, Nat.factorial]
  rw [heq]
  apply HasDerivAt.const_add
  refine hasDerivAt_tsum_of_isPreconnected (g := fun k y => term y (k + 1))
    (g' := fun k y => -seriesTerm 2 (-y) k) (Real.summable_pow_div_factorial 5)
    (isOpen_Ioo (a := (-5 : ℝ)) (b := 5)) (convex_Ioo _ _).isPreconnected
    (fun k y hy => ?_) (fun k y hy => ?_) (show (0 : ℝ) ∈ Set.Ioo (-5) 5 by norm_num)
    h0 (by exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  · have hp : HasDerivAt (fun z : ℝ => -z) (-1) y := (hasDerivAt_id y).neg
    have hder : HasDerivAt (fun z => term z (k + 1))
        (((k + 1 : ℕ) : ℝ) * (-y) ^ (k + 1 - 1) * -1 /
          ((↑(k + 1).factorial : ℝ) * ↑(k + 2).factorial)) y :=
      (hp.pow (k + 1)).div_const _
    convert hder using 1
    simp only [seriesTerm, Nat.add_sub_cancel, Nat.factorial_succ k, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h1]
  · rw [norm_neg]
    exact abs_seriesTerm_le (by simpa using abs_le.mpr ⟨hy.1.le, hy.2.le⟩) k

private theorem kernel_deriv_lt {x : ℝ} (hx' : x ∈ Set.Icc 0 4) :
    deriv kernel x < -(1 / 20) := by
  rw [(hasDerivAt_kernel hx').deriv, tsum_neg]
  rw [neg_lt_neg_iff]
  rw [← (seriesTerm_summable 2 (-x)).sum_add_tsum_nat_add 4]
  have ht : 0 ≤ ∑' k : ℕ, seriesTerm 2 (-x) (k + 4) := by
    simpa only [seriesTerm_neg, pow_add, show (-1 : ℝ) ^ 4 = 1 by norm_num, mul_one] using
      tail_sign 2 4 (by decide) hx'
  have hsum : 1 / 20 < ∑ k ∈ range 4, seriesTerm 2 (-x) k := by
    norm_num [Finset.sum_range_succ, seriesTerm, Nat.factorial]
    nlinarith [hx'.1, hx'.2, sq_nonneg (x - 4),
      mul_nonneg (show 0 ≤ x ^ 2 by positivity) (show 0 ≤ 4 - x by linarith [hx'.2])]
  linarith

private theorem kernel_continuousOn : ContinuousOn kernel (Set.Icc 0 4) :=
  fun _ hx => (hasDerivAt_kernel hx).continuousAt.continuousWithinAt

private theorem kernel_strictAntiOn : StrictAntiOn kernel (Set.Icc 0 4) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) kernel_continuousOn fun _ hx =>
    (kernel_deriv_lt (interior_subset hx)).trans (by norm_num)

private theorem exists_kernel_zero :
    ∃ r : ℝ, 0 < r ∧ r < 4 ∧ kernel r = 0 := by
  have hz : (0 : ℝ) ∈ Set.Icc (kernel 4) (kernel 0) :=
    ⟨kernel_four_neg.le, by rw [kernel_zero]; norm_num⟩
  obtain ⟨r, hr, hroot⟩ := intermediate_value_Icc' (by norm_num) kernel_continuousOn hz
  refine ⟨r, lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_, hroot⟩
  · rintro rfl
    rw [kernel_zero] at hroot
    norm_num at hroot
  · rintro rfl
    exact kernel_four_neg.ne hroot

/-- The first zero of the Bessel kernel in the hard-edge variable. -/
noncomputable def firstKernelZero : ℝ := Classical.choose exists_kernel_zero

theorem firstKernelZero_spec :
    0 < firstKernelZero ∧ firstKernelZero < 4 ∧ kernel firstKernelZero = 0 :=
  Classical.choose_spec exists_kernel_zero

/-- The first strictly positive zero of the order-one Bessel function. -/
noncomputable def firstBesselJ1Zero : ℝ := 2 * Real.sqrt firstKernelZero

theorem firstBesselJ1Zero_sq_div_four :
    firstBesselJ1Zero ^ 2 / 4 = firstKernelZero := by
  unfold firstBesselJ1Zero
  rw [mul_pow, Real.sq_sqrt firstKernelZero_spec.1.le]
  ring

theorem firstBesselJ1Zero_isLeast :
    IsLeast {t : ℝ | 0 < t ∧ besselJ1 t = 0} firstBesselJ1Zero := by
  have hp : 0 < firstBesselJ1Zero := by
    unfold firstBesselJ1Zero
    exact mul_pos (by norm_num) (Real.sqrt_pos.2 firstKernelZero_spec.1)
  refine ⟨⟨hp, by simp [besselJ1, firstBesselJ1Zero_sq_div_four, firstKernelZero_spec.2.2]⟩, ?_⟩
  intro t ht
  rcases ht with ⟨ht, hz⟩
  by_contra! hc
  have hlt : t ^ 2 / 4 < firstKernelZero := by
    rw [← firstBesselJ1Zero_sq_div_four]
    gcongr
  have hk : 0 < kernel (t ^ 2 / 4) := by
    rw [← firstKernelZero_spec.2.2]
    exact kernel_strictAntiOn ⟨by positivity, hlt.le.trans firstKernelZero_spec.2.1.le⟩
      ⟨firstKernelZero_spec.1.le, firstKernelZero_spec.2.1.le⟩ hlt
  exact (mul_pos (by positivity : 0 < t / 2) hk).ne' hz

/-- Infimum of the positive zeros of the degree-`n` scaled Laguerre polynomial. -/
noncomputable def scaledLaguerreFirstZero (n : ℕ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ laguerreScaled n x = 0}

theorem continuous_laguerreScaled (n : ℕ) : Continuous (laguerreScaled n) := by
  unfold laguerreScaled term
  fun_prop

private theorem laguerre_root_bracket {r s : ℝ} (hr : 0 < r) (hrz : r < firstKernelZero)
    (hsz : firstKernelZero < s) (hs : s ≤ 4) :
    ∀ᶠ n : ℕ in atTop, r ≤ scaledLaguerreFirstZero n ∧ scaledLaguerreFirstZero n ≤ s ∧
      IsLeast {x : ℝ | 0 < x ∧ laguerreScaled n x = 0} (scaledLaguerreFirstZero n) := by
  have hzero := firstKernelZero_spec
  have hzmem : firstKernelZero ∈ Set.Icc (0 : ℝ) 4 := ⟨hzero.1.le, hzero.2.1.le⟩
  have hrmem : r ∈ Set.Icc (0 : ℝ) 4 := ⟨hr.le, hrz.le.trans hzero.2.1.le⟩
  have hsmem : s ∈ Set.Icc (0 : ℝ) 4 := ⟨hzero.1.le.trans hsz.le, hs⟩
  have hkr : 0 < kernel r := hzero.2.2 ▸ kernel_strictAntiOn hrmem hzmem hrz
  have hks : kernel s < 0 := hzero.2.2 ▸ kernel_strictAntiOn hzmem hsmem hsz
  have hm : 0 < min (kernel r) (-kernel s) := lt_min hkr (neg_pos.mpr hks)
  filter_upwards [laguerreScaled_uniform 4 _ hm] with n hn
  have hpos (x : ℝ) (hx : x ∈ Set.Icc 0 r) : 0 < laguerreScaled n x := by
    have hx' : x ∈ Set.Icc (0 : ℝ) 4 := ⟨hx.1, hx.2.trans hrmem.2⟩
    have hxr := kernel_strictAntiOn.antitoneOn hx' hrmem hx.2
    have he := abs_lt.mp (hn x (by rw [abs_of_nonneg hx.1]; exact hx'.2))
    have hmin : min (kernel r) (-kernel s) ≤ kernel r := min_le_left _ _
    linarith [he.1]
  have hneg : laguerreScaled n s < 0 := by
    have he := (abs_lt.mp (hn s (by rwa [abs_of_nonneg hsmem.1]))).2
    have hmin : min (kernel r) (-kernel s) ≤ -kernel s := min_le_right _ _
    linarith
  have hrs : r ≤ s := hrz.le.trans hsz.le
  have hIVT := intermediate_value_Icc' hrs (continuous_laguerreScaled n).continuousOn
    (show (0 : ℝ) ∈ Set.Icc (laguerreScaled n s) (laguerreScaled n r) from
      ⟨hneg.le, (hpos r ⟨hr.le, le_rfl⟩).le⟩)
  let roots := (Set.Icc r s) ∩ (laguerreScaled n ⁻¹' {0})
  have hcomp : IsCompact roots :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage (continuous_laguerreScaled n))
  obtain ⟨v, hv⟩ := hcomp.exists_isLeast hIVT
  have hv_pos : 0 < v := hr.trans_le hv.1.1.1
  have hleast : IsLeast {x : ℝ | 0 < x ∧ laguerreScaled n x = 0} v := by
    refine ⟨⟨hv_pos, hv.1.2⟩, ?_⟩
    intro x hx
    rcases hx with ⟨hx_pos, hx_root⟩
    by_cases hxs : x ≤ s
    · have hxr : r ≤ x := by
        by_contra! hxr
        exact (hpos x ⟨hx_pos.le, hxr.le⟩).ne' hx_root
      exact hv.2 ⟨⟨hxr, hxs⟩, hx_root⟩
    · exact hv.1.1.2.trans (le_of_not_ge hxs)
  have heq : scaledLaguerreFirstZero n = v := hleast.csInf_eq
  rw [heq]
  exact ⟨hv.1.1.1, hv.1.1.2, hleast⟩

/-- For sufficiently large degrees the infimum is attained at a positive zero. -/
theorem eventually_scaledLaguerreFirstZero_isLeast :
    ∀ᶠ n : ℕ in atTop,
      IsLeast {x : ℝ | 0 < x ∧ laguerreScaled n x = 0} (scaledLaguerreFirstZero n) := by
  have h := firstKernelZero_spec
  filter_upwards [laguerre_root_bracket (r := firstKernelZero / 2) (s := 4)
    (by linarith [h.1]) (by linarith [h.1]) h.2.1 le_rfl] with n hn
  exact hn.2.2

/-- The smallest positive Laguerre zero, multiplied by its degree, converges
to one quarter of the square of the first positive order-one Bessel zero. -/
theorem tendsto_scaledLaguerreFirstZero :
    Tendsto scaledLaguerreFirstZero atTop (𝓝 (firstBesselJ1Zero ^ 2 / 4)) := by
  rw [firstBesselJ1Zero_sq_div_four, Metric.tendsto_nhds]
  intro ε hε
  let z := firstKernelZero
  have hz := firstKernelZero_spec
  let δ := min (ε / 2) (min (z / 2) ((4 - z) / 2))
  have hδ : 0 < δ := by
    dsimp [δ, z]
    have := hz.1
    have := hz.2.1
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hδz : δ ≤ z / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ (4 - z) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [laguerre_root_bracket (r := z - δ) (s := z + δ)
    (by dsimp [z] at *; linarith [hz.1]) (by dsimp [z]; linarith)
    (by dsimp [z]; linarith) (by dsimp [z] at *; linarith [hz.2.1])] with n hn
  rw [Real.dist_eq, abs_lt]
  exact ⟨by dsimp [z] at *; linarith [hn.1], by dsimp [z] at *; linarith [hn.2.1]⟩

private theorem weight_error_le (n k : ℕ) :
    1 - weight n k ≤ (k : ℝ)^2 / n := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    have h₁ : 0 ≤ (k : ℝ) / n := by positivity
    have h₂ : 0 ≤ 1 - max 0 (1 - (k : ℝ) / n) :=
      sub_nonneg.mpr (max_le zero_le_one (sub_le_self _ h₁))
    have h₃ : 1 - max 0 (1 - (k : ℝ) / n) ≤ (k : ℝ) / n := by
      linarith [le_max_right (0 : ℝ) (1 - (k : ℝ) / n)]
    rw [weight, prod_range_succ, ← weight]
    calc
      _ = (1 - weight n k) + weight n k * (1 - max 0 (1 - (k : ℝ) / n)) := by ring
      _ ≤ (k : ℝ)^2 / n + (k : ℝ) / n :=
        add_le_add ih ((mul_le_of_le_one_left h₂ (weight_le_one n k)).trans h₃)
      _ ≤ _ := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- An explicit uniform error bound for the Mehler–Heine formula on the first-zero interval. -/
theorem laguerreScaled_error_le {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : |x| ≤ 4) :
    |laguerreScaled n x - kernel x| ≤ (∑' k : ℕ, (16 : ℝ)^k / k.factorial) / n := by
  let majorant : ℕ → ℝ := fun k => (16 : ℝ)^k / k.factorial / n
  have hsum : Summable majorant := (Real.summable_pow_div_factorial 16).div_const _
  have hw : Summable (fun k => weight n k * term x k) :=
    (Real.summable_pow_div_factorial 4).of_norm_bounded fun k => by
      rw [norm_mul, Real.norm_eq_abs (weight n k), abs_of_nonneg (weight_nonneg n k)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le_one n k)).trans
        (norm_term_bound hx k)
  have hpoint (k : ℕ) : ‖weight n k * term x k - term x k‖ ≤ majorant k := by
    have hnon := sub_nonneg.mpr (weight_le_one n k)
    have hk : (k : ℝ) ≤ (2 : ℝ)^k := by exact_mod_cast k.lt_two_pow_self.le
    have hk' : (k : ℝ)^2 ≤ (4 : ℝ)^k := calc
      _ ≤ ((2 : ℝ)^k)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk _
      _ = _ := by rw [← pow_mul, mul_comm k, pow_mul]; norm_num
    rw [show weight n k * term x k - term x k = -(1 - weight n k) * term x k by ring,
      norm_mul, norm_neg, Real.norm_eq_abs (1 - weight n k), abs_of_nonneg hnon]
    calc
      _ ≤ ((k : ℝ)^2 / n) * (4^k / k.factorial) :=
        mul_le_mul (weight_error_le n k) (norm_term_bound hx k) (norm_nonneg _) (by positivity)
      _ ≤ majorant k := by
        dsimp [majorant]
        rw [show (16 : ℝ)^k = 4^k * 4^k by rw [← mul_pow]; norm_num,
          div_mul_div_comm, div_div, mul_comm (n : ℝ)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hk' (by positivity)) (by positivity)
  have herr : Summable (fun k => ‖weight n k * term x k - term x k‖) :=
    hsum.of_norm_bounded (by simpa only [norm_norm] using hpoint)
  rw [laguerreScaled_eq_tsum hn, kernel, ← hw.tsum_sub (summable_term x),
    ← Real.norm_eq_abs, ← tsum_div_const]
  exact (norm_tsum_le_tsum_norm herr).trans (herr.tsum_le_tsum hpoint hsum)

private theorem kernel_distance_le {x y : ℝ} (hx : x ∈ Set.Icc 0 4) (hy : y ∈ Set.Icc 0 4) :
    |x - y| ≤ 20 * |kernel x - kernel y| := by
  have hordered {a b : ℝ} (ha : a ∈ Set.Icc 0 4) (hb : b ∈ Set.Icc 0 4) (hab : a < b) :
      |a - b| ≤ 20 * |kernel a - kernel b| := by
    have hs : Set.Icc a b ⊆ Set.Icc 0 4 := fun _ t => ⟨ha.1.trans t.1, t.2.trans hb.2⟩
    obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope kernel hab (kernel_continuousOn.mono hs)
      (fun t ht => (hasDerivAt_kernel (hs ⟨ht.1.le, ht.2.le⟩)).differentiableAt.differentiableWithinAt)
    have hd := kernel_deriv_lt (hs ⟨hc.1.le, hc.2.le⟩)
    rw [he] at hd
    have hbound := (div_lt_iff₀ (sub_pos.mpr hab)).1 hd
    rw [abs_of_nonpos (sub_nonpos.mpr hab.le),
      abs_of_nonneg (sub_nonneg.mpr (kernel_strictAntiOn ha hb hab).le)]
    linarith
  rcases lt_trichotomy x y with h | rfl | h
  · exact hordered hx hy h
  · simp
  · simpa only [abs_sub_comm] using hordered hy hx h

/-- The scaled smallest Laguerre zero differs from its hard-edge limit by at most C/n,
with an explicit constant independent of degree. -/
theorem scaledLaguerreFirstZero_error :
    ∀ᶠ n : ℕ in atTop,
      |scaledLaguerreFirstZero n - firstBesselJ1Zero ^ 2 / 4| ≤
        (20 * ∑' k : ℕ, (16 : ℝ)^k / k.factorial) / n := by
  rw [firstBesselJ1Zero_sq_div_four]
  have hz := firstKernelZero_spec
  filter_upwards [laguerre_root_bracket (r := firstKernelZero / 2) (s := 4)
    (by linarith [hz.1]) (by linarith [hz.1]) hz.2.1 le_rfl, eventually_gt_atTop (0 : ℕ)]
    with n hn hnp
  have hmem : scaledLaguerreFirstZero n ∈ Set.Icc 0 4 := ⟨hn.2.2.1.1.le, hn.2.1⟩
  have hdist := kernel_distance_le hmem ⟨hz.1.le, hz.2.1.le⟩
  have hb := laguerreScaled_error_le hnp.ne'
    (x := scaledLaguerreFirstZero n) (by rw [abs_of_nonneg hmem.1]; exact hmem.2)
  have hnzero : laguerreScaled n (scaledLaguerreFirstZero n) = 0 := hn.2.2.1.2
  rw [hnzero, zero_sub, abs_neg] at hb
  rw [hz.2.2, sub_zero] at hdist
  exact hdist.trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hb (by norm_num))

end ResetSpan.HardEdge
