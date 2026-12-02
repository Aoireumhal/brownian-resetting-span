import ResetSpan.LaguerreRecurrence
import ResetSpan.LaguerreEdge

/-! The largest real zero of the parameter-one Laguerre polynomial. -/

noncomputable section
open Finset Set Filter Polynomial
open scoped Topology
namespace ResetSpan.HardEdge

def signedLaguerre (n : ℕ) (x : ℝ) : ℝ := (-1:ℝ)^n * (laguerrePolyOne n).eval x

theorem signedLaguerre_zero (x : ℝ) : signedLaguerre 0 x = 1 := by
  simp [signedLaguerre,eval_laguerrePolyOne,laguerreOne]

theorem signedLaguerre_one (x : ℝ) : signedLaguerre 1 x = x-2 := by
  norm_num [signedLaguerre,eval_laguerrePolyOne,laguerreOne,sum_range_succ,Nat.choose]
  ring

theorem signedLaguerre_rec (n : ℕ) (x : ℝ) :
    ((n:ℝ)+2) * signedLaguerre (n+2) x =
    (x-2*((n:ℝ)+2))*signedLaguerre (n+1) x - ((n:ℝ)+2)*signedLaguerre n x := by
  have h := congrArg (Polynomial.eval x) (laguerrePolyOne_recurrence n)
  simp only [eval_mul,eval_C,eval_sub,eval_X] at h
  simp only [signedLaguerre,pow_add,pow_one]
  linear_combination (-1:ℝ)^n * h

private theorem positive_above_row_bound (n : ℕ) (x : ℝ) (hx : 4*(n:ℝ) ≤ x) :
    0 < signedLaguerre n x := by
  -- One additional row requires the corresponding additional unit of slack.
  have aux (j : ℕ) (hx' : 4*((j:ℝ)+1) ≤ x) :
      0 < signedLaguerre j x ∧ signedLaguerre j x ≤ signedLaguerre (j+1) x := by
    induction j with
    | zero => rw [signedLaguerre_zero,signedLaguerre_one]; constructor <;> norm_num at *; linarith
    | succ j ih =>
      push_cast at hx' ⊢
      obtain ⟨hp,hle⟩ := ih (by linarith)
      have hp' := hp.trans_le hle
      have hr := signedLaguerre_rec j x
      refine ⟨hp', ?_⟩
      have pos : 0 < (j:ℝ)+2 := by positivity
      apply (mul_le_mul_iff_right₀ pos).mp
      nlinarith only [hr,mul_nonneg (show 0 ≤ x-4*((j:ℝ)+2) by linarith) hp'.le,
        mul_le_mul_of_nonneg_left hle pos.le]
  cases n with
  | zero => rw [signedLaguerre_zero]; norm_num
  | succ n =>
    obtain ⟨hp,hle⟩ := aux n (by exact_mod_cast hx)
    exact hp.trans_le hle

/-- Largest real root; its existence in positive degree is proved below. -/
def largestLaguerreZero (n : ℕ) : ℝ :=
  sSup {x : ℝ | signedLaguerre n x = 0}

private theorem signed_cont (n : ℕ) : Continuous (signedLaguerre n) :=
  continuous_const.mul (laguerrePolyOne n).continuous

theorem positive_after_root {n : ℕ} {r : ℝ}
    (hm : IsGreatest {x : ℝ | signedLaguerre n x = 0} r) {x : ℝ} (hx : r < x) :
    0 < signedLaguerre n x := by
  by_contra! h
  let y := max x (4*(n:ℝ))
  have hp := positive_above_row_bound n y (le_max_right _ _)
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (le_max_left x (4*(n:ℝ)))
    (signed_cont n).continuousOn (show (0:ℝ) ∈ Icc (signedLaguerre n x) (signedLaguerre n y)
      from ⟨h,hp.le⟩)
  exact (hx.trans_le hz.1).not_ge (hm.2 he)

theorem largestLaguerreZero_spec (n : ℕ) :
    IsGreatest {x : ℝ | signedLaguerre (n+1) x = 0} (largestLaguerreZero (n+1)) ∧
    0 < largestLaguerreZero (n+1) ∧ largestLaguerreZero (n+1) < 4*((n:ℝ)+1) ∧
    (n ≠ 0 → largestLaguerreZero n < largestLaguerreZero (n+1)) ∧
    0 < signedLaguerre n (largestLaguerreZero (n+1)) := by
  induction n with
  | zero =>
    have h : IsGreatest {x : ℝ | signedLaguerre 1 x = 0} 2 := by
      constructor
      · change signedLaguerre 1 2 = 0
        rw [signedLaguerre_one]; norm_num
      · intro x hx
        change signedLaguerre 1 x = 0 at hx
        rw [signedLaguerre_one] at hx
        linarith
    have h' : largestLaguerreZero 1 = 2 := h.csSup_eq
    rw [show 0+1 = 1 by rfl,h']
    exact ⟨h,by norm_num,by norm_num,by simp,by rw [signedLaguerre_zero]; norm_num⟩
  | succ n ih =>
    let a := largestLaguerreZero (n+1)
    let b := 4*((n:ℝ)+2)
    have ha : signedLaguerre (n+1) a = 0 := ih.1.1
    have hprev : 0 < signedLaguerre n a := ih.2.2.2.2
    have hneg : signedLaguerre (n+2) a < 0 := by
      have hr := signedLaguerre_rec n a
      rw [ha,mul_zero,zero_sub] at hr
      have hp : 0 < (n:ℝ)+2 := by positivity
      exact neg_of_mul_neg_right (hr.trans_lt (neg_lt_zero.mpr (mul_pos hp hprev))) hp.le
    have hb : 0 < signedLaguerre (n+2) b := positive_above_row_bound _ _ (by dsimp [b]; push_cast; rfl)
    have hab : a ≤ b := by dsimp [a,b]; linarith [ih.2.2.1]
    let S := Icc a b ∩ (signedLaguerre (n+2) ⁻¹' {0})
    have hne : S.Nonempty := intermediate_value_Icc hab (signed_cont _).continuousOn ⟨hneg.le,hb.le⟩
    obtain ⟨r,hr⟩ := (isCompact_Icc.inter_right (isClosed_singleton.preimage (signed_cont _))).exists_isGreatest hne
    have he : signedLaguerre (n+2) r = 0 := hr.1.2
    have har : a < r := lt_of_le_of_ne hr.1.1.1 (fun h => hneg.ne (h ▸ he))
    have hbr : r < b := lt_of_le_of_ne hr.1.1.2 (fun h => hb.ne' (h ▸ he))
    have hg : IsGreatest {x : ℝ | signedLaguerre (n+2) x = 0} r := by
      refine ⟨he,?_⟩
      intro x hx
      by_cases hxa : x < a
      · exact (hxa.trans har).le
      have hxb : x ≤ b := by
        by_contra! hbt
        exact (positive_above_row_bound (n+2) x (by push_cast; exact hbt.le)).ne' hx
      exact hr.2 ⟨⟨le_of_not_gt hxa,hxb⟩,hx⟩
    have hs : largestLaguerreZero (n+2) = r := hg.csSup_eq
    rw [hs]
    exact ⟨hg,ih.2.1.trans har,by push_cast; convert hbr using 1; dsimp [b]; ring,
      (fun _ => har),positive_after_root ih.1 har⟩

private theorem strictly_increasing_roots : StrictMono (fun i : ℕ => largestLaguerreZero (i+1)) :=
  strictMono_nat_of_lt_succ fun i => (largestLaguerreZero_spec (i+1)).2.2.2.1 (by omega)

private theorem positive_at_largest {n j : ℕ} (hj : j<n) :
    0 < signedLaguerre j (largestLaguerreZero n) := by
  cases j with
  | zero => rw [signedLaguerre_zero]; norm_num
  | succ j =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact positive_after_root (largestLaguerreZero_spec j).1 (strictly_increasing_roots (by omega : j<m))

private theorem sum_neighbors (d : ℕ) (A B : ℕ → ℝ) (ha : 0 ≤ A d) (hb : 0 ≤ B 0)
    (h : ∀ i ∈ range d, 2 ≤ A i + B (i+1)) :
    2*(d:ℝ) ≤ ∑ i ∈ range (d+1), (A i + B i) := by
  have h' := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib] at h'
  rw [sum_add_distrib,sum_range_succ (f:=A),sum_range_succ' (f:=B)]
  linarith

private theorem window_root_lower (k d : ℕ) :
    2*((k:ℝ)+1)*(2*((d:ℝ)+1)-1) ≤
      largestLaguerreZero (d+1+(k+1))*((d:ℝ)+1) := by
  let n := d+1+(k+1)
  let r := largestLaguerreZero n
  let q (j : ℕ) := signedLaguerre j r
  let A (i : ℕ) := q (k+i+2) / q (k+i+1)
  let B (i : ℕ) := q (k+i) / q (k+i+1)
  have hp (j : ℕ) (hj : j < n) : 0 < q j := positive_at_largest hj
  have hq : q n = 0 := (largestLaguerreZero_spec (d+1+k)).1.1
  have hpn (j : ℕ) (hj : j ≤ n) : 0 ≤ q j := by
    rcases lt_or_eq_of_le hj with h | rfl
    · exact (hp _ h).le
    · exact hq.ge
  have sums := sum_neighbors d A B
    (div_nonneg (hpn _ (by dsimp [n]; omega)) (hp _ (by dsimp [n]; omega)).le)
    (div_nonneg (hp _ (by dsimp [n]; omega)).le (hp _ (by dsimp [n]; omega)).le) (by
      intro i hi
      have hi' := mem_range.mp hi
      have h1 := hp (k+i+1) (by dsimp [n]; omega)
      have h2 := hp (k+i+2) (by dsimp [n]; omega)
      change 2 ≤ q (k+i+2)/q (k+i+1) + q (k+i+1)/q (k+i+2)
      field_simp
      nlinarith [sq_nonneg (q (k+i+2)-q (k+i+1))])
  have row (i : ℕ) (hi : i ∈ range (d+1)) :
      ((k:ℝ)+1)*(2+(A i+B i)) ≤ r := by
    have hi' := mem_range.mp hi
    have h0 := hp (k+i) (by dsimp [n]; omega)
    have h1 := hp (k+i+1) (by dsimp [n]; omega)
    have h2 := hpn (k+i+2) (by dsimp [n]; omega)
    have hr := signedLaguerre_rec (k+i) r
    change (((k+i:ℕ):ℝ)+2) * q (k+i+2) =
      (r-2*(((k+i:ℕ):ℝ)+2))*q (k+i+1)-(((k+i:ℕ):ℝ)+2)*q (k+i) at hr
    push_cast at hr
    dsimp only [A,B]
    field_simp
    have hi0 : 0 ≤ (i:ℝ)+1 := by positivity
    nlinarith only [hr,mul_nonneg hi0 (by linarith : 0 ≤ 2*q (k+i+1)+q (k+i)+q (k+i+2))]
  have hrows := sum_le_sum row
  rw [← mul_sum,sum_add_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at hrows
  push_cast at hrows
  change _ ≤ r * ((d:ℝ)+1)
  nlinarith only [hrows,mul_le_mul_of_nonneg_left sums (by positivity : 0 ≤ (k:ℝ)+1)]

theorem tendsto_largestLaguerreZero_div :
    Tendsto (fun n : ℕ => largestLaguerreZero n / n) atTop (𝓝 4) := by
  apply LaguerreEdge.tendsto_of_window_bounds
  intro d k
  have ht := largestLaguerreZero_spec (d+k)
  have hnk : d+k+1 = d+1+k := by omega
  rw [hnk] at ht
  constructor
  · cases k with
    | zero => simpa using ht.2.1.le
    | succ k =>
      apply (div_le_iff₀ (by positivity)).2
      simpa only [Nat.cast_succ] using window_root_lower k d
  · push_cast at ht
    linarith [ht.2.2.1]

/-- Least positive zero of the ordinary, unscaled polynomial. -/
def smallestLaguerreZero (n : ℕ) : ℝ := scaledLaguerreFirstZero n / n

theorem eventually_smallestLaguerreZero_spec :
    ∀ᶠ n : ℕ in atTop, IsLeast {x : ℝ | 0 < x ∧ (laguerrePolyOne n).IsRoot x}
      (smallestLaguerreZero n) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_scaledLaguerreFirstZero_isLeast] with n hn h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : (n:ℝ)+1 ≠ 0 := by positivity
  have hr := h.1.2
  rw [laguerreScaled_eq hn,div_eq_zero_iff] at hr
  refine ⟨⟨div_pos h.1.1 hn', ?_⟩,?_⟩
  · rw [IsRoot,eval_laguerrePolyOne]
    exact hr.resolve_right hp
  · rintro x ⟨hx,hrx⟩
    apply (div_le_iff₀ hn').mpr
    apply h.2
    refine ⟨mul_pos hx hn',?_⟩
    rw [laguerreScaled_eq hn,mul_div_cancel_right₀ _ hn'.ne', ← eval_laguerrePolyOne,hrx,zero_div]

theorem largestLaguerreZero_isGreatest (n : ℕ) (hn : 0<n) :
    IsGreatest {x : ℝ | (laguerrePolyOne n).IsRoot x} (largestLaguerreZero n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := (largestLaguerreZero_spec k).1
  simpa [signedLaguerre,IsRoot] using h

theorem firstBesselJ1Zero_mathlib_isLeast :
    IsLeast {t : ℝ | 0<t ∧ Complex.besselJ 1 (t:ℂ) = 0} firstBesselJ1Zero := by
  simpa only [← besselJ1_eq_mathlib, Complex.ofReal_eq_zero] using firstBesselJ1Zero_isLeast

/-- The ratio of the extreme ordinary Laguerre zeros has the target constant. -/
theorem normalized_laguerre_root_span :
    Tendsto (fun n : ℕ => largestLaguerreZero n / smallestLaguerreZero n / (n:ℝ)^2)
      atTop (𝓝 (16 / firstBesselJ1Zero^2)) := by
  have hpos := firstBesselJ1Zero_isLeast.1.1
  have hden : firstBesselJ1Zero^2/4 ≠ 0 := by positivity
  have h := tendsto_largestLaguerreZero_div.div tendsto_scaledLaguerreFirstZero hden
  convert h using 1
  · funext n
    change largestLaguerreZero n / (scaledLaguerreFirstZero n / (n:ℝ)) / (n:ℝ)^2 =
      (largestLaguerreZero n / n) / scaledLaguerreFirstZero n
    by_cases hn : (n:ℝ) = 0
    · simp [hn]
    · by_cases hr : scaledLaguerreFirstZero n = 0
      · simp [hr]
      · field_simp
  · congr 1
    field_simp; ring

end ResetSpan.HardEdge
