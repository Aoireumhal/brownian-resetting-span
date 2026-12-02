import ResetSpan.SlowSplitDivision

noncomputable section
open Polynomial Set Filter
open scoped Topology ContDiff
namespace ResetSpan.Newton

theorem strip_iterated_left {I : Set ℝ} (hI : IsOpen I) {H : ℝ→ℝ→ℝ}
    (hH : ContDiffOn ℝ ∞ H.uncurry (I×ˢuniv)) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ×ℝ => iteratedDeriv n (fun δ => H δ p.2) p.1) (I×ˢuniv) := by
  induction n with
  | zero => exact hH
  | succ n ih =>
    simp_rw [iteratedDeriv_succ]
    exact smooth_left_deriv hI (F := fun t x => iteratedDeriv n (fun s => H s x) t) ih

theorem strip_parameter_jet {I : Set ℝ} (hI : IsOpen I) (hI0 : (0:ℝ)∈I)
    {H : ℝ→ℝ→ℝ} (hH : ContDiffOn ℝ ∞ H.uncurry (I×ˢuniv)) (j : ℕ) (x : ℝ) :
    ContDiffAt ℝ ∞ (fun x => iteratedDeriv j (fun δ => H δ x) 0) x :=
  strip_slice hI (F := fun t y => iteratedDeriv j (fun δ => H δ y) t)
    (strip_iterated_left hI hH j) hI0 x

theorem centeredOffset_injective (k : ℕ) :
    Function.Injective (@centeredOffset k) := by
  intro i j hij
  apply Fin.ext
  unfold centeredOffset at hij
  exact_mod_cast (show (i.val:ℝ) = j.val from sub_left_inj.mp hij)

/-- Smooth factorization after splitting by a positive power of the parameter. -/
theorem extract_centered_split_factor {k r : ℕ} (_hr : 0<r)
    {I : Set ℝ} (hI : IsOpen I) (hI0 : (0:ℝ)∈I) (F : ℝ→ℝ→ℝ)
    (hF : ContDiffOn ℝ ∞ F.uncurry (I×ˢuniv))
    (zeros : ∀ δ∈I, δ≠0 → ∀ i : Fin k,
      F δ (δ^r*centeredOffset i)=0 ∧ deriv (F δ) (δ^r*centeredOffset i)=0) :
    ∃ H : ℝ→ℝ→ℝ, ContDiffOn ℝ ∞ H.uncurry (I×ˢuniv) ∧
      ∀ δ∈I, ∀ x, F δ x=(∏ i : Fin k,(x-δ^r*centeredOffset i)^2)*H δ x := by
  have hh := smooth_split_factor hI hI0 (Finset.univ : Finset (Fin k))
    (fun i δ => δ^r*centeredOffset i) (fun _ _ => by fun_prop)
    (fun δ _ hd => (fun _ _ _ _ h => centeredOffset_injective k
      (mul_left_cancel₀ (pow_ne_zero _ hd) h))) F hF
    (fun δ hδ hd i _ => zeros δ hδ hd i)
  exact hh

private theorem centered_local_factor {k r : ℕ} {I : Set ℝ}
    (hI : IsOpen I) (hI0 : (0:ℝ)∈I) {F H : ℝ→ℝ→ℝ}
    (factor : ∀ δ∈I, ∀ x,F δ x=(∏ i : Fin k,(x-δ^r*centeredOffset i)^2)*H δ x)
    (x : ℝ) :
    (fun δ => F δ x) =ᶠ[𝓝 0] (fun δ =>
      (splitPoly Finset.univ (@centeredOffset k) x).eval (δ^r)*H δ x) := by
  have hi : ∀ᶠ δ in 𝓝 (0:ℝ), δ∈I := hI.mem_nhds hI0
  filter_upwards [hi] with δ hδ
  simpa [splitPoly,eval_prod,mul_comm (δ^r)] using factor δ hδ x

/-- Centered splitting has zero first variation through the whole confluent
jet when the parameter derivative is taken first. -/
theorem centered_slow_temporal_first_zero {k n : ℕ} (hn : n<2*k)
    {I : Set ℝ} (hI : IsOpen I) (hI0 : (0:ℝ)∈I) (F H : ℝ→ℝ→ℝ)
    (hH : ContDiffOn ℝ ∞ H.uncurry (I×ˢuniv))
    (factor : ∀ δ∈I, ∀ x, F δ x=(∏ i : Fin k,(x-δ*centeredOffset i)^2)*H δ x) :
    iteratedDeriv n (fun x => deriv (fun δ => F δ x) 0) 0=0 := by
  have he : (fun x => deriv (fun δ => F δ x) 0) =
      (fun x => x^(2*k)*iteratedDeriv 1 (fun δ => H δ x) 0) := by
    funext x
    let P := splitPoly (Finset.univ : Finset (Fin k)) centeredOffset x
    have hh : (fun δ => F δ x) =ᶠ[𝓝 0] (fun δ => P.eval δ*H δ x) := by
      simpa only [pow_one] using centered_local_factor (r:=1) hI hI0
        (by simpa only [pow_one] using factor) x
    have hP := centered_split_coefficients (k:=k) x
    change P.coeff 0=x^(2*k) ∧ P.coeff 1=0 ∧ _ at hP
    have hD : HasDerivAt P.eval 0 0 := by
      apply (P.hasDerivAt (0:ℝ)).congr_deriv
      rw [←coeff_zero_eq_eval_zero,coeff_derivative,hP.2.1]
      simp
    have hG := ((strip_param hI hH hI0 x).differentiableAt (by simp)).hasDerivAt
    change deriv (fun δ => F δ x) 0=x^(2*k)*iteratedDeriv 1 (fun δ => H δ x) 0
    have hhD := (hD.mul hG).deriv
    change deriv (fun δ => P.eval δ*H δ x) 0 = _ at hhD
    rw [hh.deriv_eq,hhD,iteratedDeriv_one,←coeff_zero_eq_eval_zero,hP.1]
    simp
  rw [he,power_jet hn.le _ ((strip_parameter_jet hI hI0 hH 1 0).of_le (by simp)),
    ite_eq_right hn.ne]

private theorem polynomial_cube_deriv_zero (P : ℝ[X]) :
    HasDerivAt (fun t : ℝ => P.eval (t^3)) 0 0 := by
  have h : HasDerivAt (fun t : ℝ => t^3) 0 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).fun_pow 3
  have hh := (P.hasDerivAt (0:ℝ)).comp_of_eq (0:ℝ) h (by norm_num)
  simpa only [Function.comp_def,mul_zero] using hh

private theorem polynomial_cube_first_two (P : ℝ[X]) :
    iteratedDeriv 1 (fun t : ℝ => P.eval (t^3)) 0=0 ∧
      iteratedDeriv 2 (fun t : ℝ => P.eval (t^3)) 0=0 := by
  have hpow (t : ℝ) : HasDerivAt (fun t : ℝ => t^3) (3*t^2) t := by
    convert (hasDerivAt_id t).fun_pow 3 using 1 <;> norm_num
  have d (t : ℝ) : HasDerivAt (fun t : ℝ => P.eval (t^3))
      ((3*t^2)*P.derivative.eval (t^3)) t := by
    simpa only [Function.comp_def,mul_comm] using (P.hasDerivAt (t^3)).comp t (hpow t)
  have hd : deriv (fun t : ℝ => P.eval (t^3)) = (fun t => (3*t^2)*P.derivative.eval (t^3)) :=
    funext fun t => (d t).deriv
  constructor
  · rw [iteratedDeriv_one,hd]
    simp
  · rw [iteratedDeriv_succ,iteratedDeriv_one,hd]
    have hc : HasDerivAt (fun t : ℝ => 3*t^2) 0 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).fun_pow 2).const_mul 3)
    have hpd := polynomial_cube_deriv_zero P.derivative
    have ht := (hc.mul hpd).deriv
    change deriv (fun t : ℝ => (3*t^2)*P.derivative.eval (t^3)) 0 = _ at ht
    norm_num at ht
    exact ht

/-- Cubic splitting contributes zero in all spatial rows below the leading
order, when taking the second derivative in the parameter first. -/
theorem centered_fast_temporal_second_zero {k n : ℕ} (hn : n<2*k)
    {I : Set ℝ} (hI : IsOpen I) (hI0 : (0:ℝ)∈I) (F H : ℝ→ℝ→ℝ)
    (hH : ContDiffOn ℝ ∞ H.uncurry (I×ˢuniv))
    (factor : ∀ δ∈I, ∀ x, F δ x=(∏ i : Fin k,(x-δ^3*centeredOffset i)^2)*H δ x) :
    iteratedDeriv n (fun x => iteratedDeriv 2 (fun δ => F δ x) 0) 0=0 := by
  have he : (fun x => iteratedDeriv 2 (fun δ => F δ x) 0) =
      (fun x => x^(2*k)*iteratedDeriv 2 (fun δ => H δ x) 0) := by
    funext x
    let P := splitPoly (Finset.univ : Finset (Fin k)) centeredOffset x
    have hh := centered_local_factor hI hI0 factor x
    have hd := polynomial_cube_first_two P
    have hp : ContDiffAt ℝ 2 (fun δ : ℝ => P.eval (δ^3)) 0 := by
      simp_rw [P,splitPoly,eval_prod,eval_pow,eval_sub,eval_mul,eval_C,eval_X]
      fun_prop
    change iteratedDeriv 2 (fun δ => F δ x) 0=_
    rw [hh.iteratedDeriv_eq 2,iteratedDeriv_fun_mul hp
      ((strip_param hI hH hI0 x).of_le (by simp))]
    have hP := centered_split_coefficients (k:=k) x
    change P.coeff 0=x^(2*k) ∧ _ at hP
    norm_num [Finset.sum_range_succ,hd.1,hd.2,iteratedDeriv_zero,
      ←coeff_zero_eq_eval_zero,hP.1]
  rw [he,power_jet hn.le _ ((strip_parameter_jet hI hI0 hH 2 0).of_le (by simp)),
    ite_eq_right hn.ne]

/-- Leading spatial derivative at coincidence. -/
theorem centered_base_leading {k r : ℕ} (hr : 0<r)
    {I : Set ℝ} (hI : IsOpen I) (hI0 : (0:ℝ)∈I) (F H : ℝ→ℝ→ℝ)
    (hH : ContDiffOn ℝ ∞ H.uncurry (I×ˢuniv))
    (factor : ∀ δ∈I, ∀ x, F δ x=(∏ i : Fin k,(x-δ^r*centeredOffset i)^2)*H δ x) :
    iteratedDeriv (2*k) (F 0) 0=((2*k).factorial:ℝ)*H 0 0 := by
  have hBase : F 0=(fun x => x^(2*k)*H 0 x) := by
    funext x
    simpa [zero_pow hr.ne',pow_mul] using factor 0 hI0 x
  have hN (n : ℕ) : ContDiffAt ℝ n (H 0) 0 := (strip_slice hI hH hI0 0).of_le (by simp)
  rw [hBase,power_jet le_rfl _ (hN (2*k)),
    ite_eq_left rfl]


/-- Cubic splitting contributes zero in all spatial rows below the leading
order, when taking the first derivative in the parameter first. -/
theorem centered_fast_temporal_first_zero {k n : ℕ} (hn : n<2*k)
    {I : Set ℝ} (hI : IsOpen I) (hI0 : (0:ℝ)∈I) (F H : ℝ→ℝ→ℝ)
    (hH : ContDiffOn ℝ ∞ H.uncurry (I×ˢuniv))
    (factor : ∀ δ∈I, ∀ x,F δ x=(∏ i : Fin k,(x-δ^3*centeredOffset i)^2)*H δ x) :
    iteratedDeriv n (fun x => deriv (fun δ => F δ x) 0) 0=0 := by
  have he : (fun x => deriv (fun δ => F δ x) 0) =
      (fun x => x^(2*k)*iteratedDeriv 1 (fun δ => H δ x) 0) := by
    funext x
    let P := splitPoly (Finset.univ : Finset (Fin k)) centeredOffset x
    have hh := centered_local_factor hI hI0 factor x
    have hD := polynomial_cube_deriv_zero P
    have hG := ((strip_param hI hH hI0 x).differentiableAt (by simp)).hasDerivAt
    change deriv (fun δ => F δ x) 0=x^(2*k)*iteratedDeriv 1 (fun δ => H δ x) 0
    have hhD := (hD.mul hG).deriv
    change deriv (fun δ => P.eval (δ^3)*H δ x) 0 = _ at hhD
    rw [hh.deriv_eq,hhD,iteratedDeriv_one]
    have hP := (centered_split_coefficients (k:=k) x).1
    change P.coeff 0=x^(2*k) at hP
    simp [←coeff_zero_eq_eval_zero,hP]
  rw [he,power_jet hn.le _ ((strip_parameter_jet hI hI0 hH 1 0).of_le (by simp)),
    ite_eq_right hn.ne]

/-- The raw second temporal derivative contributes only in the last retained
slow spatial row. -/
theorem centered_slow_temporal_second {k n : ℕ} (hk : 2≤k) (hn : n≤2*k-2)
    {I : Set ℝ} (hI : IsOpen I) (hI0 : (0:ℝ)∈I) (F H : ℝ→ℝ→ℝ)
    (hH : ContDiffOn ℝ ∞ H.uncurry (I×ˢuniv))
    (factor : ∀ δ∈I, ∀ x, F δ x=(∏ i : Fin k,(x-δ*centeredOffset i)^2)*H δ x) :
    iteratedDeriv n (fun x => iteratedDeriv 2 (fun δ => F δ x) 0) 0 =
      if n=2*k-2 then
        2*(n.factorial:ℝ)*(-(∑ i : Fin k,(centeredOffset i)^2)*H 0 0) else 0 := by
  have hI' : ∀ᶠ δ in 𝓝 (0:ℝ), δ∈I := hI.mem_nhds hI0
  have hF : ∀ᶠ x : ℝ in 𝓝 0, ∀ᶠ δ : ℝ in 𝓝 0,
      F δ x=(∏ i : Fin k,(x-δ*centeredOffset i)^2)*H δ x :=
    Eventually.of_forall fun x => hI'.mono fun δ hδ => factor δ hδ x
  have hs : ∀ᶠ x : ℝ in 𝓝 0, ContDiffAt ℝ 2 (fun δ => H δ x) 0 :=
    Eventually.of_forall fun x => (strip_param hI hH hI0 x).of_le (by simp)
  have h0 : ContDiffAt ℝ (2*k-2:ℕ) (H 0) 0 :=
    (strip_slice hI hH hI0 0).of_le (by simp)
  have h2 : ContDiffAt ℝ (2*k-2:ℕ) (fun x => iteratedDeriv 2 (fun δ => H δ x) 0) 0 :=
    (strip_parameter_jet hI hI0 hH 2 0).of_le (by simp)
  have h := centered_split_second_jet hk F H hF hs h0 h2 n hn
  rw [iteratedDeriv_div_const] at h
  split_ifs at h ⊢ <;> linarith

theorem centered_slow_temporal_second_pos {k : ℕ} (hk : 2≤k)
    {I : Set ℝ} (hI : IsOpen I) (hI0 : (0:ℝ)∈I) (F H : ℝ→ℝ→ℝ)
    (hH : ContDiffOn ℝ ∞ H.uncurry (I×ˢuniv))
    (factor : ∀ δ∈I, ∀ x, F δ x=(∏ i : Fin k,(x-δ*centeredOffset i)^2)*H δ x)
    (negative : iteratedDeriv (2*k) (F 0) 0<0) :
    0 < iteratedDeriv (2*k-2) (fun x => iteratedDeriv 2 (fun δ => F δ x) 0) 0 := by
  rw [centered_slow_temporal_second hk le_rfl hI hI0 F H hH factor,ite_eq_left rfl]
  have lead := centered_base_leading (r:=1) Nat.zero_lt_one hI hI0 F H hH
    (by simpa only [pow_one] using factor)
  rw [lead] at negative
  have hs : H 0 0<0 := by
    by_contra! h
    exact (mul_nonneg (by positivity) h).not_gt negative
  exact mul_pos (by positivity)
    (mul_pos_of_neg_of_neg (neg_lt_zero.mpr (centeredOffset_square_pos hk)) hs)

end ResetSpan.Newton
