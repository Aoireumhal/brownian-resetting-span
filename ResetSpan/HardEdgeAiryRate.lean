import ResetSpan.HardEdgeAiry

/-! Quantitative Airy perturbation bounds for ordinary Laguerre polynomials. -/

noncomputable section
open Polynomial Filter Set
open scoped Topology

namespace ResetSpan.HardEdge

/-- The initial slope approaches the Airy slope with error at most the small
coefficient in the perturbed turning-point equation. -/
theorem normalizedLaguerreAiryWave_slope_error (n : ℕ) :
    |deriv (normalizedLaguerreAiryWave n) 0-deriv normalizedAirySolution 0| ≤
      laguerreAiryScale n/laguerreTurningPoint n := by
  let g := normalizedLaguerreAiryWave n
  let f := normalizedAirySolution
  let κ := laguerreAiryScale n/laguerreTurningPoint n
  let W (t : ℝ) := deriv g t*f t-g t*deriv f t
  let Q (t : ℝ) := t*deriv f t-f t
  let J (t : ℝ) := W t+κ*Q t
  have ha : 0 < laguerreTurningPoint n := by unfold laguerreTurningPoint; positivity
  have hδ := laguerreAiryScale_pos n
  have hκ : 0 < κ := div_pos hδ ha
  have hg := normalizedLaguerreAiryWave_differentiable n
  have hgd := normalizedLaguerreAiryWave_deriv_differentiable n
  have hf := normalizedAirySolution_differentiable
  have hfd := normalizedAirySolution_deriv_differentiable
  have hWder (t : ℝ) : HasDerivAt W
      (deriv (deriv g) t*f t-g t*deriv (deriv f) t) t := by
    exact (((hgd t).hasDerivAt.fun_mul (hf t).hasDerivAt).fun_sub
      ((hg t).hasDerivAt.fun_mul (hfd t).hasDerivAt)).congr_deriv (by ring)
  have hW (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt W (-(κ*t^2)/(1+κ*t)*g t*f t) t := by
    have hx : 0 < laguerreTurningPoint n+laguerreAiryScale n*t := by positivity
    apply (hWder t).congr_deriv
    rw [show deriv (deriv g) t = (t/(1+κ*t))*g t from normalizedLaguerreAiryWave_ode n hx,
      show deriv (deriv f) t = t*f t from normalizedAirySolution_ode t]
    have hden : 0 < 1+κ*t := by positivity
    have he : t/(1+κ*t)-t = -(κ*t^2)/(1+κ*t) := by
      apply (eq_div_iff hden.ne').2
      rw [sub_mul, div_mul_cancel₀ _ hden.ne']
      ring
    rw [← he]
    ring
  have hQ (t : ℝ) : HasDerivAt Q (t^2*f t) t := by
    have hti : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    apply ((hti.fun_mul (hfd t).hasDerivAt).fun_sub (hf t).hasDerivAt).congr_deriv
    rw [show deriv (deriv f) t = t*f t from normalizedAirySolution_ode t]
    ring
  have hJder (t : ℝ) : HasDerivAt J
      (deriv (deriv g) t*f t-g t*deriv (deriv f) t+κ*(t^2*f t)) t :=
    (hWder t).fun_add ((hQ t).const_mul κ)
  have hWa : AntitoneOn W (Set.Ici 0) := by
    have hd : Differentiable ℝ W := fun t => (hWder t).differentiableAt
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hd.continuous.continuousOn hd.differentiableOn
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    rw [(hW t ht').deriv]
    have hgpos : 0 < g t := normalizedLaguerreAiryWave_pos _ ht'
    have hfpos : 0 < f t := normalizedAirySolution_pos ht'
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
       (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hκ.le (sq_nonneg t)))
         (by positivity)) hgpos.le) hfpos.le
  have hJa : MonotoneOn J (Set.Ici 0) := by
    have hd : Differentiable ℝ J := fun t => (hJder t).differentiableAt
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuous.continuousOn hd.differentiableOn
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    have h := ((hW t ht').fun_add ((hQ t).const_mul κ)).deriv
    change deriv J t = _ at h
    rw [h]
    have hgpos : 0 < g t := normalizedLaguerreAiryWave_pos _ ht'
    have hfpos : 0 < f t := normalizedAirySolution_pos ht'
    have hg1 : g t ≤ 1 := by
      have hzero : g 0 = 1 := normalizedLaguerreAiryWave_zero n
      rw [← hzero]
      exact normalizedLaguerreAiryWave_antitone n (show (0:ℝ) ∈ Set.Ici 0 from self_mem_Ici) ht' ht'
    have hden : 0 < 1+κ*t := by positivity
    have hb : g t/(1+κ*t) ≤ 1 := (div_le_one hden).2 (hg1.trans (le_add_of_nonneg_right (mul_nonneg hκ.le ht')))
    have hs : 0 ≤ κ*t^2*f t*(1-g t/(1+κ*t)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hb)
    have he : -(κ*t^2)/(1+κ*t)*g t*f t+κ*(t^2*f t) =
        κ*t^2*f t*(1-g t/(1+κ*t)) := by
      simp only [div_eq_mul_inv]
      ring
    rwa [he]
  have hQnp (t : ℝ) (ht : 0 ≤ t) : Q t ≤ 0 := by
    have hfn : deriv f t ≤ 0 := normalizedAirySolution_deriv_nonpos ht
    have hfl : 0 ≤ f t := normalizedAirySolution_nonneg ht
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos ht hfn).trans hfl)
  have hlim : Tendsto W atTop (𝓝 0) := by
    simpa only [mul_zero,sub_zero] using
      ((normalizedLaguerreAiryWave_deriv_tendsto_zero n).mul normalizedAirySolution_tendsto_zero).sub
      ((normalizedLaguerreAiryWave_tendsto_zero n).mul normalizedAirySolution_deriv_tendsto_zero)
  have hw0 : 0 ≤ W 0 := le_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact hWa self_mem_Ici ht ht)
  have hj0 : J 0 ≤ 0 := ge_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (hJa self_mem_Ici ht ht).trans
      (by dsimp only [J]; linarith [mul_nonpos_of_nonneg_of_nonpos hκ.le (hQnp t ht)]))
  have h0 : f 0 = 1 := normalizedAirySolution_zero
  have h1 : g 0 = 1 := normalizedLaguerreAiryWave_zero n
  have he : W 0 = deriv g 0-deriv f 0 := by simp only [W,h0,h1,mul_one,one_mul]
  change |deriv g 0-deriv f 0| ≤ κ
  rw [← he, abs_of_nonneg hw0]
  dsimp only [J,Q] at hj0
  rw [h0,zero_mul,zero_sub,mul_neg,mul_one] at hj0
  linarith

private theorem laguerreAiryPotential_quantitative {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ R →
      0 < laguerreTurningPoint n+laguerreAiryScale n*t ∧
      |laguerreAiryPotential n t| ≤ 2*R+1 ∧
      |laguerreAiryPotential n t-t| ≤ 2*R^2*(laguerreAiryScale n/laguerreTurningPoint n) := by
  have hpos : 0 < 1/(2*(R+1)) := by positivity
  filter_upwards [tendsto_laguerreAiryScale_div_turningPoint.eventually (gt_mem_nhds hpos)]
    with n hn t ht
  let κ := laguerreAiryScale n/laguerreTurningPoint n
  have ha : 0 < laguerreTurningPoint n := by unfold laguerreTurningPoint; positivity
  have hκ : 0 < κ := div_pos (laguerreAiryScale_pos n) ha
  have hsmall := (lt_div_iff₀ (by positivity : 0 < 2*(R+1))).mp hn
  have htlo := (abs_le.mp ht).1
  have hden : 1/2 < 1+κ*t := by
    have hs : κ*(2*(R+1)) < 1 := hsmall
    nlinarith only [hs, hκ, mul_le_mul_of_nonneg_left htlo hκ.le]
  have hdp : 0 < 1+κ*t := by linarith
  have hx : 0 < laguerreTurningPoint n+laguerreAiryScale n*t := by
    have hp := mul_pos ha hdp
    dsimp [κ] at hp
    rwa [mul_add,mul_one,←mul_assoc,mul_div_cancel₀ _ ha.ne'] at hp
  refine ⟨hx, ?_, ?_⟩
  · change |t/(1+κ*t)| ≤ 2*R+1
    rw [abs_div,abs_of_pos hdp]
    apply (div_le_iff₀ hdp).2
    nlinarith only [ht, hR, mul_le_mul_of_nonneg_left hden.le (by positivity : 0 ≤ 2*R+1)]
  · change |t/(1+κ*t)-t| ≤ 2*R^2*κ
    have he : t/(1+κ*t)-t = -(κ*t^2)/(1+κ*t) := by
      apply (eq_div_iff hdp.ne').2
      rw [sub_mul, div_mul_cancel₀ _ hdp.ne']
      ring
    rw [he,abs_div,abs_neg,abs_of_nonneg (mul_nonneg hκ.le (sq_nonneg _)),abs_of_pos hdp]
    apply (div_le_iff₀ hdp).2
    have hh : t^2 ≤ R^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
    nlinarith only [mul_le_mul_of_nonneg_left hh hκ.le,
      mul_le_mul_of_nonneg_left hden.le (by positivity : 0 ≤ 2*R^2*κ)]

/-- Compact uniform quantitative convergence to the Airy wave, at order κ. -/
theorem normalizedLaguerreAiryWave_uniform_error {R : ℝ} (hR : 0 ≤ R) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ R →
      |normalizedLaguerreAiryWave n t-normalizedAirySolution t| ≤
        C*(laguerreAiryScale n/laguerreTurningPoint n) := by
  let K := 2*R+1
  let B := 2*Real.exp (K*R)
  let C := (1+2*R^2*B)*Real.exp (K*R)
  let κ (n : ℕ) := laguerreAiryScale n/laguerreTurningPoint n
  have hκ (n : ℕ) : 0 ≤ κ n := by dsimp [κ,laguerreTurningPoint]; positivity [laguerreAiryScale_pos n]
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hC : 0 < C := by dsimp [C,B]; positivity
  refine ⟨C,hC,?_⟩
  let Q := fun n : ℕ => ∀ t : ℝ, |t| ≤ R →
    0 < laguerreTurningPoint n+laguerreAiryScale n*t ∧ |laguerreAiryPotential n t| ≤ K ∧
    |laguerreAiryPotential n t-t| ≤ 2*R^2*κ n
  have hQ : ∀ᶠ n in atTop, Q n := laguerreAiryPotential_quantitative hR
  filter_upwards [hQ] with n hn t ht
  have hbound (m : ℕ) (hm : Q m) :
      dist (airyLaguerrePhase n t) (airyLaguerrePhase m t) ≤ C*(κ n+κ m) := by
    have hp (j : ℕ) (hj : j ∈ ({n,m}:Set ℕ)) (x : ℝ) (hx : |x|≤R) :
        0 < laguerreTurningPoint j+laguerreAiryScale j*x ∧ |laguerreAiryPotential j x| ≤ K := by
      rcases (Set.mem_insert_iff).mp hj with rfl | h
      · exact ⟨(hn x hx).1, (hn x hx).2.1⟩
      · rw [Set.mem_singleton_iff] at h
        subst j
        exact ⟨(hm x hx).1, (hm x hx).2.1⟩
    have hinit : ‖airyLaguerrePhase n 0-airyLaguerrePhase m 0‖ ≤ κ n+κ m := by
      simp only [airyLaguerrePhase, normalizedLaguerreAiryWave_zero, Prod.sub_def, sub_self,
        Prod.norm_def, norm_zero, max_le_iff, Real.norm_eq_abs]
      refine ⟨add_nonneg (hκ _) (hκ _), ?_⟩
      have h := abs_sub_le (deriv (normalizedLaguerreAiryWave n) 0)
        (deriv normalizedAirySolution 0) (deriv (normalizedLaguerreAiryWave m) 0)
      rw [abs_sub_comm (deriv normalizedAirySolution 0)] at h
      exact h.trans (add_le_add (normalizedLaguerreAiryWave_slope_error n)
        (normalizedLaguerreAiryWave_slope_error m))
    have hclose (x : ℝ) (hx : |x| ≤ R) :
        |laguerreAiryPotential n x-laguerreAiryPotential m x| ≤ 2*R^2*(κ n+κ m) := by
      have h := abs_sub_le (laguerreAiryPotential n x) x (laguerreAiryPotential m x)
      rw [abs_sub_comm x] at h
      exact h.trans (by rw [mul_add]; exact add_le_add (hn x hx).2.2 (hm x hx).2.2)
    obtain ⟨σ,s,hσ,hs,he⟩ : ∃ σ s : ℝ, |σ|=1 ∧ s ∈ Set.Icc 0 R ∧ σ*s=t := by
      rcases (abs_le.mp ht) with ⟨htl,htr⟩
      by_cases h : 0 ≤ t
      · exact ⟨1,t,abs_one, ⟨h,htr⟩,one_mul _⟩
      · exact ⟨-1,-t,by norm_num,⟨by linarith,by linarith⟩,by ring⟩
    rw [← he]
    apply (airyLaguerrePhase_dist_le hR hK hσ (add_nonneg (hκ _) (hκ _))
      (mul_nonneg (by positivity) (add_nonneg (hκ _) (hκ _))) n m hp hinit hclose s hs).trans
    dsimp only [C,B]
    ring_nf
    exact le_rfl
  have hlim : Tendsto (fun m : ℕ => dist (airyLaguerrePhase n t) (airyLaguerrePhase m t))
      atTop (𝓝 (dist (airyLaguerrePhase n t) (airyPhaseLimit t))) :=
    tendsto_const_nhds.dist (tendsto_airyPhaseLimit t)
  have hlimκ := tendsto_laguerreAiryScale_div_turningPoint
  have hgoal : Tendsto (fun m : ℕ => C*(κ n+κ m)) atTop (𝓝 (C*κ n)) := by
    have h := ((tendsto_const_nhds (x := κ n)).add hlimκ).const_mul C
    simpa only [add_zero] using h
  have hbnd := le_of_tendsto_of_tendsto hlim hgoal (hQ.mono hbound)
  rw [Prod.dist_eq] at hbnd
  have h : dist (normalizedLaguerreAiryWave n t) (normalizedAirySolution t) ≤ C*κ n :=
    (le_max_left _ _).trans hbnd
  simpa only [Real.dist_eq] using h

private theorem normalizedAirySolution_simple_zero_local_bound :
    ∃ ε > 0, ∀ t : ℝ, |t-firstAiryAiZero| < ε →
      (deriv normalizedAirySolution firstAiryAiZero/2)*|t-firstAiryAiZero| ≤
        |normalizedAirySolution t| := by
  let a := firstAiryAiZero
  let f := normalizedAirySolution
  let D := deriv f a/2
  have hD : 0 < D := div_pos firstAiryAiZero_deriv_pos (by norm_num)
  have hc : ContinuousAt (deriv f) a := normalizedAirySolution_deriv_differentiable.continuous.continuousAt
  obtain ⟨ε,hε,hεD⟩ := Metric.continuousAt_iff.mp hc D hD
  refine ⟨ε,hε,fun t ht => ?_⟩
  have hnear (x : ℝ) (hx : |x-a| < ε) : D ≤ deriv f x := by
    have hv := hεD (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at hv
    have hv' := (abs_lt.mp hv).1
    dsimp only [D] at hv' ⊢
    linarith only [hv']
  have ha : f a = 0 := firstAiryAiZero_isGreatest.1
  have hf := normalizedAirySolution_differentiable
  rcases lt_trichotomy t a with hta | rfl | hat
  · obtain ⟨x,hx,hx'⟩ := exists_deriv_eq_slope f hta
      hf.continuous.continuousOn hf.differentiableOn
    have hxnear : |x-a| < ε := by
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2.le)]
      have ht' : |t-a| < ε := ht
      rw [abs_of_nonpos (sub_nonpos.mpr hta.le)] at ht'
      linarith [hx.1]
    have hD' := hnear x hxnear
    rw [hx',ha,zero_sub] at hD'
    have hd := (le_div_iff₀ (sub_pos.mpr hta)).mp hD'
    change D*|t-a| ≤ |f t|
    rw [abs_of_nonpos (sub_nonpos.mpr hta.le),neg_sub]
    exact hd.trans (neg_le_abs _)
  · change D*|a-a| ≤ |f a|
    simp
  · obtain ⟨x,hx,hx'⟩ := exists_deriv_eq_slope f hat
      hf.continuous.continuousOn hf.differentiableOn
    have hxnear : |x-a| < ε := by
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
      have ht' : |t-a| < ε := ht
      rw [abs_of_nonneg (sub_nonneg.mpr hat.le)] at ht'
      linarith [hx.2]
    have hD' := hnear x hxnear
    rw [hx',ha,sub_zero] at hD'
    have hd := (le_div_iff₀ (sub_pos.mpr hat)).mp hD'
    change D*|t-a| ≤ |f t|
    rw [abs_of_nonneg (sub_nonneg.mpr hat.le)]
    exact hd.trans (le_abs_self _)

/-- The scaled first Airy root has error O(κ), where κ is the perturbation
coefficient in the Laguerre equation. -/
theorem largestLaguerreZero_airy_scaled_error :
  ∃ C > 0, ∀ᶠ n : ℕ in atTop,
    |(largestLaguerreZero n-laguerreTurningPoint n)/laguerreAiryScale n-firstAiryAiZero| ≤
      C*(laguerreAiryScale n/laguerreTurningPoint n) := by
  let a := firstAiryAiZero
  let D := deriv normalizedAirySolution a/2
  let R := |a|+1
  let τ (n : ℕ) := (largestLaguerreZero n-laguerreTurningPoint n)/laguerreAiryScale n
  have hD : 0 < D := div_pos firstAiryAiZero_deriv_pos (by norm_num)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨ε,hε,hlocal⟩ := normalizedAirySolution_simple_zero_local_bound
  obtain ⟨C,hC,herr⟩ := normalizedLaguerreAiryWave_uniform_error hR
  refine ⟨C/D,div_pos hC hD, ?_⟩
  have ht : Tendsto τ atTop (𝓝 a) := tendsto_largestLaguerreZero_airy
  filter_upwards [Metric.tendsto_nhds.mp ht (min ε 1) (lt_min hε zero_lt_one), herr,
    eventually_gt_atTop (0:ℕ)] with n hn hnorm hnp
  rw [Real.dist_eq] at hn
  have hminε : |τ n-a| < ε := hn.trans_le (min_le_left _ _)
  have hmin1 : |τ n-a| < 1 := hn.trans_le (min_le_right _ _)
  have htR : |τ n| ≤ R := by
    have h := abs_add_le (τ n-a) a
    rw [sub_add_cancel] at h
    dsimp [R]
    linarith
  have hτeq : laguerreTurningPoint n+laguerreAiryScale n*τ n = largestLaguerreZero n := by
    dsimp [τ]
    rw [mul_comm (laguerreAiryScale n), div_mul_cancel₀ _ (laguerreAiryScale_pos n).ne']
    ring
  have hx : 0 < laguerreTurningPoint n+laguerreAiryScale n*τ n := by
    rw [hτeq]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnp.ne'
    exact (largestLaguerreZero_spec k).2.1
  have hroot : (laguerrePolyOne n).IsRoot (laguerreTurningPoint n+laguerreAiryScale n*τ n) := by
    rw [hτeq]
    exact (largestLaguerreZero_isGreatest n hnp).1
  have hz : normalizedLaguerreAiryWave n (τ n) = 0 :=
    (normalizedLaguerreAiryWave_eq_zero_iff n hx).2 hroot
  have hval := hnorm (τ n) htR
  rw [hz,zero_sub,abs_neg] at hval
  have hl := hlocal (τ n) hminε
  change D*|τ n-a| ≤ _ at hl
  change |τ n-a| ≤ (C/D)*(laguerreAiryScale n/laguerreTurningPoint n)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hD).2
  rw [mul_comm]
  exact hl.trans hval

/-- In ordinary Laguerre coordinates the Airy expansion at 4(n+1) has a
remainder tending to zero, bounded by a constant divided by the Airy scale. -/
theorem largestLaguerreZero_airy_turningPoint_error :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      |largestLaguerreZero n-(laguerreTurningPoint n+laguerreAiryScale n*firstAiryAiZero)| ≤
        C/laguerreAiryScale n := by
  obtain ⟨C,hC,h⟩ := largestLaguerreZero_airy_scaled_error
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [h] with n hn
  let δ := laguerreAiryScale n
  let b := laguerreTurningPoint n
  let z := largestLaguerreZero n
  have hδ : 0 < δ := laguerreAiryScale_pos n
  have hb : 0 < b := by dsimp [b,laguerreTurningPoint]; positivity
  have hcube : δ^3=4*b := laguerreAiryScale_cube n
  have he : z-(b+δ*firstAiryAiZero) = δ*((z-b)/δ-firstAiryAiZero) := by
    have hmul : δ*((z-b)/δ) = z-b := by rw [mul_comm,div_mul_cancel₀ _ hδ.ne']
    rw [mul_sub,hmul]
    ring
  change |z-(b+δ*firstAiryAiZero)| ≤ (4*C)/δ
  rw [he,abs_mul,abs_of_nonneg hδ.le]
  have hh := mul_le_mul_of_nonneg_left hn hδ.le
  apply hh.trans
  change δ*(C*(δ/b)) ≤ (4*C)/δ
  field_simp
  rw [hcube, mul_comm 4 b]

private theorem cube_of_real_cube_root {x : ℝ} (hx : 0 ≤ x) :
    (x^(1/3:ℝ))^3 = x := by
  rw [← Real.rpow_mul_natCast hx, show (1/3:ℝ)*(3:ℕ)=1 by norm_num, Real.rpow_one]

private theorem cube_root_step (n : ℕ) :
    |((n:ℝ)+1)^(1/3:ℝ)-(n:ℝ)^(1/3:ℝ)| ≤ 1 := by
  let a := (n:ℝ)^(1/3:ℝ)
  let b := ((n:ℝ)+1)^(1/3:ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hb : 0 ≤ b := Real.rpow_nonneg (by positivity) _
  have hab : a ≤ b := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have ha3 : a^3 = n := cube_of_real_cube_root (Nat.cast_nonneg _)
  have hb3 : b^3 = (n:ℝ)+1 := cube_of_real_cube_root (by positivity)
  have hab' : b ≤ a+1 := by
    by_contra! h
    have hpow := pow_lt_pow_left₀ h (show 0 ≤ a+1 by positivity) (by norm_num : (3:ℕ) ≠ 0)
    nlinarith only [ha3,hb3,hpow,ha,sq_nonneg a]
  change |b-a| ≤ 1
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  linarith

private theorem airyScale_eq_cuberoot (n : ℕ) :
    laguerreAiryScale n = (2:ℝ)^(4/3:ℝ)*((n:ℝ)+1)^(1/3:ℝ) := by
  unfold laguerreAiryScale
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤16) (by positivity)]
  congr 1
  rw [show (4/3:ℝ)=4*(1/3) by ring, Real.rpow_mul (by norm_num : (0:ℝ)≤2),
    show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- Airy expansion of the largest ordinary Laguerre root with a bounded remainder. -/
theorem largestLaguerreZero_airy_error :
    ∃ kU : ℝ, 0 ≤ kU ∧ ∀ᶠ n : ℕ in atTop,
      |largestLaguerreZero n-(4*(n:ℝ)+((2:ℝ)^(4/3:ℝ)*firstAiryAiZero)*(n:ℝ)^(1/3:ℝ))| ≤ kU := by
  obtain ⟨C,hC,h⟩ := largestLaguerreZero_airy_turningPoint_error
  let B := (2:ℝ)^(4/3:ℝ)*firstAiryAiZero
  refine ⟨C+4+|B|,by positivity,?_⟩
  filter_upwards [h, tendsto_laguerreAiryScale.eventually (eventually_ge_atTop (1:ℝ))]
    with n hn hδ
  let p := laguerreTurningPoint n+laguerreAiryScale n*firstAiryAiZero
  let q := 4*(n:ℝ)+B*(n:ℝ)^(1/3:ℝ)
  have h₁ : |largestLaguerreZero n-p| ≤ C :=
    hn.trans (div_le_self hC.le hδ)
  have h₂ : |p-q| ≤ 4+|B| := by
    have he : p-q = 4+B*(((n:ℝ)+1)^(1/3:ℝ)-(n:ℝ)^(1/3:ℝ)) := by
      dsimp [p,q]
      rw [airyScale_eq_cuberoot]
      unfold laguerreTurningPoint B
      ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(4:ℝ))]
    exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg B) (cube_root_step n)) 4
  change |largestLaguerreZero n-q| ≤ _
  exact (abs_sub_le _ p _).trans (by linarith)

/-- The ordinary hard edge has error O(1/n²) after undoing its rescaling. -/
theorem smallestLaguerreZero_bessel_error :
    ∃ kL : ℝ, 0 ≤ kL ∧ ∀ᶠ n : ℕ in atTop,
      |smallestLaguerreZero n-(firstBesselJ1Zero^2/4)/(n:ℝ)| ≤ kL/(n:ℝ)^2 := by
  let C := 20 * ∑' k : ℕ, (16 : ℝ)^k / k.factorial
  have hc : 0 ≤ C := mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)
  refine ⟨C,hc,?_⟩
  filter_upwards [scaledLaguerreFirstZero_error, eventually_gt_atTop (0:ℕ)] with n hn hnpos
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hnpos
  rw [smallestLaguerreZero, ← sub_div, abs_div, abs_of_nonneg hn'.le]
  exact (div_le_div_of_nonneg_right hn hn'.le).trans_eq (by rw [div_div,pow_two])

/-- Both ordinary Laguerre endpoints at the accuracy required for transferring
the Bessel and Airy coefficients to the physical span. -/
theorem ordinary_laguerre_airy_edge_bounds :
    ∃ kL kU : ℝ, 0 ≤ kL ∧ 0 ≤ kU ∧ ∀ᶠ n : ℕ in atTop,
      |smallestLaguerreZero n-(firstBesselJ1Zero^2/4)/(n:ℝ)| ≤ kL/(n:ℝ)^2 ∧
      |largestLaguerreZero n-(4*(n:ℝ)+((2:ℝ)^(4/3:ℝ)*firstAiryAiZero)*(n:ℝ)^(1/3:ℝ))| ≤ kU := by
  obtain ⟨kL,hkL,hL⟩ := smallestLaguerreZero_bessel_error
  obtain ⟨kU,hkU,hU⟩ := largestLaguerreZero_airy_error
  exact ⟨kL,kU,hkL,hkU,hL.and hU⟩

end ResetSpan.HardEdge
