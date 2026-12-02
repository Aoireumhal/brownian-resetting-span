import ResetSpan.DistributionLayout
import ResetSpan.SiteDistributionCounts

/-! Distribution functions for the actual equal-site law. -/

noncomputable section
open Filter Finset Set
open scoped Topology
namespace ResetSpan

/-- The number of points in a finite set at or below a cutoff. -/
def siteCount (s : Finset ℝ) (t : ℝ) : ℕ := by
  classical exact (s.filter fun x => x≤t).card

theorem siteCount_mono (s : Finset ℝ) : Monotone (siteCount s) := by
  classical
  intro x y h
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hzs,hzx⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hzs,hzx.trans h⟩

/-- Scaled sites at the large contact, still in the Laguerre coordinate. -/
def contactSites {m : ℕ} (L : MinimizingContactLayout m) : Finset ℝ := by
  classical exact univ.image fun i => L.q*L.a i

/-- Empirical distribution function after division by the farthest physical site. -/
def physicalSiteCDF {m : ℕ} (L : MinimizingContactLayout m) (t : ℝ) : ℝ :=
  (siteCount (contactSites L) (L.q*L.farthest*t):ℝ)/(m:ℝ)

/-- The ordinary Laguerre distribution function after division by four times the degree. -/
def ordinarySiteCDF (roots : ℕ → Finset ℝ) (d : ℕ) (t : ℝ) : ℝ :=
  (siteCount (roots d) (4*(d:ℝ)*t):ℝ)/(d:ℝ)

private theorem reference_scale_ratio {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) (K : ℕ) :
    Tendsto (fun n => (((L n).d+K:ℕ):ℝ)/(N n:ℝ)) atTop (𝓝 1) := by
  have hcast := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hN
  have hzero : Tendsto (fun n => (K:ℝ)/(N n:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp hcast).const_mul (K:ℝ)
  simpa only [Nat.cast_add,add_div,add_zero] using (layout_degree_ratio hN L).add hzero

/-- The finite rank comparison carries a continuous limiting CDF from the
ordinary Laguerre roots to any sequence of minimizing Brownian layouts. -/
theorem tendsto_physicalSiteCDF_of_reference {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) (roots : ℕ → Finset ℝ)
    (hroots : ∀ d x, x ∈ roots d ↔ (HardEdge.laguerrePolyOne d).IsRoot x)
    {F : ℝ → ℝ} (hF : Continuous F)
    (hlim : ∀ t, Tendsto (fun d => ordinarySiteCDF roots d t) atTop (𝓝 (F t)))
    (t : ℝ) : Tendsto (fun n => physicalSiteCDF (L n) t) atTop (𝓝 (F t)) := by
  classical
  let d (n : ℕ) := (L n).d
  have hd : Tendsto d atTop atTop := layout_degree_tendsto hN L
  have hp : ∀ᶠ n in atTop, (d n:ℝ)*(L n).frequency ≤ 18/25 := by
    filter_upwards [hd.eventually uniform_physical_contact_frequency_slack,
      hd.eventually (eventually_gt_atTop 0)] with n hs hpos
    exact hs _ _ _ (L n).actual_rayleigh (contact_mass_bound (L n).p (L n).a
      (fun i => ((L n).positiveWeights i).le) (L n).weights_sum (L n).C_pos (L n).q_pos hpos (L n).jets)
  have houter := layout_outer_edge hN L
  have hnInv := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hN)
  have cutLimit : Tendsto (fun n => ((L n).q*(L n).farthest*t)/(N n:ℝ)) atTop (𝓝 (4*t)) := by
    simpa only [mul_div_right_comm] using houter.mul_const t
  have low (a : ℝ) (ha : a < F t) : ∀ᶠ n in atTop, a < physicalSiteCDF (L n) t := by
    obtain ⟨δ,hδ,hcont⟩ := Metric.eventually_nhds_iff.mp
      ((hF.continuousAt (x:=t)).eventually (Ioi_mem_nhds ha))
    let ε := δ/4
    have hε : 0<ε := by dsimp [ε]; positivity
    have htest : a < F (t-3*ε) := hcont (y:=t-3*ε) (by
      rw [Real.dist_eq,show t-3*ε-t = -(3*ε) by ring,abs_neg,abs_of_nonneg (by positivity)]
      dsimp [ε]; linarith)
    obtain ⟨K,hK⟩ := eventual_physical_threshold_counts (t-ε) ε hε
    let k (n : ℕ) := d n+K
    have hk : Tendsto k atTop atTop := (tendsto_add_atTop_nat K).comp hd
    have hratio := reference_scale_ratio hN L K
    have hsmall := ((hlim (t-3*ε)).comp hk).mul hratio
    have hfreq := hnInv.const_mul (K:ℝ)
    have hvalue : Tendsto (fun n => (siteCount (roots (k n)) (4*(k n:ℝ)*(t-3*ε)):ℝ)/(N n:ℝ) -
        (K:ℝ)/(N n:ℝ)) atTop (𝓝 (F (t-3*ε))) := by
      apply (show Tendsto _ atTop (𝓝 (F (t-3*ε))) from by
        simpa only [mul_one, mul_zero,sub_zero,div_eq_mul_inv] using hsmall.sub hfreq).congr'
      filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
      have hkn : (k n:ℝ)≠0 := by exact_mod_cast hn.ne'
      change (siteCount (roots (k n)) (4*(k n:ℝ)*(t-3*ε)):ℝ)/(k n:ℝ) *
        ((k n:ℝ)/(N n:ℝ)) - (K:ℝ)*(N n:ℝ)⁻¹ = _
      rw [← mul_div_assoc,div_mul_cancel₀ _ hkn,div_eq_mul_inv (K:ℝ)]
    have hc1 : ∀ᶠ n in atTop, 4*(k n:ℝ)*(t-3*ε) ≤ 4*(d n:ℝ)*(t-2*ε) := by
      have h1 := (hratio.const_mul (4:ℝ)).mul_const (t-3*ε)
      have h2 := ((layout_degree_ratio hN L).const_mul (4:ℝ)).mul_const (t-2*ε)
      have h := (h1.eventually_lt h2 (by linarith : 4*1*(t-3*ε)<4*1*(t-2*ε)))
      filter_upwards [h] with n hn
      have hh : 0<(N n:ℝ) := by exact_mod_cast (L n).positive
      apply le_of_lt
      apply (div_lt_div_iff_of_pos_right hh).mp
      simpa only [div_mul_eq_mul_div,mul_div_assoc,mul_assoc] using hn
    have hc2 : ∀ᶠ n in atTop, 4*(d n:ℝ)*(t-ε) ≤ (L n).q*(L n).farthest*t := by
      have h1 := ((layout_degree_ratio hN L).const_mul (4:ℝ)).mul_const (t-ε)
      filter_upwards [h1.eventually_lt cutLimit (by linarith : 4*1*(t-ε)<4*t)] with n hn
      have hh : 0<(N n:ℝ) := by exact_mod_cast (L n).positive
      apply le_of_lt
      apply (div_lt_div_iff_of_pos_right hh).mp
      simpa only [div_mul_eq_mul_div,mul_div_assoc,mul_assoc] using hn
    filter_upwards [hvalue.eventually (Ioi_mem_nhds htest),hc1,hc2,hp,hd.eventually hK] with n hv h1 h2 hf he
    obtain ⟨s,_,hs,hbound⟩ := he
    have hrs : s=roots (k n) := Finset.ext fun x => (hs x).trans (hroots _ x).symm
    subst s
    have hx := (hbound (L n).a (L n).p (L n).degree_upper (L n).strictSites.injective
      (fun i => ((L n).positiveWeights i).le) (L n).C_pos (L n).q_pos (L n).jets hf).1
    change siteCount (roots (k n)) (4*(d n:ℝ)*(t-ε-ε)) ≤
      siteCount (contactSites (L n)) (4*(d n:ℝ)*(t-ε)) + K at hx
    rw [show t-ε-ε=t-2*ε by ring] at hx
    have ht := ((siteCount_mono _ h1).trans hx).trans
      (Nat.add_le_add_right (siteCount_mono _ h2) K)
    have ht' := (show (siteCount (roots (k n)) (4*(k n:ℝ)*(t-3*ε)):ℝ) ≤
        (siteCount (contactSites (L n)) ((L n).q*(L n).farthest*t):ℝ) + (K:ℝ) by exact_mod_cast ht)
    have hh : 0<(N n:ℝ) := by exact_mod_cast (L n).positive
    have ht'' := (div_le_div_iff_of_pos_right hh).mpr ht'
    rw [add_div] at ht''
    exact hv.trans_le (sub_le_iff_le_add.mpr ht'')
  have high (a : ℝ) (ha : F t < a) : ∀ᶠ n in atTop, physicalSiteCDF (L n) t < a := by
    obtain ⟨δ,hδ,hcont⟩ := Metric.eventually_nhds_iff.mp
      ((hF.continuousAt (x:=t)).eventually (Iio_mem_nhds ha))
    let ε := δ/4
    have hε : 0<ε := by dsimp [ε]; positivity
    have htest : F (t+3*ε) < a := hcont (y:=t+3*ε) (by
      rw [Real.dist_eq,show t+3*ε-t = 3*ε by ring,abs_of_nonneg (by positivity)]
      dsimp [ε]; linarith)
    obtain ⟨K,hK⟩ := eventual_physical_threshold_counts (t+ε) ε hε
    let k (n : ℕ) := d n+K
    have hk : Tendsto k atTop atTop := (tendsto_add_atTop_nat K).comp hd
    have hratio := reference_scale_ratio hN L K
    have hsmall := ((hlim (t+3*ε)).comp hk).mul hratio
    have hvalue : Tendsto (fun n => (siteCount (roots (k n)) (4*(k n:ℝ)*(t+3*ε)):ℝ)/(N n:ℝ) +
        1/(N n:ℝ)) atTop (𝓝 (F (t+3*ε))) := by
      apply (show Tendsto _ atTop (𝓝 (F (t+3*ε))) from by
        simpa only [mul_one, add_zero,one_div] using hsmall.add hnInv).congr'
      filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
      have hkn : (k n:ℝ)≠0 := by exact_mod_cast hn.ne'
      change (siteCount (roots (k n)) (4*(k n:ℝ)*(t+3*ε)):ℝ)/(k n:ℝ) *
        ((k n:ℝ)/(N n:ℝ)) + (N n:ℝ)⁻¹ = _
      rw [← mul_div_assoc,div_mul_cancel₀ _ hkn, one_div]
    have hc1 : ∀ᶠ n in atTop, 4*(d n:ℝ)*(t+2*ε) ≤ 4*(k n:ℝ)*(t+3*ε) := by
      have h1 := ((layout_degree_ratio hN L).const_mul (4:ℝ)).mul_const (t+2*ε)
      have h2 := (hratio.const_mul (4:ℝ)).mul_const (t+3*ε)
      filter_upwards [h1.eventually_lt h2 (by linarith : 4*1*(t+2*ε)<4*1*(t+3*ε))] with n hn
      have hh : 0<(N n:ℝ) := by exact_mod_cast (L n).positive
      apply le_of_lt
      apply (div_lt_div_iff_of_pos_right hh).mp
      simpa only [div_mul_eq_mul_div,mul_div_assoc,mul_assoc] using hn
    have hc2 : ∀ᶠ n in atTop, (L n).q*(L n).farthest*t ≤ 4*(d n:ℝ)*(t+ε) := by
      have h2 := ((layout_degree_ratio hN L).const_mul (4:ℝ)).mul_const (t+ε)
      filter_upwards [cutLimit.eventually_lt h2 (by linarith : 4*t<4*1*(t+ε))] with n hn
      have hh : 0<(N n:ℝ) := by exact_mod_cast (L n).positive
      apply le_of_lt
      apply (div_lt_div_iff_of_pos_right hh).mp
      simpa only [div_mul_eq_mul_div,mul_div_assoc,mul_assoc] using hn
    filter_upwards [hvalue.eventually (Iio_mem_nhds htest),hc1,hc2,hp,hd.eventually hK] with n hv h1 h2 hf he
    obtain ⟨s,_,hs,hbound⟩ := he
    have hrs : s=roots (k n) := Finset.ext fun x => (hs x).trans (hroots _ x).symm
    subst s
    have hx := (hbound (L n).a (L n).p (L n).degree_upper (L n).strictSites.injective
      (fun i => ((L n).positiveWeights i).le) (L n).C_pos (L n).q_pos (L n).jets hf).2
    change siteCount (contactSites (L n)) (4*(d n:ℝ)*(t+ε)) ≤
      siteCount (roots (k n)) (4*(d n:ℝ)*(t+ε+ε)) + (N n-d n) at hx
    rw [show t+ε+ε=t+2*ε by ring] at hx
    have hr := siteCount_mono (roots (k n)) h1
    have hdeg := (L n).degree_lower
    have ht : siteCount (contactSites (L n)) ((L n).q*(L n).farthest*t) ≤
        siteCount (roots (k n)) (4*(k n:ℝ)*(t+3*ε)) + 1 :=
      (siteCount_mono _ h2).trans (hx.trans (Nat.add_le_add hr (by dsimp [d] at *; omega)))
    have ht' := (show (siteCount (contactSites (L n)) ((L n).q*(L n).farthest*t):ℝ) ≤
        (siteCount (roots (k n)) (4*(k n:ℝ)*(t+3*ε)):ℝ) + 1 by exact_mod_cast ht)
    have hh : 0<(N n:ℝ) := by exact_mod_cast (L n).positive
    have ht'' := (div_le_div_iff_of_pos_right hh).mpr ht'
    rw [add_div] at ht''
    exact ht''.trans_lt hv
  exact tendsto_order.2 ⟨low,high⟩

end ResetSpan
