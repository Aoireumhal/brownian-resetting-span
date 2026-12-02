import ResetSpan.SharpConstructionMass
import ResetSpan.Main
import ResetSpan.SincMoment

noncomputable section
open Polynomial Set Filter MeasureTheory
open scoped Topology
namespace ResetSpan.Newton
open ResetSpan.Quadrature

/-- Relative errors against ordinary positive moments propagate to the signed
Rayleigh quotient. A uniform lower bound on the discrete sinc weights gives
the required domination of the ordinary moments. -/
theorem signed_rayleigh_of_relative_errors {η c L U a b da db sa sb : ℝ}
    (hη : 0<η) (hη' : η<1) (hc : 0<c) (hL : 0<L) (hU : 0<U)
    (ha : 0<a) (hda : c*a≤da) (hdb : c*b≤db)
    (hLower : L*da≤db) (hUpper : db≤U*da)
    (errA : |sa-da|≤(η/4)*(c*a)) (errB : |sb-db|≤(η/4)*(c*b)) :
    0<sa ∧ ((1-η)*L)*sa<sb ∧ sb<((1+η)*U)*sa := by
  let e := η/4
  have he : 0<e := by dsimp [e]; positivity
  have h1 : 0<1-e := by dsimp [e]; linarith
  have h1' : 0≤1+e := by positivity
  have hd : 0<da := (mul_pos hc ha).trans_le hda
  have errA' : |sa-da|≤e*da := errA.trans (mul_le_mul_of_nonneg_left hda he.le)
  have errB' : |sb-db|≤e*db := errB.trans (mul_le_mul_of_nonneg_left hdb he.le)
  obtain ⟨hsa,hsa'⟩ := abs_le.mp errA'
  obtain ⟨hsb,hsb'⟩ := abs_le.mp errB'
  have hsA : (1-e)*da≤sa := by linarith only [hsa]
  have hsA' : sa≤(1+e)*da := by linarith only [hsa']
  have hsB : (1-e)*db≤sb := by linarith only [hsb]
  have hsB' : sb≤(1+e)*db := by linarith only [hsb']
  have hcrossL : (1-η)*(1+e)<1-e := by
    dsimp [e]
    nlinarith only [hη,sq_nonneg η]
  have hcrossU : (1+e)<(1+η)*(1-e) := by
    dsimp [e]
    nlinarith only [hη,mul_pos hη (sub_pos.mpr hη')]
  refine ⟨(mul_pos h1 hd).trans_le hsA,?_,?_⟩
  · calc
      _ ≤ ((1-η)*L)*((1+e)*da) :=
        mul_le_mul_of_nonneg_left hsA' (mul_nonneg (sub_nonneg.mpr hη'.le) hL.le)
      _ = ((1-η)*(1+e))*(L*da) := by ring
      _ < (1-e)*(L*da) := mul_lt_mul_of_pos_right hcrossL (mul_pos hL hd)
      _ ≤ (1-e)*db := mul_le_mul_of_nonneg_left hLower h1.le
      _ ≤ _ := hsB
  · calc
      _ ≤ (1+e)*db := hsB'
      _ ≤ (1+e)*(U*da) := mul_le_mul_of_nonneg_left hUpper h1'
      _ < ((1+η)*(1-e))*(U*da) := mul_lt_mul_of_pos_right hcrossU (mul_pos hU hd)
      _ = ((1+η)*U)*((1-e)*da) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsA (by positivity)

private theorem shifted_edge_limits (lowerEdge upperEdge : ℕ → ℝ) (K : ℕ) {a b : ℝ}
    (hlo : Tendsto (fun m : ℕ => (m:ℝ)*lowerEdge m) atTop (𝓝 a))
    (hhi : Tendsto (fun m : ℕ => upperEdge m/(m:ℝ)) atTop (𝓝 b)) :
    Tendsto (fun m : ℕ => (m:ℝ)*lowerEdge (m+K)) atTop (𝓝 a) ∧
      Tendsto (fun m : ℕ => upperEdge (m+K)/(m:ℝ)) atTop (𝓝 b) := by
  have hshift : Tendsto (fun m : ℕ => m+K) atTop atTop := by
    apply tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.add_le_add_right h K)
    exact fun n => ⟨n,by omega⟩
  have hratio : Tendsto (fun m : ℕ => ((m+K:ℕ):ℝ)/(m:ℝ)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (K:ℝ))
    simp only [mul_zero,add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    have hm' : (m:ℝ)≠0 := by exact_mod_cast (by omega : m≠0)
    change 1+(K:ℝ)*(m:ℝ)⁻¹=((m+K:ℕ):ℝ)/(m:ℝ)
    push_cast
    field_simp
  have hratio' := hratio.inv₀ (by norm_num : (1:ℝ)≠0)
  rw [inv_one] at hratio'
  constructor
  · have hh := hratio'.mul (hlo.comp hshift)
    rw [one_mul] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    have hm' : (m:ℝ)≠0 := by exact_mod_cast (by omega : m≠0)
    have hk' : ((m+K:ℕ):ℝ)≠0 := by exact_mod_cast (by omega : m+K≠0)
    change (((m+K:ℕ):ℝ)/(m:ℝ))⁻¹ * (((m+K:ℕ):ℝ)*lowerEdge (m+K)) = _
    field_simp
  · have hh := (hhi.comp hshift).mul hratio
    rw [mul_one] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    have hm' : (m:ℝ)≠0 := by exact_mod_cast (by omega : m≠0)
    have hk' : ((m+K:ℕ):ℝ)≠0 := by exact_mod_cast (by omega : m+K≠0)
    change (upperEdge (m+K)/((m+K:ℕ):ℝ)) * (((m+K:ℕ):ℝ)/(m:ℝ)) = _
    field_simp

/-- The uniform signed Rayleigh comparison and the two ordinary spectral
limits provide the sharp upper bound on normalized physical spans. -/
theorem sharp_upper_limit_of_edge_estimates (lowerEdge upperEdge : ℕ → ℝ) {a b : ℝ} (ha : 0<a)
    (hlo : Tendsto (fun m : ℕ => (m:ℝ)*lowerEdge m) atTop (𝓝 a))
    (hhi : Tendsto (fun m : ℕ => upperEdge m/(m:ℝ)) atTop (𝓝 b))
    (compare : ∀ η : ℝ, 0<η → η<1 → ∃ K : ℕ,
      ∀ᶠ m : ℕ in atTop, ∀ C (hC : normalizationLevel m≤C),
        let M := levelMoment C ((normalizationLevel_ge_one m).trans hC)
        ∀ f : ℝ[X], f≠0 → f.natDegree<m →
          0<M (f^2) ∧
          (((1-η)*lowerEdge (m+K))*M (f^2) < M (X*f^2) ∧
            M (X*f^2) < ((1+η)*upperEdge (m+K))*M (f^2))) :
    ∀ δ : ℝ, 0<δ → ∀ᶠ m : ℕ in atTop, minimalSpan m/(m:ℝ)^2 < b/a+δ := by
  intro δ hδ
  let F (t : ℝ) := ((1+t)*b)/((1-t)*a)
  have hc : ContinuousAt F (0:ℝ) := by
    dsimp [F]
    fun_prop (disch := simpa using ha.ne')
  have hNear : ∀ᶠ t in 𝓝 (0:ℝ), F t<b/a+δ := by
    have hf0 : F 0 < b/a+δ := by simpa [F] using lt_add_of_pos_right (b/a) hδ
    exact hc.tendsto.eventually (Iio_mem_nhds hf0)
  obtain ⟨η,hη,hF⟩ := Metric.eventually_nhds_iff.mp hNear
  let t := min (η/2) (1/2)
  have ht : 0<t := lt_min (by positivity) (by norm_num)
  have ht' : t<1 := (min_le_right _ _).trans_lt (by norm_num)
  have hFt : F t < b/a+δ := by
    apply hF
    rw [Real.dist_eq,sub_zero,abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨K,hK⟩ := compare t ht ht'
  obtain ⟨hlShift,huShift⟩ := shifted_edge_limits lowerEdge upperEdge K hlo hhi
  let l (m : ℕ) := (1-t)*lowerEdge (m+K)
  let u (m : ℕ) := (1+t)*upperEdge (m+K)
  have hl : Tendsto (fun m : ℕ => (m:ℝ)*l m) atTop (𝓝 ((1-t)*a)) := by
    convert hlShift.const_mul (1-t) using 1
    funext m
    dsimp [l]
    ring
  have hu : Tendsto (fun m : ℕ => u m/(m:ℝ)) atTop (𝓝 ((1+t)*b)) := by
    convert huShift.const_mul (1+t) using 1
    funext m
    dsimp [u]
    ring
  have hLp : 0<(1-t)*a := mul_pos (sub_pos.mpr ht') ha
  have hl' : ∀ᶠ m : ℕ in atTop, 0<l m := by
    filter_upwards [hl.eventually (Ioi_mem_nhds hLp)] with m hm
    exact pos_of_mul_pos_right hm (Nat.cast_nonneg _)
  have hFeas := eventual_feasible_of_rayleigh l u (hl'.and hK)
  have hBound := (hu.div hl hLp.ne').eventually (Iio_mem_nhds hFt)
  filter_upwards [hFeas,hBound,eventually_ge_atTop (2:ℕ)] with m hm hupper hm'
  have hbdd : BddBelow {B | feasible m B} :=
    ⟨_,fun _ h => quadratic_feasible_lower (by omega : 0<m) h⟩
  have hInf : minimalSpan m≤u m/l m := csInf_le hbdd hm
  have hp : (m:ℝ)≠0 := by exact_mod_cast (by omega : m≠0)
  have he : (u m/l m)/(m:ℝ)^2 = (u m/(m:ℝ))/((m:ℝ)*l m) := by
    simp only [div_eq_mul_inv,mul_inv_rev,pow_two]
    ring
  exact (div_le_div_of_nonneg_right hInf (sq_nonneg _)).trans_lt (he.symm ▸ hupper)


theorem levelMoment_eq_sinc (C : ℝ) (hC : 1≤C) (P : ℝ[X]) :
    levelMoment C hC P = C⁻¹*sincMoment (1/Real.sqrt C) P := by
  have hCp := zero_lt_one.trans_le hC
  let ν := 1/Real.sqrt C
  have hν : 0<ν := one_div_pos.mpr (Real.sqrt_pos.mpr hCp)
  unfold levelMoment moment sincMoment
  simp only [LinearMap.coe_mk,AddHom.coe_mk,zero_mul,sub_zero]
  change (∫ x in Ioi 0, waveDensity C ν P x) =
    C⁻¹ * ∫ x in Ioi 0, Real.sinc (ν*x)*gammaDensity 1 P x
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change waveDensity C ν P x = C⁻¹*(Real.sinc (ν*x)*gammaDensity 1 P x)
  rw [Real.sinc_of_ne_zero (mul_pos hν hx).ne']
  unfold waveDensity wave gammaDensity
  rw [pow_one]
  field_simp [(show 0<x from hx).ne']

/-- From a Gaussian rule for the ordinary weight and uniform relative errors in
the signed moments, recover sharp relative bounds for physical Rayleigh quotients. -/
theorem sinc_rayleigh_of_gaussian {m : ℕ} {η c L U ν : ℝ} (hη : 0<η) (hη' : η<1)
    (hc : 0<c) (hL : 0<L) (hU : 0<U)
    (s : Finset ℝ) (w : ℝ → ℝ)
    (hs : ∀ x∈s, 0<w x ∧ 0<x ∧ L≤x ∧ x≤U)
    (eqn : ∀ F : ℝ[X], F.natDegree<2*m → gammaMoment 1 F=∑ x∈s,w x*F.eval x)
    (sbound : ∀ x∈s, c≤Real.sinc (ν*x))
    (err : ∀ F : ℝ[X], F.natDegree<2*m → (∀ y : ℝ, 0<y → 0≤F.eval y) →
      |sincMoment ν F-∑ x∈s,w x*Real.sinc (ν*x)*F.eval x|≤((η/4)*c)*gammaMoment 1 F)
    (P : ℝ[X]) (hP : P≠0) (hd : P.natDegree<m) :
    0<sincMoment ν (P^2) ∧
      ((1-η)*L)*sincMoment ν (P^2) < sincMoment ν (X*P^2) ∧
      sincMoment ν (X*P^2) < ((1+η)*U)*sincMoment ν (P^2) := by
  let D (F : ℝ[X]) := ∑ x∈s,w x*Real.sinc (ν*x)*F.eval x
  have hda (F : ℝ[X]) (hF : F.natDegree<2*m) (hn : ∀ y : ℝ,0<y → 0≤F.eval y) :
      c*gammaMoment 1 F≤D F := by
    rw [eqn F hF,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    rw [←mul_assoc]
    have hh := mul_le_mul_of_nonneg_left (sbound x hx) (hs x hx).1.le
    simpa [mul_comm c (w x)] using mul_le_mul_of_nonneg_right hh (hn x (hs x hx).2.1)
  have hD : (P^2).natDegree<2*m := by rw [natDegree_pow]; omega
  have hD' : (X*P^2).natDegree<2*m := by
    apply natDegree_mul_le.trans_lt
    rw [natDegree_X,natDegree_pow]
    omega
  have hn (x : ℝ) (_ : 0<x) : 0≤(P^2).eval x := by simpa only [eval_pow] using sq_nonneg (P.eval x)
  have hn' (x : ℝ) (hx : 0<x) : 0≤(X*P^2).eval x := by
    simpa only [eval_mul,eval_X,eval_pow] using mul_nonneg hx.le (sq_nonneg (P.eval x))
  have hCoeff (x : ℝ) (hx : x∈s) :
      0≤w x*Real.sinc (ν*x)*(P^2).eval x :=
    mul_nonneg (mul_nonneg (hs x hx).1.le (hc.le.trans (sbound x hx))) (hn x (hs x hx).2.1)
  have hLL : L*D (P^2)≤D (X*P^2) := by
    simp only [D,Finset.mul_sum,eval_mul,eval_X]
    exact Finset.sum_le_sum fun x hx => by
      rw [←mul_left_comm x (w x*Real.sinc (ν*x))]
      exact mul_le_mul_of_nonneg_right (hs x hx).2.2.1 (hCoeff x hx)
  have hUU : D (X*P^2)≤U*D (P^2) := by
    simp only [D,Finset.mul_sum,eval_mul,eval_X]
    exact Finset.sum_le_sum fun x hx => by
      rw [←mul_left_comm x (w x*Real.sinc (ν*x))]
      exact mul_le_mul_of_nonneg_right (hs x hx).2.2.2 (hCoeff x hx)
  exact signed_rayleigh_of_relative_errors hη hη' hc hL hU (gamma_square_pos 1 P hP)
    (hda _ hD hn) (hda _ hD' hn') hLL hUU
    (by simpa only [D,mul_assoc] using err _ hD hn)
    (by simpa only [D,mul_assoc] using err _ hD' hn')

/-- A discrete relative-error estimate is sufficient for the sharp upper
limit, provided the ordinary roots have their hard- and soft-edge limits. -/
theorem sharp_upper_limit_of_sinc_gauss (lowerEdge upperEdge : ℕ → ℝ) {a b : ℝ}
    (ha : 0<a) (hb : 0<b)
    (hlo : Tendsto (fun m : ℕ => (m:ℝ)*lowerEdge m) atTop (𝓝 a))
    (hhi : Tendsto (fun m : ℕ => upperEdge m/(m:ℝ)) atTop (𝓝 b))
    (compare : ∃ c : ℝ, 0<c ∧ ∀ ε : ℝ, 0<ε → ∃ K : ℕ, ∀ᶠ m : ℕ in atTop,
      ∃ (s : Finset ℝ) (w : ℝ→ℝ),
        (∀ x∈s, 0<w x ∧ 0<x ∧ lowerEdge (m+K)≤x ∧ x≤upperEdge (m+K)) ∧
        (∀ F : ℝ[X], F.natDegree<2*m → gammaMoment 1 F=∑ x∈s,w x*F.eval x) ∧
        ∀ ν : ℝ, 0<ν → ν≤(18/25)/(m:ℝ) →
          (∀ x∈s, c≤Real.sinc (ν*x)) ∧
          ∀ F : ℝ[X], F.natDegree<2*m → (∀ y : ℝ, 0<y → 0≤F.eval y) →
            |sincMoment ν F-∑ x∈s,w x*Real.sinc (ν*x)*F.eval x|≤ε*gammaMoment 1 F) :
    ∀ δ : ℝ, 0<δ → ∀ᶠ m : ℕ in atTop, minimalSpan m/(m:ℝ)^2 < b/a+δ := by
  obtain ⟨c,hc,hcomp⟩ := compare
  apply sharp_upper_limit_of_edge_estimates lowerEdge upperEdge ha hlo hhi
  intro η hη hη'
  obtain ⟨K,hK⟩ := hcomp ((η/4)*c) (by positivity)
  obtain ⟨hL,hU⟩ := shifted_edge_limits lowerEdge upperEdge K hlo hhi
  refine ⟨K,?_⟩
  filter_upwards [hK,hL.eventually (Ioi_mem_nhds ha),hU.eventually (Ioi_mem_nhds hb),
    eventually_gt_atTop (0:ℕ)] with m hh hmL hmU hm C hC
  let ν := 1/Real.sqrt C
  have hCc : 1≤C := (normalizationLevel_ge_one m).trans hC
  have hCp : 0<C := zero_lt_one.trans_le hCc
  have hν : 0<ν := one_div_pos.mpr (Real.sqrt_pos.mpr hCp)
  have hLo : 0<lowerEdge (m+K) := pos_of_mul_pos_right hmL (Nat.cast_nonneg _)
  have hUp : 0<upperEdge (m+K) := pos_of_mul_pos_left
    (by simpa only [div_eq_mul_inv] using hmU) (inv_nonneg.mpr (Nat.cast_nonneg _))
  obtain ⟨s,w,hs,heq,hRest⟩ := hh
  obtain ⟨hS,he⟩ := hRest ν hν (level_frequency_le hm hC)
  dsimp only
  intro f hf hd
  obtain ⟨ht₀,ht₁,ht₂⟩ := sinc_rayleigh_of_gaussian hη hη' hc hLo hUp s w hs heq hS he f hf hd
  simp only [levelMoment_eq_sinc]
  have cpos := inv_pos.mpr hCp
  refine ⟨mul_pos cpos ht₀,?_,?_⟩
  · rw [mul_left_comm ((1-η)*lowerEdge (m+K))]
    exact mul_lt_mul_of_pos_left ht₁ cpos
  · rw [mul_left_comm ((1+η)*upperEdge (m+K))]
    exact mul_lt_mul_of_pos_left ht₂ cpos

end ResetSpan.Newton
