import ResetSpan.SlowSplit
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ResetSpan.Newton

theorem strip_slice {I : Set ℝ} (hI : IsOpen I) {F : ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F.uncurry (I ×ˢ univ)) {δ : ℝ} (hδ : δ∈I) (x : ℝ) :
    ContDiffAt ℝ ∞ (F δ) x := by
  have h := hF.contDiffAt ((hI.prod isOpen_univ).mem_nhds (show (δ,x)∈I ×ˢ univ from ⟨hδ,trivial⟩))
  exact h.comp x (by fun_prop : ContDiffAt ℝ ∞ (fun x : ℝ => (δ,x)) x)

theorem smooth_right_deriv {I : Set ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F.uncurry (I ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : ℝ×ℝ => deriv (F p.1) p.2) (I ×ˢ univ) := by
  have hR := ContDiffOn.fderiv_right (n:=∞) isOpen_univ (by simpa using hF)
  simpa only [fderiv_apply_one_eq_deriv] using (hR.clm_apply
    (contDiffOn_const (c:=(1:ℝ))))

theorem smooth_left_deriv {I : Set ℝ} (hI : IsOpen I) {F : ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F.uncurry (I ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : ℝ×ℝ => deriv (fun δ => F δ p.2) p.1) (I ×ˢ univ) := by
  have hR := ContDiffOn.fderiv_left (n:=∞) hI (by simpa using hF)
  simpa only [fderiv_apply_one_eq_deriv] using (hR.clm_apply
    (contDiffOn_const (c:=(1:ℝ))))

private theorem smooth_division {I : Set ℝ} (hI : IsOpen I)
    (F : ℝ → ℝ → ℝ) (hF : ContDiffOn ℝ ∞ F.uncurry (I ×ˢ univ))
    (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r) :
    ∃ Q : ℝ → ℝ → ℝ, ContDiffOn ℝ ∞ Q.uncurry (I ×ˢ univ) ∧
      (∀ δ ∈ I, ∀ x, F δ x-F δ (r δ)=(x-r δ)*Q δ x) ∧
      (∀ δ ∈ I, Q δ (r δ)=deriv (F δ) (r δ)) := by
  let d (p : ℝ×ℝ) := deriv (F p.1) p.2
  have hd : ContDiffOn ℝ ∞ d (I ×ˢ univ) := smooth_right_deriv hF
  let point (p : ℝ×ℝ) (t : ℝ) := (p.1,r p.1+t*(p.2-r p.1))
  let f (p : ℝ×ℝ) (t : ℝ) := d (point p t)
  let Q (δ x : ℝ) := ∫ t in Ioc (0:ℝ) 1, f (δ,x) t
  have hpoint : ContDiff ℝ ∞ point.uncurry := by dsimp [point]; fun_prop
  have hf : ContDiffOn ℝ ∞ f.uncurry ((I ×ˢ univ) ×ˢ Icc 0 1) :=
    hd.comp hpoint.contDiffOn (by intro p hp; exact ⟨hp.1.1,trivial⟩)
  have hQ : ContDiffOn ℝ ∞ Q.uncurry (I ×ˢ univ) := by
    have hq (n : ℕ) : ContDiffOn ℝ n Q.uncurry (I ×ˢ univ) :=
      (hf.of_le (by simp)).parametric_integral (hI.prod isOpen_univ) isCompact_Icc
        Ioc_subset_Icc_self (measure_Ioc_lt_top (μ:=volume)).ne
    exact contDiffOn_infty.mpr hq
  refine ⟨Q,hQ,?_,?_⟩
  · intro δ hδ x
    let g (t : ℝ) := F δ (r δ+t*(x-r δ))
    have hDiff (t : ℝ) : HasDerivAt g ((x-r δ)*f (δ,x) t) t := by
      have hu := ((strip_slice hI hF hδ (r δ+t*(x-r δ))).differentiableAt (by simp)).hasDerivAt
      have ht : HasDerivAt (fun t : ℝ => r δ+t*(x-r δ)) (x-r δ) t := by
        simpa using (((hasDerivAt_id t).mul_const (x-r δ)).const_add (r δ))
      convert hu.comp t ht using 1
      · rfl
      · change (x-r δ)*deriv (F δ) (r δ+t*(x-r δ)) =
          deriv (F δ) (r δ+t*(x-r δ))*(x-r δ)
        exact mul_comm _ _
    have hcont : Continuous (fun t => (x-r δ)*f (δ,x) t) := by
      apply continuous_const.mul
      have hd' : Continuous (fun z => d (δ,z)) :=
        continuous_iff_continuousAt.mpr fun z =>
          ((hd.contDiffAt ((hI.prod isOpen_univ).mem_nhds (show (δ,z)∈I×ˢuniv from
            ⟨hδ,trivial⟩))).continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
      exact hd'.comp (by fun_prop)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDiff t)
      (hcont.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le (by norm_num)] at hi
    simpa [Q,g] using hi.symm
  · intro δ _
    simp [Q,f,point,d]

private theorem smooth_factor_double {I : Set ℝ} (hI : IsOpen I)
    (F : ℝ → ℝ → ℝ) (hF : ContDiffOn ℝ ∞ F.uncurry (I ×ˢ univ))
    (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r)
    (hz : ∀ δ ∈ I, δ≠0 → F δ (r δ)=0 ∧ deriv (F δ) (r δ)=0) :
    ∃ Q : ℝ → ℝ → ℝ, ContDiffOn ℝ ∞ Q.uncurry (I ×ˢ univ) ∧
      ∀ δ ∈ I, δ≠0 → ∀ x, F δ x=(x-r δ)^2*Q δ x := by
  obtain ⟨G,hG,hdecomp,hder⟩ := smooth_division hI F hF r hr
  obtain ⟨Q,hQ,hQdecomp,_⟩ := smooth_division hI G hG r hr
  refine ⟨Q,hQ,?_⟩
  intro δ hδ hd x
  obtain ⟨hF0,hF1⟩ := hz δ hδ hd
  have hG0 : G δ (r δ)=0 := (hder δ hδ).trans hF1
  have h1 := hdecomp δ hδ x
  have h2 := hQdecomp δ hδ x
  rw [hF0,sub_zero] at h1
  rw [hG0,sub_zero] at h2
  rw [h1,h2]
  ring


theorem strip_param {I : Set ℝ} (hI : IsOpen I) {F : ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F.uncurry (I ×ˢ univ)) {δ : ℝ} (hδ : δ∈I) (x : ℝ) :
    ContDiffAt ℝ ∞ (fun δ => F δ x) δ := by
  have h := hF.contDiffAt ((hI.prod isOpen_univ).mem_nhds (show (δ,x)∈I ×ˢ univ from ⟨hδ,trivial⟩))
  exact h.comp δ (by fun_prop : ContDiffAt ℝ ∞ (fun δ : ℝ => (δ,x)) δ)

/-- A locally smooth function with finitely many distinct double roots at
nonzero parameter values has a smooth factorization through their product.
Continuity retains the identity at coincidence. -/
theorem smooth_split_factor {ι : Type*} [DecidableEq ι] {I : Set ℝ}
    (hI : IsOpen I) (hi : (0:ℝ)∈I) (s : Finset ι) (r : ι → ℝ → ℝ)
    (hr : ∀ i∈s,ContDiff ℝ ∞ (r i))
    (hrNe : ∀ δ∈I,δ≠0 → Set.InjOn (fun i => r i δ) s)
    (F : ℝ → ℝ → ℝ) (hF : ContDiffOn ℝ ∞ F.uncurry (I ×ˢ univ))
    (hz : ∀ δ∈I,δ≠0 → ∀ i∈s, F δ (r i δ)=0 ∧ deriv (F δ) (r i δ)=0) :
    ∃ H : ℝ → ℝ → ℝ, ContDiffOn ℝ ∞ H.uncurry (I ×ˢ univ) ∧
      ∀ δ∈I, ∀ x, F δ x=(∏ i∈s,(x-r i δ)^2)*H δ x := by
  have aux : ∃ H : ℝ → ℝ → ℝ, ContDiffOn ℝ ∞ H.uncurry (I ×ˢ univ) ∧
      ∀ δ∈I, δ≠0 → ∀ x, F δ x=(∏ i∈s,(x-r i δ)^2)*H δ x := by
    induction s using Finset.induction_on generalizing F with
    | empty => exact ⟨F,hF,fun _ _ _ _ => by simp⟩
    | @insert a s ha ih =>
      obtain ⟨Q,hQ,hQf⟩ := smooth_factor_double hI F hF (r a) (hr a (Finset.mem_insert_self _ _))
        (fun δ hδ hd => hz δ hδ hd a (Finset.mem_insert_self _ _))
      have hsub : s⊆insert a s := Finset.subset_insert _ _
      have hQz : ∀ δ∈I, δ≠0 → ∀ i∈s, Q δ (r i δ)=0 ∧ deriv (Q δ) (r i δ)=0 := by
        intro δ hδ hd i hii
        have hne : r i δ≠r a δ := by
          intro he
          have hEq := hrNe δ hδ hd (hsub hii) (Finset.mem_insert_self _ _) he
          exact ha (hEq ▸ hii)
        obtain ⟨hz0,hz1⟩ := hz δ hδ hd i (hsub hii)
        have hr0 : (r i δ-r a δ)^2≠0 := pow_ne_zero _ (sub_ne_zero.mpr hne)
        rw [hQf δ hδ hd] at hz0
        have hQ0 : Q δ (r i δ)=0 := (mul_eq_zero.mp hz0).resolve_left hr0
        have hD := (((hasDerivAt_id (r i δ)).sub_const (r a δ)).pow 2).mul
          ((strip_slice hI hQ hδ (r i δ)).differentiableAt (by simp)).hasDerivAt
        have hQeq : F δ = (fun x => (x-r a δ)^2*Q δ x) := funext (hQf δ hδ hd)
        have hD' := hD.deriv
        change deriv (fun x => (x-r a δ)^2*Q δ x) (r i δ) = _ at hD'
        rw [hQeq,hD'] at hz1
        simp only [id_eq,Pi.pow_apply, hQ0,mul_zero,zero_add] at hz1
        exact ⟨hQ0,(mul_eq_zero.mp hz1).resolve_left hr0⟩
      obtain ⟨H,hH,hHe⟩ := ih (fun i hi => hr i (hsub hi))
        (fun δ hδ hd => (hrNe δ hδ hd).mono hsub) Q hQ hQz
      refine ⟨H,hH,?_⟩
      intro δ hδ hd x
      rw [Finset.prod_insert ha,hQf δ hδ hd x,hHe δ hδ hd x,mul_assoc]
  obtain ⟨H,hH,hPf⟩ := aux
  refine ⟨H,hH,?_⟩
  intro δ hδ x
  by_cases hδ0 : δ=0
  · subst δ
    have hleft := ((strip_param hI hF hi x).continuousAt).tendsto.mono_left
      (nhdsWithin_le_nhds : (𝓝[≠] (0:ℝ)) ≤ 𝓝 0)
    have hright : ContinuousAt (fun δ => (∏ i∈s,(x-r i δ)^2)*H δ x) 0 := by
      apply ContinuousAt.mul
      · apply Continuous.continuousAt
        exact continuous_finsetProd _ fun i hii =>
          (continuous_const.sub (hr i hii).continuous).pow _
      · exact (strip_param hI hH hi x).continuousAt
    have hrel : (fun δ => F δ x) =ᶠ[𝓝[≠] (0:ℝ)]
        (fun δ => (∏ i∈s,(x-r i δ)^2)*H δ x) := by
      have he : ∀ᶠ y in 𝓝 (0:ℝ), y∈I := hI.mem_nhds hi
      filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
        with y hy hy0
      exact hPf y hy hy0 x
    exact tendsto_nhds_unique (hleft.congr' hrel) (hright.tendsto.mono_left nhdsWithin_le_nhds)
  · exact hPf δ hδ hδ0 x

end ResetSpan.Newton
