import ResetSpan.Disk
import ResetSpan.SpanContacts
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Asymptotics.Lemmas

noncomputable section
open Filter Set Metric Asymptotics
open scoped Topology
namespace ResetSpan

private theorem iteratedDeriv_real_restriction (F : ℂ → ℂ) (f : ℝ → ℝ)
    (hF : Differentiable ℂ F) (hf : ContDiff ℝ ⊤ f)
    (he : ∀ x : ℝ, F x = (f x : ℂ)) (n : ℕ) (x : ℝ) :
    iteratedDeriv n F (x : ℂ) = ((iteratedDeriv n f x : ℝ) : ℂ) := by
  induction n generalizing x with
  | zero => simpa using he x
  | succ n ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    have hFn : Differentiable ℂ (iteratedDeriv n F) := by
      exact ContDiff.differentiable_iteratedDeriv n (hF.contDiff (n := ⊤)) (by simp)
    have hfn : Differentiable ℝ (iteratedDeriv n f) := by
      exact ContDiff.differentiable_iteratedDeriv n hf (by simp)
    have h1 := ((hFn (x:ℂ)).hasDerivAt).comp_ofReal
    have h2 := ((hfn x).hasDerivAt).ofReal_comp
    exact h1.deriv.symm.trans ((congrArg (fun g : ℝ → ℂ => deriv g x) (funext ih)).trans h2.deriv)

private def diskToHalfPlane (m : ℝ) (w : ℂ) : ℂ := (m : ℂ)*((1+w)/(1-w))

private theorem diskToHalfPlane_nonzero_denominator {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    1-w ≠ 0 := by
  intro he
  have h : w = 1 := by linear_combination -he
  simp [h] at hw

private theorem diskToHalfPlane_re_pos {m : ℝ} (hm : 0<m)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 0 < (diskToHalfPlane m w).re := by
  have hd := diskToHalfPlane_nonzero_denominator hw
  have hn : ‖w‖<1 := by simpa [mem_ball,dist_zero_right] using hw
  have hs : Complex.normSq w < 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg w]
  have hsq : 0 < Complex.normSq (1-w) := Complex.normSq_pos.mpr hd
  unfold diskToHalfPlane
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,div_eq_mul_inv,
    Complex.mul_re,Complex.inv_re,Complex.inv_im]
  have hident : (1+w).re*((1-w).re/Complex.normSq (1-w)) -
       (1+w).im*(-(1-w).im/Complex.normSq (1-w)) =
       (1-Complex.normSq w)/Complex.normSq (1-w) := by
    simp [Complex.normSq_apply]
    field_simp
    ring
  rw [hident]
  exact mul_pos hm (div_pos (sub_pos.mpr hs) hsq)

private theorem halfPlaneToDisk_mem {m : ℝ} (hm : 0<m) {z : ℂ} (hz : 0<z.re) :
    (z-(m:ℂ))/(z+(m:ℂ)) ∈ ball (0 : ℂ) 1 := by
  have hden : z+(m:ℂ) ≠ 0 := by
    intro he
    have er := congrArg Complex.re he
    simp at er
    linarith
  have hs : ‖z-(m:ℂ)‖^2 < ‖z+(m:ℂ)‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.sub_re,
      Complex.add_im,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,sub_zero]
    nlinarith only [mul_pos hz hm]
  have h := norm_pos_iff.mpr hden
  rw [mem_ball,dist_zero_right,norm_div,div_lt_one h]
  nlinarith only [hs,norm_nonneg (z-(m:ℂ)),h]

private theorem diskToHalfPlane_right_inv {m : ℝ} (hm : 0<m) {z : ℂ} (hz : 0<z.re) :
    diskToHalfPlane m ((z-(m:ℂ))/(z+(m:ℂ))) = z := by
  have hden : z+(m:ℂ) ≠ 0 := by
    intro he
    have er := congrArg Complex.re he
    simp at er
    linarith
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold diskToHalfPlane
  rw [show 1+(z-(m:ℂ))/(z+(m:ℂ)) = 2*z/(z+(m:ℂ)) by field_simp; ring,
    show 1-(z-(m:ℂ))/(z+(m:ℂ)) = 2*(m:ℂ)/(z+(m:ℂ)) by field_simp; ring]
  field_simp

/-- The higher-order Schwarz bound for a bounded analytic function in the right half-plane. -/
private theorem halfPlane_schwarz {f : ℂ → ℂ} {m M : ℝ} {n : ℕ} (hm : 0<m)
    (hn : 0<n) (hf : DifferentiableOn ℂ f {z | 0<z.re})
    (hb : ∀ z : ℂ, 0<z.re → ‖f z‖≤M)
    (horder : n ≤ analyticOrderAt f (m : ℂ)) {z : ℂ} (hz : 0<z.re) :
    ‖f z‖ ≤ M*‖((m:ℂ)-z)/((m:ℂ)+z)‖^n := by
  let g := f ∘ diskToHalfPlane m
  have hzero : diskToHalfPlane m 0 = (m : ℂ) := by simp [diskToHalfPlane]
  have hd : DifferentiableOn ℂ (diskToHalfPlane m) (ball 0 1) := by
    intro w hw
    exact (show DifferentiableAt ℂ (diskToHalfPlane m) w by
      unfold diskToHalfPlane
      fun_prop (disch := exact diskToHalfPlane_nonzero_denominator hw)).differentiableWithinAt
  have hg : DifferentiableOn ℂ g (ball 0 1) :=
    hf.comp hd (fun _ hw => diskToHalfPlane_re_pos hm hw)
  have hfa : AnalyticAt ℂ f (m:ℂ) := hf.analyticAt (by
    have hop : IsOpen {w : ℂ | 0<w.re} := isOpen_lt continuous_const Complex.continuous_re
    exact hop.mem_nhds (by simpa using hm))
  obtain ⟨u, hua, hu⟩ := (natCast_le_analyticOrderAt hfa).mp horder
  have hg0 : g 0 = 0 := by
    change f (diskToHalfPlane m 0) = 0
    rw [hzero,Filter.EventuallyEq.eq_of_nhds hu]
    simp [hn.ne']
  have hb' : MapsTo g (ball 0 1) (closedBall (g 0) M) := by
    intro w hw
    rw [mem_closedBall,hg0,dist_zero_right]
    exact hb _ (diskToHalfPlane_re_pos hm hw)
  have hdc : ContinuousAt (diskToHalfPlane m) 0 := by
    unfold diskToHalfPlane
    fun_prop (disch := norm_num)
  let v (w : ℂ) := (2*(m:ℂ)/(1-w))^n*u (diskToHalfPlane m w)
  have hva : ContinuousAt v 0 := by
    apply ContinuousAt.mul
    · fun_prop (disch := norm_num)
    · have huf : ContinuousAt u (diskToHalfPlane m 0) := hzero ▸ hua.continuousAt
      exact huf.comp hdc
  have he : g =ᶠ[𝓝 0] fun w => w^n*v w := by
    have ht : Tendsto (diskToHalfPlane m) (𝓝 0) (𝓝 (m:ℂ)) := by
      rw [← hzero]
      exact hdc.tendsto
    filter_upwards [ht.eventually hu, ball_mem_nhds (0:ℂ) zero_lt_one] with w hw hmem
    have hden := diskToHalfPlane_nonzero_denominator hmem
    change f (diskToHalfPlane m w) = _
    rw [hw,smul_eq_mul,show diskToHalfPlane m w-(m:ℂ) = w*(2*(m:ℂ)/(1-w)) by
      unfold diskToHalfPlane
      field_simp; ring, mul_pow]
    dsimp [v]
    ring
  have hn' : n-1<n := by omega
  have hlo : (g · - g 0) =o[𝓝 0] fun w : ℂ => ‖w-0‖^(n-1) := by
    have hh := (isLittleO_pow_pow hn' (𝕜 := ℂ)).mul_isBigO
      (isBigO_const_of_tendsto hva (one_ne_zero (α := ℂ)))
    rw [hg0]
    simpa only [sub_zero,mul_one,isLittleO_norm_right,← norm_pow] using hh.congr' he.symm
      (Filter.EventuallyEq.rfl)
  have hbound := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hg hb' hlo
    (halfPlaneToDisk_mem hm hz)
  rw [hg0,dist_zero_right,dist_zero_right,div_one,show n-1+1=n by omega] at hbound
  change ‖f (diskToHalfPlane m ((z-(m:ℂ))/(z+(m:ℂ))))‖ ≤ _ at hbound
  rw [diskToHalfPlane_right_inv hm hz] at hbound
  have heq : ((m:ℂ)-z)/((m:ℂ)+z) = -((z-(m:ℂ))/(z+(m:ℂ))) := by
    rw [add_comm (m:ℂ) z, ← neg_div]
    congr 1
    ring
  rwa [heq,norm_neg]

variable {ι : Type*} [Fintype ι]

/-- Numerator of the scaled Brownian contact error. -/
def probabilityBulkError (p y : ι → ℝ) (c : ℝ) (z : ℂ) : ℂ :=
  (z^2+(c:ℂ)^2)*complexLap p y z-(c:ℂ)^2

/-- A high-order physical contact bounds its scaled transform error throughout the open
right half-plane. -/
theorem probability_bulk_bound (p a : ι → ℝ) (hp : ∀ i, 0≤p i) (ha : ∀ i, 0≤a i)
    (hs : ∑ i, p i = 1) {C q m : ℝ} (hC : 0<C) (hq : 0<q) (hm : 0<m)
    {k : ℕ} (hk : 0<k)
    (hjet : ∀ j<2*k, iteratedDeriv j (contact p a C) q=0)
    {z : ℂ} (hz : 0<z.re) :
    let y := fun i => q*a i/m
    let c := m*contactFrequency (C*q^2)
    ‖probabilityBulkError p y c z‖ ≤
      (1+2*c^2)*‖1+z‖^2*‖((m:ℂ)-z)/((m:ℂ)+z)‖^(2*k) := by
  intro y c
  let F (w : ℂ) := (1+(C:ℂ)*w^2)*complexLap p a w-1
  have hF : Differentiable ℂ F := by unfold F complexLap; fun_prop
  have hreal (x : ℝ) : F x = (contact p a C x : ℂ) := by
    simp [F,contact,complexLap_real]
  have hf : ContDiff ℝ ⊤ (contact p a C) := by unfold contact laplace; fun_prop
  have hFo : (2*k : ℕ) ≤ analyticOrderAt F (q:ℂ) := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hF.analyticAt _)]
    intro j hj
    rw [iteratedDeriv_real_restriction F (contact p a C) hF hf hreal,
      hjet j hj,Complex.ofReal_zero]
  have hc : c^2*C*q^2 = m^2 := by
    have hsq : (Real.sqrt (C*q^2))^2 = C*q^2 :=
      Real.sq_sqrt (by positivity)
    have hn : Real.sqrt (C*q^2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    dsimp [c,contactFrequency]
    rw [mul_pow,inv_pow,hsq]
    field_simp
  have hcc : (c:ℂ)^2*(C:ℂ)*(q:ℂ)^2 = (m:ℂ)^2 := by exact_mod_cast hc
  let G := probabilityBulkError p y c
  let f (w : ℂ) := G w/(1+w)^2
  have he (w : ℂ) : G w = (c:ℂ)^2*F ((q:ℂ)*w/(m:ℂ)) := by
    have hl : complexLap p y w = complexLap p a ((q:ℂ)*w/(m:ℂ)) := by
      unfold complexLap
      apply Finset.sum_congr rfl
      intro i _
      dsimp [y]
      push_cast
      ring_nf
    have hcoef : w^2+(c:ℂ)^2 =
        (c:ℂ)^2*(1+(C:ℂ)*((q:ℂ)*w/(m:ℂ))^2) := by
      have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      field_simp
      linear_combination -w^2*hcc
    dsimp [G,probabilityBulkError,F]
    rw [hl,hcoef]
    ring
  have hden (w : ℂ) (hw : 0<w.re) : 1+w ≠ 0 := by
    intro hh
    have hr := congrArg Complex.re hh
    simp at hr
    linarith
  have hdiff : DifferentiableOn ℂ f {w | 0<w.re} := by
    intro w hw
    exact (show DifferentiableAt ℂ f w by
      unfold f G probabilityBulkError complexLap
      fun_prop (disch := exact pow_ne_zero _ (hden w hw))).differentiableWithinAt
  have hfBound (w : ℂ) (hw : 0<w.re) : ‖f w‖ ≤ 1+2*c^2 := by
    have hn1 : 1 ≤ ‖1+w‖^2 := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.one_re,Complex.one_im,zero_add]
      nlinarith [sq_nonneg w.re,sq_nonneg w.im]
    have hn2 : ‖w‖^2 ≤ ‖1+w‖^2 := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.one_re,Complex.one_im,zero_add]
      nlinarith
    have hL : ‖complexLap p y w‖≤1 := by
      refine (complexLap_norm p y hp _).trans ?_
      rw [← hs]
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_of_le_one_right (hp i)
      have hy : 0 ≤ y i := div_nonneg (mul_nonneg hq.le (ha i)) hm.le
      apply Real.exp_le_one_iff.mpr
      rw [neg_mul]
      exact neg_nonpos.mpr (mul_nonneg hy hw.le)
    have hT : ‖w^2+(c:ℂ)^2‖ ≤ ‖w‖^2+c^2 := by
      calc
        _ ≤ ‖w^2‖+‖(c:ℂ)^2‖ := norm_add_le _ _
        _ = _ := by rw [Complex.norm_pow,Complex.norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have hG : ‖G w‖ ≤ (1+2*c^2)*‖1+w‖^2 := calc
      _ ≤ ‖w^2+(c:ℂ)^2‖*‖complexLap p y w‖+c^2 := by
        calc
          _ ≤ ‖(w^2+(c:ℂ)^2)*complexLap p y w‖+‖(c:ℂ)^2‖ := norm_sub_le _ _
          _ = _ := by rw [Complex.norm_mul,Complex.norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      _ ≤ ‖w‖^2+2*c^2 := by
        have hh := mul_le_mul_of_nonneg_left hL (norm_nonneg (w^2+(c:ℂ)^2))
        linarith
      _ ≤ _ := by nlinarith only [hn2,mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hn1)]
    rw [show ‖f w‖ = ‖G w‖/‖1+w‖^2 by rw [norm_div,norm_pow]]
    exact (div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hden w hw)))).mpr hG
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hsc (w : ℂ) : (q:ℂ)*w/(m:ℂ)-(q:ℂ) = (w-(m:ℂ))*((q:ℂ)/(m:ℂ)) := by
    field_simp
  have hmap : Tendsto (fun w : ℂ => (q:ℂ)*w/(m:ℂ)) (𝓝 (m:ℂ)) (𝓝 (q:ℂ)) := by
    have hh : Continuous (fun w : ℂ => (q:ℂ)*w/(m:ℂ)) := by fun_prop
    simpa [hm'] using hh.tendsto (m:ℂ)
  have hfA : AnalyticAt ℂ f (m:ℂ) := by
    have hop : IsOpen {w : ℂ | 0<w.re} := isOpen_lt continuous_const Complex.continuous_re
    exact hdiff.analyticAt (hop.mem_nhds (by simpa using hm))
  have hfo : (2*k : ℕ) ≤ analyticOrderAt f (m:ℂ) := by
    obtain ⟨u,hu,heu⟩ := (natCast_le_analyticOrderAt (hF.analyticAt _)).mp hFo
    apply (natCast_le_analyticOrderAt hfA).mpr
    refine ⟨fun w => (c:ℂ)^2*((q:ℂ)/(m:ℂ))^(2*k)*u ((q:ℂ)*w/(m:ℂ))/(1+w)^2, ?_, ?_⟩
    · have hu' : AnalyticAt ℂ u ((q:ℂ)*(m:ℂ)/(m:ℂ)) := by simpa [hm'] using hu
      have hua := hu'.comp (f := fun w : ℂ => (q:ℂ)*w/(m:ℂ)) (show AnalyticAt ℂ (fun w : ℂ => (q:ℂ)*w/(m:ℂ)) (m:ℂ) by fun_prop)
      fun_prop (disch := exact pow_ne_zero _ (hden _ (by simpa using hm)))
    · filter_upwards [hmap.eventually heu] with w hw
      dsimp [f]
      rw [he,hw,hsc,mul_pow,smul_eq_mul]
      ring
  have hb := halfPlane_schwarz hm (show 0<2*k by omega) hdiff hfBound hfo hz
  have hn : 0 < ‖1+z‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hden z hz))
  rw [show ‖f z‖ = ‖G z‖/‖1+z‖^2 by rw [norm_div,norm_pow],div_le_iff₀ hn] at hb
  simpa [G,mul_assoc,mul_comm,mul_left_comm] using hb

end ResetSpan
