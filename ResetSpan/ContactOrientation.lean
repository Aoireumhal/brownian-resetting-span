import ResetSpan.SpanContactsChebyshev
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The orientation of the outermost site variation at a two-cluster limiting layout.
The sign follows from the zero count and behavior on the negative real axis. -/

noncomputable section
open Set Finset Filter
open scoped Topology
namespace ResetSpan

theorem positive_left_of_even_jet {f : ℝ → ℝ} {q l : ℝ} {k : ℕ} (hl : l<q)
    (hf : ContDiff ℝ ⊤ f) (hjet : ∀ j≤2*k+1, iteratedDeriv j f q = 0)
    (hpos : 0 < iteratedDeriv (2*k+2) f q) :
    ∃ x ∈ Ioo l q, 0 < f x := by
  have hcont := hf.continuous_iteratedDeriv (m:=2*k+2) (by simp)
  obtain ⟨δ,hδ,hcircle⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (lt_mem_nhds hpos))
  let e := min ((q-l)/2) (δ/2)
  have he : 0<e := lt_min (by linarith) (by linarith)
  have heq : e≤(q-l)/2 := min_le_left _ _
  have hed : e≤δ/2 := min_le_right _ _
  let x := q-e
  have hx : x<q := by dsimp [x]; linarith
  obtain ⟨y,hy,hr⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2*k+1) hx.ne'
    ((hf.of_le (by simp)).contDiffOn)
  have hT : taylorWithinEval f (2*k+1) (uIcc q x) q x = 0 := by
    rw [taylor_within_apply]
    apply sum_eq_zero
    intro i hi
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx.ne')
      (hf.of_le (by simp)).contDiffAt left_mem_uIcc,hjet i (by simpa using mem_range.mp hi),smul_zero]
  rw [hT,sub_zero] at hr
  rw [uIoo_of_gt hx] at hy
  have hprom : 0 < iteratedDeriv (2*k+2) f y := hcircle (by
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hy.2.le)]
    dsimp [x] at hy
    linarith [hy.1])
  have hpow : 0 < (x-q)^(2*k+2) := by
    rw [show 2*k+2=2*(k+1) by omega,pow_mul]
    exact pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne)) _
  refine ⟨x,⟨by dsimp [x]; linarith,hx⟩,?_⟩
  rw [hr]
  exact div_pos (mul_pos hprom hpow) (by positivity)

private theorem affine_left_asymptotic (s : Finset ℝ) (w v : ℝ → ℝ) {a : ℝ}
    (ha : a ∈ s) (hmax : ∀ x∈s, x≤a) :
    Tendsto (fun t : ℝ => affineExponential s w v (-t)*Real.exp (-a*t)/t)
      atTop (𝓝 (-v a)) := by
  let E (x t : ℝ) := (w x/t-v x)*Real.exp ((x-a)*t)
  have base (x : ℝ) : Tendsto (fun t : ℝ => w x/t-v x) atTop (𝓝 (-v x)) := by
    simpa only [zero_sub] using (tendsto_const_nhds.div_atTop tendsto_id).sub
      (tendsto_const_nhds (x:=v x)) (f:=fun t : ℝ => w x/t)
  have entry (x : ℝ) (hx : x∈s) : Tendsto (E x) atTop (𝓝 (if x=a then -v a else 0)) := by
    by_cases heq : x=a
    · subst x
      simpa [E] using base a
    · have hn : x-a<0 := sub_neg.mpr (lt_of_le_of_ne (hmax x hx) heq)
      have he := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg hn).2 tendsto_id)
      simpa [E,heq] using (base x).mul he
  have hsum := tendsto_finsetSum s entry
  simp [ha] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [E,affineExponential,sum_mul,sum_div]
  apply sum_congr rfl
  intro x _
  rw [show (x-a)*t=(-x)*(-t)+(-a*t) by ring,Real.exp_add]
  field_simp
  ring

/-- The leading affine coefficient at the largest exponent is positive if an
even slow jet is positive and the remaining zero constraints saturate the system. -/
theorem two_cluster_outer_orientation (s d : Finset ℝ) (w v : ℝ → ℝ) {a qs qf : ℝ}
    (ha : a∈s) (hmax : ∀ x∈s,x≤a) (had : a∈d) (hv : ∀ x∉d,v x=0)
    (hs : 0<qs) (hsf : qs<qf) (k b : ℕ) (hdim : s.card+d.card=2*k+b+5)
    (h0 : affineExponential s w v 0=0)
    (hslow : ∀ j≤2*k+1,iteratedDeriv j (affineExponential s w v) qs=0)
    (hsp : 0 < iteratedDeriv (2*k+2) (affineExponential s w v) qs)
    (hfast : ∀ j≤b,iteratedDeriv j (affineExponential s w v) qf=0) :
    0<v a := by
  classical
  let f := affineExponential s w v
  have hf : ContDiff ℝ ⊤ f := by change ContDiff ℝ ⊤ (fun q : ℝ => ∑ x∈s,(w x+v x*q)*Real.exp (-x*q)); fun_prop
  have hnonzero : ¬ (∀ x∈s,w x=0 ∧ v x=0) := by
    intro hz
    have heq : affineExponential s w v = 0 := by
      funext t
      apply sum_eq_zero
      intro x hx
      simp [(hz x hx).1,(hz x hx).2]
    rw [heq] at hsp
    simp at hsp
  have tail (l : ℝ) (hl : l<qs) : JetZeros f (qf+1) l (2*k+2+(b+1)) := by
    convert JetZeros.cons hl (by linarith : qs<qf+1) hslow
      (JetZeros.cons hsf (by linarith : qf<qf+1) hfast (JetZeros.nil qf)) using 1
  have at0 : ∀ j≤0,iteratedDeriv j f 0=0 := by simpa [f] using h0
  have base (l : ℝ) (hl : l<0) : JetZeros f (qf+1) l (1+(2*k+2+(b+1))) :=
    JetZeros.cons hl (by linarith) at0 (tail 0 hs)
  have impossible {l : ℝ} {n : ℕ} (hn : s.card+d.card≤n) (hz:JetZeros f (qf+1) l n) : False :=
    hnonzero (affineExponential_chebyshev s d w v hv (hz.take hn))
  have hnv : v a≠0 := by
    intro hz
    have hv' (x : ℝ) (hx : x∉d.erase a) : v x=0 := by
      by_cases hxa : x=a
      · simpa [hxa] using hz
      · exact hv x (fun h => hx (mem_erase.mpr ⟨hxa,h⟩))
    apply hnonzero
    apply affineExponential_chebyshev s (d.erase a) w v hv'
    apply (base (-1) (by norm_num)).take
    rw [card_erase_of_mem had]
    have hdp := card_pos.mpr ⟨a,had⟩
    omega
  -- A second zero to the left of the slow center would exceed the dimension.
  have noL (x : ℝ) (hx : x<0) : f x≠0 := by
    intro hz
    have hz' : ∀ j≤0,iteratedDeriv j f x=0 := by simpa using hz
    exact impossible (by omega) (JetZeros.cons (by linarith : x-1<x) (by linarith : x<qf+1)
      hz' (base x hx))
  have noR (x : ℝ) (hx : x∈Ioo 0 qs) : f x≠0 := by
    intro hz
    have hz' : ∀ j≤0,iteratedDeriv j f x=0 := by simpa using hz
    exact impossible (by omega) (JetZeros.cons (by norm_num : (-1:ℝ)<0) (by linarith : 0<qf+1)
      at0 (JetZeros.cons hx.1 (by linarith [hx.2] : x<qf+1) hz' (tail x hx.2)))
  have hd0 : deriv f 0 ≠ 0 := by
    intro hz
    have hz' (j : ℕ) (hj : j≤1) : iteratedDeriv j f 0=0 := by
      interval_cases j <;> simp [f,h0,show deriv (affineExponential s w v) 0=0 from hz]
    exact impossible (by omega) (JetZeros.cons (by norm_num : (-1:ℝ)<0) (by linarith : 0<qf+1)
      hz' (tail 0 hs))
  obtain ⟨y,hy,hpy⟩ := positive_left_of_even_jet hs hf hslow hsp
  have hright (x : ℝ) (hx : x∈Ioo 0 qs) : 0≤f x := by
    by_contra! hbad
    obtain ⟨z,hz,he⟩ := intermediate_value_uIcc hf.continuous.continuousOn
      (show (0:ℝ) ∈ uIcc (f x) (f y) from mem_uIcc_of_le hbad.le hpy.le)
    exact noR z ⟨lt_of_lt_of_le (lt_min hx.1 hy.1) hz.1,lt_of_le_of_lt hz.2 (max_lt hx.2 hy.2)⟩ he
  by_contra! hn
  have hneg := lt_of_le_of_ne hn hnv
  have hlim := affine_left_asymptotic s w v ha hmax
  obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hlim.eventually (lt_mem_nhds (neg_pos.mpr hneg)))).exists
  have hft : 0<f (-t) := by
    change 0<affineExponential s w v (-t)
    exact pos_of_mul_pos_left ((div_pos_iff_of_pos_right ht).mp ht') (Real.exp_pos _).le
  have hleft (x : ℝ) (hx : x<0) : 0≤f x := by
    by_contra! hbad
    obtain ⟨z,hz,he⟩ := intermediate_value_uIcc hf.continuous.continuousOn
      (show (0:ℝ) ∈ uIcc (f x) (f (-t)) from mem_uIcc_of_le hbad.le hft.le)
    exact noL z (lt_of_le_of_lt hz.2 (max_lt hx (neg_lt_zero.mpr ht))) he
  apply hd0
  apply IsLocalMin.deriv_eq_zero
  filter_upwards [Iio_mem_nhds hs] with x hx
  change f 0 ≤ f x
  rw [show f 0=0 from h0]
  rcases lt_trichotomy x 0 with h | rfl | h
  · exact hleft x h
  · exact h0.ge
  · exact hright x ⟨h,hx⟩

end ResetSpan
