import ResetSpan.TwoClusterPathData
import ResetSpan.SpanContactsReduction
import Mathlib.Analysis.Calculus.Taylor

/-! The outer site has nonnegative second variation along a minimizing two-cluster path. -/

noncomputable section
open scoped Topology
open Set Filter
namespace ResetSpan.Newton

/-- All sufficiently small nonzero parameters split the clusters into the
full family of distinct globally minimizing rates. -/
theorem TwoClusterPath.eventually_feasible {m : ℕ}
    {p a : Fin (m+1) → ℝ} {b : Fin 2 → ℕ} {c : Fin 2 → ℝ} {C : ℝ}
    (W : TwoClusterPath p a b c C) (hp : ∀ i,0<p i) (ha : StrictMono a) (ha0 : 0<a 0)
    (hc : StrictMono c) (hcp : ∀ i,0<c i) (hsize : ∑ i,b i=m+1) :
    ∀ᶠ t in 𝓝 (0:ℝ), t≠0 → feasible (m+1) (W.site t (Fin.last m)/a 0) := by
  let Q (t : ℝ) (j : Σ i,Fin (b i)) : ℝ :=
    W.center t j.1 + twoClusterSpacing j.1 t*centeredOffset j.2
  have hP (i : Fin (m+1)) : Tendsto (fun t => W.mass t i) (𝓝 0) (𝓝 (p i)) := by
    have hd := (show Continuous (fun v : Fin (m+1) → ℝ => v i) from continuous_apply i)
    simpa only [W.mass0,Function.comp_def] using (hd.continuousAt.comp W.mass_smooth.continuousAt).tendsto
  have hA (i : Fin (m+1)) : Tendsto (fun t => W.site t i) (𝓝 0) (𝓝 (a i)) := by
    have hd := (show Continuous (fun v : Fin (m+1) → ℝ => v i) from continuous_apply i)
    simpa only [W.site0,Function.comp_def] using (hd.continuousAt.comp W.site_smooth.continuousAt).tendsto
  have hQ (j : Σ i,Fin (b i)) : Tendsto (fun t => Q t j) (𝓝 0) (𝓝 (c j.1)) := by
    have hd : Continuous (twoClusterSpacing j.1) := by
      unfold twoClusterSpacing
      split <;> fun_prop
    have hj : ContinuousAt (fun t => W.center t j.1) 0 :=
      (continuous_apply j.1).continuousAt.comp W.center_smooth.continuousAt
    have hs : ContinuousAt (fun t : ℝ => twoClusterSpacing j.1 t*centeredOffset j.2) 0 :=
      hd.continuousAt.mul (continuousAt_const (y:=centeredOffset j.2))
    have hq : ContinuousAt (fun t => Q t j) 0 := hj.add hs
    simpa only [Q,W.center0,spacing_zero,zero_mul,add_zero] using hq.tendsto
  have hP' : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i,0<W.mass t i :=
    eventually_all.mpr fun i => (hP i).eventually (Ioi_mem_nhds (hp i))
  have hA' : ∀ᶠ t in 𝓝 (0:ℝ), StrictMono (W.site t) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i<j
    · have hsub := (hA j).sub (hA i)
      filter_upwards [hsub.eventually (Ioi_mem_nhds (sub_pos.mpr (ha h)))] with t ht _
      exact sub_pos.mp ht
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  have hQ' : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j,0<Q t j :=
    eventually_all.mpr fun j => (hQ j).eventually (Ioi_mem_nhds (hcp j.1))
  have hcross : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j : Σ i,Fin (b i),i.1≠j.1 → Q t i≠Q t j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i.1≠j.1
    · have hsub := (hQ i).sub (hQ j)
      filter_upwards [hsub.eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr (hc.injective.ne h)))] with t ht _
      exact sub_ne_zero.mp ht
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  have hcard : Fintype.card (Σ i,Fin (b i))=m+1 := by simpa using hsize
  filter_upwards [hP',hA',hQ',hcross,W.normalized,W.double_roots] with t hPt hAt hQt hCt hsum hpairs
  intro ht
  have hspacing (i : Fin 2) : twoClusterSpacing i t≠0 := by
    unfold twoClusterSpacing
    split
    · exact ht
    · exact pow_ne_zero _ ht
  have hinj : Function.Injective (Q t) := by
    intro i j hij
    by_cases h : i.1=j.1
    · obtain ⟨i,v⟩ := i
      obtain ⟨j,w⟩ := j
      simp only at h
      subst j
      have hh : twoClusterSpacing i t * centeredOffset v =
          twoClusterSpacing i t * centeredOffset w := by
        apply add_left_cancel
        exact hij
      have hv := mul_left_cancel₀ (hspacing i) hh
      have hval : (v.val:ℝ)=w.val := by
        unfold centeredOffset at hv
        linarith only [hv]
      have hw : v=w := Fin.ext (by exact_mod_cast hval)
      subst w
      rfl
    · exact (hCt i j h hij).elim
  rw [← W.fixed t]
  exact feasible_span_of_distinct_contacts hcard (W.mass t) (W.site t) (Q t) hsum hPt hAt
    (by rwa [W.fixed]) hinj hQt (fun j => hpairs j.1 j.2)

/-- The positive-spacing side of the same physical feasible path. -/
theorem TwoClusterPath.eventually_feasible_pos {m : ℕ}
    {p a : Fin (m+1) → ℝ} {b : Fin 2 → ℕ} {c : Fin 2 → ℝ} {C : ℝ}
    (W : TwoClusterPath p a b c C) (hp : ∀ i,0<p i) (ha : StrictMono a) (ha0 : 0<a 0)
    (hc : StrictMono c) (hcp : ∀ i,0<c i) (hsize : ∑ i,b i=m+1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), feasible (m+1) (W.site t (Fin.last m)/a 0) := by
  filter_upwards [(W.eventually_feasible hp ha ha0 hc hcp hsize).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hpos
  exact ht (show 0<t from hpos).ne'

private theorem second_nonnegative_of_local_min {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ ⊤ f 0) (hmin : IsLocalMin f 0) :
    0 ≤ iteratedDeriv 2 f 0 := by
  by_contra! hneg
  have h1 : ContDiffAt ℝ 1 (deriv f) 0 := hf.derivWithin (by simp)
  have h2 : ContDiffAt ℝ 0 (deriv (deriv f)) 0 := h1.derivWithin (by norm_num)
  have hcont : ContinuousAt (iteratedDeriv 2 f) 0 := by
    rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
    exact h2.continuousAt
  have hf2 : ContDiffAt ℝ 2 f 0 := hf.of_le (by simp)
  have hnear : ∀ᶠ x : ℝ in 𝓝 0,
      f 0≤f x ∧ iteratedDeriv 2 f x<0 ∧ ContDiffAt ℝ 2 f x :=
    hmin.and ((hcont.eventually (Iio_mem_nhds hneg)).and (hf2.eventually (by simp)))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let x := r/2
  have hx : 0<x := by dsimp [x]; positivity
  have hclose (z : ℝ) (hlo : 0≤z) (hhi : z≤x) : dist z 0<r := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hlo]
    dsimp [x] at hhi
    linarith
  have hD : ContDiffOn ℝ 2 f (uIcc 0 x) := by
    intro z hz
    rw [uIcc_of_le hx.le] at hz
    exact (hball (hclose z hz.1 hz.2)).2.2.contDiffWithinAt
  obtain ⟨z,hz,hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) hx.ne hD
  have hz' : z∈Ioo 0 x := by simpa only [uIoo_of_lt hx] using hz
  have hT : taylorWithinEval f 1 (uIcc 0 x) 0 x=f 0 := by
    have hj : iteratedDerivWithin 1 f (uIcc 0 x) 0=0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx.ne)
        (hf.of_le (by simp)) left_mem_uIcc,iteratedDeriv_one,hmin.deriv_eq_zero]
    rw [taylorWithinEval_succ f 0,taylor_within_zero_eval,hj,smul_zero,add_zero]
  rw [hT,sub_zero] at hrem
  have hnon : 0 ≤ f x-f 0 := sub_nonneg.mpr (hball (hclose x hx.le le_rfl)).1
  have hneg' : iteratedDeriv 2 f z<0 := (hball (hclose z hz'.1.le hz'.2.le)).2.1
  have hn : iteratedDeriv 2 f z * x^(1+1) / ((1+1).factorial:ℝ)<0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg' (pow_pos hx _)) (by positivity)
  exact (not_lt_of_ge hnon) (hrem ▸ hn)

/-- Along the actual two-sided split, the last site has a local minimum
because the first site stays fixed and no feasible span can lie below the infimum. -/
theorem TwoClusterPath.last_second_nonneg {m : ℕ}
    {p a : Fin (m+1) → ℝ} {b : Fin 2 → ℕ} {c : Fin 2 → ℝ} {C : ℝ}
    (W : TwoClusterPath p a b c C) (hp : ∀ i,0<p i) (ha : StrictMono a)
    (ha0 : 1≤a 0) (halast : a (Fin.last m)≤minimalSpan (m+1))
    (hc : StrictMono c) (hcp : ∀ i,0<c i) (hsize : ∑ i,b i=m+1) :
    0 ≤ iteratedDeriv 2 (fun t=>W.site t (Fin.last m)) 0 := by
  have hA0 : 0<a 0 := zero_lt_one.trans_le ha0
  have hbdd : BddBelow {B | feasible (m+1) B} := ⟨1,fun b hb => by
    obtain ⟨_,_,_,_,hab,_,_,_,_,_⟩ := hb
    exact (hab (0:Fin (m+1))).1.trans (hab 0).2⟩
  have hlast : a (Fin.last m)/a 0 ≤ minimalSpan (m+1) :=
    (div_le_self (hA0.le.trans (ha.monotone (Fin.zero_le _))) ha0).trans halast
  have hmin : IsLocalMin (fun t=>W.site t (Fin.last m)) 0 := by
    filter_upwards [W.eventually_feasible hp ha hA0 hc hcp hsize] with t ht
    by_cases hz : t=0
    · subst t
      exact le_rfl
    · apply (div_le_div_iff_of_pos_right hA0).mp
      rw [W.site0]
      exact hlast.trans (csInf_le hbdd (ht hz))
  have hSmooth : ContDiffAt ℝ ⊤ (fun t => W.site t (Fin.last m)) 0 := by
    have hproj : ContDiff ℝ ⊤ (fun v : Fin (m+1) → ℝ => v (Fin.last m)) := by fun_prop
    exact hproj.contDiffAt.comp _ W.site_smooth
  exact second_nonnegative_of_local_min hSmooth hmin

end ResetSpan.Newton
