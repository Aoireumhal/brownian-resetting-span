import ResetSpan.DistributionLayout
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Sharp quadratic growth of the limiting reset CDF and its quantile error bound. -/
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace ResetSpan

/-- Limit of the probability-weighted reset CDF on the unit interval. -/
def resetLimitCDF (t : ℝ) := 1-Real.cos ((Real.pi/2)*t)

/-- Inverse of the limiting reset CDF on the unit interval. -/
def resetLimitQuantile (p : ℝ) := (2/Real.pi)*Real.arccos (1-p)

/-- The CDF increases by at least the squared spatial displacement. Equality
is attained by the two endpoints of the unit interval. -/
theorem resetLimitCDF_sub_ge_sq {s t : ℝ} (s0 : 0≤s) (st : s≤t) (t1 : t≤1) :
    (t-s)^2≤resetLimitCDF t-resetLimitCDF s := by
  let d := t-s
  have d0 : 0≤d := sub_nonneg.mpr st
  have d1 : d≤1 := by dsimp [d]; linarith
  have pi0 := Real.pi_pos
  have c := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ)∈Icc 0 Real.pi from ⟨le_rfl,pi0.le⟩)
    (show Real.pi/4∈Icc 0 Real.pi from ⟨by positivity,by linarith⟩)
    (sub_nonneg.mpr d1) d0 (show (1-d)+d=1 by ring)
  have chord : d*Real.sin (Real.pi/4)≤Real.sin ((Real.pi/4)*d) := by
    simpa only [smul_eq_mul,mul_zero,zero_add,Real.sin_zero,mul_comm d (Real.pi/4)] using c
  have compare : Real.sin ((Real.pi/4)*d)≤Real.sin ((Real.pi/4)*(s+t)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [mul_nonneg (by positivity : 0≤Real.pi/4) d0])
      (by nlinarith only [mul_le_mul_of_nonneg_left (show s+t≤2 by linarith) (by positivity : 0≤Real.pi/4)])
      (mul_le_mul_of_nonneg_left (by dsimp [d]; linarith) (by positivity))
  have a0 : 0≤d*Real.sin (Real.pi/4) := by rw [Real.sin_pi_div_four]; positivity
  have product := mul_le_mul (chord.trans compare) chord a0 (a0.trans (chord.trans compare))
  have half : Real.sin (Real.pi/4)^2=1/2 := by
    rw [Real.sin_pi_div_four,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    norm_num
  have eq : resetLimitCDF t-resetLimitCDF s =
      2*Real.sin ((Real.pi/4)*(s+t))*Real.sin ((Real.pi/4)*d) := by
    unfold resetLimitCDF
    rw [show 1-Real.cos ((Real.pi/2)*t)-(1-Real.cos ((Real.pi/2)*s))=
      Real.cos ((Real.pi/2)*s)-Real.cos ((Real.pi/2)*t) by ring,Real.cos_sub_cos]
    rw [show ((Real.pi/2)*s+(Real.pi/2)*t)/2=(Real.pi/4)*(s+t) by ring]
    rw [show ((Real.pi/2)*s-(Real.pi/2)*t)/2=-((Real.pi/4)*d) by dsimp [d]; ring,
      Real.sin_neg]
    ring
  rw [eq]
  have square : (d*Real.sin (Real.pi/4))*(d*Real.sin (Real.pi/4))=(t-s)^2/2 := by
    calc
      _ = d^2*Real.sin (Real.pi/4)^2 := by ring
      _ = _ := by rw [half]; dsimp [d]; ring
  rw [square] at product
  linarith only [product]

/-- Uniform CDF error controls all finite quantile choices. The left-mass
condition is expressed at every strictly smaller cutoff, so atoms at the
chosen quantile cause no loss in the estimate. -/
theorem resetQuantile_error_of_uniform_CDF {G : ℝ→ℝ} {ε q m : ℝ}
    (ε0 : 0≤ε) (qmem : q∈Icc 0 1) (mmem : m∈Icc 0 1)
    (close : ∀ t∈Icc (0:ℝ) 1, |G t-resetLimitCDF t|≤ε)
    (below : ∀ t∈Icc (0:ℝ) 1, t<m → G t≤resetLimitCDF q)
    (through : resetLimitCDF q≤G m) :
    |m-q|≤Real.sqrt ε := by
  have lo : resetLimitCDF q-resetLimitCDF m≤ε :=
    sub_le_sub_right through _ |>.trans (abs_le.mp (close m mmem)).2
  have hi : resetLimitCDF m≤resetLimitCDF q+ε := by
    rcases mmem.1.eq_or_lt with zero|pos
    · rw [←zero]
      have c := Real.cos_le_one ((Real.pi/2)*q)
      unfold resetLimitCDF
      simp
      linarith only [c,ε0]
    · have cont : Continuous resetLimitCDF := by unfold resetLimitCDF; fun_prop
      apply le_of_tendsto (cont.continuousAt.continuousWithinAt (s:=Iio m)).tendsto
      filter_upwards [Ico_mem_nhdsLT pos] with x hx
      have xm : x∈Icc (0:ℝ) 1 := ⟨hx.1,hx.2.le.trans mmem.2⟩
      linarith only [(abs_le.mp (close x xm)).1,below x xm hx.2]
  have sq : (m-q)^2≤ε := by
    rcases le_total q m with h|h
    · exact (resetLimitCDF_sub_ge_sq qmem.1 h mmem.2).trans (by linarith)
    · rw [show (m-q)^2=(q-m)^2 by ring]
      exact (resetLimitCDF_sub_ge_sq mmem.1 h qmem.2).trans lo
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
  rwa [sq_abs,Real.sq_sqrt ε0]

/-- For a finitely supported reset law, the weighted masses below and through
a selected quantile yield the same square-root error bound at every
interior probability level. -/
theorem finite_reset_quantile_error {k : ℕ} (L : MinimizingContactLayout k)
    {ε p m : ℝ} (ε0 : 0≤ε) (level : p∈Ioo 0 1)
    (close : ∀ t∈Icc (0:ℝ) 1,
      |(∑ i ∈ Finset.univ.filter (fun i => L.location i≤t), L.p i)-resetLimitCDF t|≤ε)
    (strictMass : (∑ i ∈ Finset.univ.filter (fun i => L.location i<m), L.p i)≤p)
    (closedMass : p≤∑ i ∈ Finset.univ.filter (fun i => L.location i≤m), L.p i) :
    |m-resetLimitQuantile p|≤Real.sqrt ε := by
  have mmem : m∈Icc (0:ℝ) 1 := by
    constructor
    · by_contra! bad
      have zero : (∑ i ∈ Finset.univ.filter (fun i => L.location i≤m), L.p i)=0 := by
        rw [Finset.sum_filter]
        have absent (i : Fin k) : ¬L.location i≤m :=
          not_le_of_gt (bad.trans_le (L.location_mem i).1)
        simp [absent]
      rw [zero] at closedMass
      exact (not_lt_of_ge closedMass) level.1
    · by_contra! bad
      have whole : (∑ i ∈ Finset.univ.filter (fun i => L.location i<m), L.p i)=1 := by
        rw [Finset.sum_filter]
        have present (i : Fin k) : L.location i<m := (L.location_mem i).2.trans_lt bad
        simpa [present] using L.weights_sum
      rw [whole] at strictMass
      exact (not_lt_of_ge strictMass) level.2
  let q := resetLimitQuantile p
  have qmem : q∈Icc (0:ℝ) 1 := by
    have ar0 := Real.arccos_nonneg (1-p)
    have ar1 := (Real.arccos_lt_pi_div_two.mpr (by linarith [level.2] : 0<1-p)).le
    have h := mul_le_mul_of_nonneg_left ar1 (by positivity : 0≤2/Real.pi)
    have eq : (2/Real.pi)*(Real.pi/2)=1 := by field_simp
    rw [eq] at h
    exact ⟨mul_nonneg (by positivity) ar0,h⟩
  have qp : resetLimitCDF q=p := by
    have angle : (Real.pi/2)*q=Real.arccos (1-p) := by
      dsimp [q,resetLimitQuantile]
      field_simp
    unfold resetLimitCDF
    rw [angle,Real.cos_arccos (by linarith [level.2]) (by linarith [level.1])]
    ring
  apply resetQuantile_error_of_uniform_CDF ε0 qmem mmem close
  · intro t _ ht
    rw [qp]
    apply le_trans _ strictMass
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
        (Finset.mem_filter.mp hi).2.trans_lt ht⟩
    · exact fun i _ _ => L.weights_nonneg i
  · rwa [qp]

end ResetSpan
