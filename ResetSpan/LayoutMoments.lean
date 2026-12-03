import ResetSpan.MinimizingDistributions

/-! Moments of the two physical location laws, relative to the farthest site. -/
noncomputable section
open Filter
open scoped Topology
namespace ResetSpan

/-- All moments of the limiting law for equally sampled sites. -/
theorem equal_site_moment_tendsto {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) (k : ℕ) :
    Tendsto (fun n => (∑ i, ((L n).location i)^k)/(N n : ℝ)) atTop
      (𝓝 ((catalan k : ℝ)/4^k)) := by
  rw [← HardEdge.laguerreBulkIntegral_monomial]
  exact tendsto_physicalEqualSite_average hN L _ (continuous_id.pow k)

def resetLocationMoment (k : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..1, (Real.pi/2)*Real.sin ((Real.pi/2)*x)*x^k

theorem reset_location_moment_tendsto {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) (k : ℕ) :
    Tendsto (fun n => ∑ i, (L n).p i*((L n).location i)^k) atTop
      (𝓝 (resetLocationMoment k)) :=
  weighted_site_average_tendsto hN L _ (continuous_id.pow k)

theorem resetLocationMoment_one : resetLocationMoment 1=2/Real.pi := by
  let c := Real.pi/2
  have cp : c≠0 := by dsimp [c];positivity
  let F := fun x : ℝ => -x*Real.cos (c*x)+Real.sin (c*x)/c
  let G := fun x : ℝ => c*Real.sin (c*x)*x
  have der (x : ℝ) : HasDerivAt F (G x) x := by
    have hc := (hasDerivAt_id x).const_mul c
    convert ((hasDerivAt_id x).neg.mul hc.cos).add (hc.sin.div_const c) using 1
    · rfl
    · dsimp [G]
      field_simp
      ring
  have cont : Continuous G := by dsimp [G];fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun x _ => der x) (cont.intervalIntegrable ..)
  simpa [F,G,c,resetLocationMoment,div_div_eq_mul_div] using h

theorem resetLocationMoment_zero : resetLocationMoment 0=1 := by
  simpa only [resetLocationMoment,resetSineDensity,pow_zero,mul_one,MeasureTheory.integral_const,
    MeasureTheory.probReal_univ,one_smul] using (integral_resetSineMeasure (fun _ => (1:ℝ))).symm

/-- Two integrations by parts give an explicit recurrence for all moments
of the actual resetting law. -/
theorem resetLocationMoment_recurrence (k : ℕ) :
    resetLocationMoment (k+2) = (k+2:ℝ)*(2/Real.pi) -
      (k+2:ℝ)*(k+1)*(2/Real.pi)^2*resetLocationMoment k := by
  let c := Real.pi/2
  let a := (k+2:ℝ)
  let h := a*(k+1)/c^2
  have cp : c≠0 := by dsimp [c];positivity
  let F (x : ℝ) := -(x^(k+2))*Real.cos (c*x)+(a/c)*(x^(k+1))*Real.sin (c*x)
  let g (m : ℕ) (x : ℝ) := c*Real.sin (c*x)*x^m
  have der (x : ℝ) : HasDerivAt F (g (k+2) x+h*g k x) x := by
    have hc := (hasDerivAt_id x).const_mul c
    have p := hasDerivAt_pow (k+2) x
    have q := hasDerivAt_pow (k+1) x
    convert (p.neg.mul hc.cos).add ((q.const_mul (a/c)).mul hc.sin) using 1
    · rfl
    · dsimp [g,h,a]
      push_cast
      field_simp
      ring
  have cont (m : ℕ) : Continuous (g m) := by dsimp [g];fun_prop
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun x _ => der x) (((cont (k+2)).add ((cont k).const_mul h)).intervalIntegrable ..)
  rw [intervalIntegral.integral_add ((cont (k+2)).intervalIntegrable ..)
    (((cont k).const_mul h).intervalIntegrable ..),intervalIntegral.integral_const_mul] at hh
  have endval : F 1-F 0=a/c := by simp [F,c]
  rw [endval] at hh
  change resetLocationMoment (k+2)+h*resetLocationMoment k=a/c at hh
  rw [eq_sub_of_add_eq hh]
  dsimp [a,h,c]
  field_simp

/-- The normalized mean is 1/4 for an equally selected site and 2/π for an
actual reset, with both limits taken along the same sequence of layouts. -/
theorem minimizing_layout_means {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) :
    Tendsto (fun n => (∑ i, (L n).location i)/(N n : ℝ)) atTop (𝓝 (1/4)) ∧
    Tendsto (fun n => ∑ i, (L n).p i*(L n).location i) atTop (𝓝 (2/Real.pi)) := by
  constructor
  · simpa using equal_site_moment_tendsto hN L 1
  · simpa [resetLocationMoment_one] using reset_location_moment_tendsto hN L 1

/-- The two variances are the second raw moments minus the squared means. -/
theorem minimizing_layout_variances {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) :
    Tendsto (fun n => (∑ i, ((L n).location i)^2)/(N n : ℝ) -
      ((∑ i, (L n).location i)/(N n : ℝ))^2) atTop (𝓝 (1/16)) ∧
    Tendsto (fun n => (∑ i, (L n).p i*((L n).location i)^2) -
      (∑ i, (L n).p i*(L n).location i)^2) atTop (𝓝 (4/Real.pi-12/Real.pi^2)) := by
  obtain ⟨sites,resets⟩ := minimizing_layout_means hN L
  constructor
  · have h := (equal_site_moment_tendsto hN L 2).sub (sites.pow 2)
    norm_num [catalan_two] at h
    exact h
  · have h := (reset_location_moment_tendsto hN L 2).sub (resets.pow 2)
    have eq : resetLocationMoment 2-(2/Real.pi)^2=4/Real.pi-12/Real.pi^2 := by
      rw [resetLocationMoment_recurrence 0,resetLocationMoment_zero]
      push_cast
      field_simp
      ring
    rwa [eq] at h

end ResetSpan
