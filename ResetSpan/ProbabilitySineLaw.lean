import ResetSpan.ProbabilityCompactLaplace
/-! The probability law on the normalized interval and its Laplace transform. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped unitInterval Topology ENNReal
namespace ResetSpan

def resetSineDensity (x : ℝ) : ℝ := (Real.pi/2)*Real.sin ((Real.pi/2)*x)
theorem resetSineDensity_nonneg (x : I) : 0≤resetSineDensity x := by
  unfold resetSineDensity
  exact mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg (by positivity) x.2.1) (by nlinarith only [mul_le_mul_of_nonneg_left x.2.2 Real.pi_pos.le,Real.pi_pos]))

def resetSineMeasure : Measure I := volume.withDensity (fun x => ENNReal.ofReal (resetSineDensity x))

theorem integral_resetSineMeasure (f : ℝ → ℝ) :
    ∫ x : I, f x ∂resetSineMeasure = ∫ x in (0:ℝ)..1, resetSineDensity x*f x := by
  have hm : Measurable (fun x : I => ENNReal.ofReal (resetSineDensity x)) := by
    unfold resetSineDensity; fun_prop
  rw [resetSineMeasure,integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (resetSineDensity_nonneg _),smul_eq_mul]
  change (∫ x : ↥(Set.Icc (0:ℝ) 1), (fun t : ℝ => resetSineDensity t*f t) x) = _
  rw [integral_subtype measurableSet_Icc (fun t => resetSineDensity t * f t),
    intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]

theorem sine_laplace_formula (t : ℝ) :
    (t^2+(Real.pi/8)^2)*(∫ x : I, Real.exp (-4*t*x) ∂resetSineMeasure) =
      (Real.pi/8)^2-(Real.pi/8)*t*Real.exp (-4*t) := by
  let c := Real.pi/8
  let F (x : ℝ) := -c*Real.exp (-4*t*x)*(t*Real.sin (4*c*x)+c*Real.cos (4*c*x))
  let G (x : ℝ) := (t^2+c^2)*((4*c)*Real.sin (4*c*x)*Real.exp (-4*t*x))
  have hder (x : ℝ) : HasDerivAt F (G x) x := by
    have h₁ := ((hasDerivAt_id x).const_mul (-4*t)).exp
    have h₂ := ((hasDerivAt_id x).const_mul (4*c)).sin
    have h₃ := ((hasDerivAt_id x).const_mul (4*c)).cos
    convert (h₁.const_mul (-c)).mul ((h₂.const_mul t).add (h₃.const_mul c)) using 1
    · rfl
    · dsimp [G]
      ring
  have hG : Continuous G := by dsimp [G]; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun x _ => hder x) (hG.intervalIntegrable ..)
  have hc : 4*c=Real.pi/2 := by dsimp [c]; ring
  rw [integral_resetSineMeasure (fun x => Real.exp (-4*t*x)),← intervalIntegral.integral_const_mul]
  change (∫ x in (0:ℝ)..1, (t^2+c^2)*(resetSineDensity x*Real.exp (-4*t*x)))=_
  calc
    (∫ x in (0:ℝ)..1, (t^2+c^2)*(resetSineDensity x*Real.exp (-4*t*x))) =
        ∫ x in (0:ℝ)..1, G x := by simp only [G, resetSineDensity, hc]
    _ = F 1 - F 0 := h
    _ = c^2 - c*t*Real.exp (-4*t) := by
      simp only [F, hc, mul_one, mul_zero, Real.sin_pi_div_two, Real.cos_pi_div_two,
        Real.sin_zero, Real.cos_zero, Real.exp_zero, zero_add, add_zero]
      ring

instance : IsProbabilityMeasure resetSineMeasure := by
  have h := sine_laplace_formula 0
  have hc : (Real.pi/8)^2 ≠ 0 := by positivity
  have hmass : (∫ _ : I, (1:ℝ) ∂resetSineMeasure) = 1 := by
    apply mul_left_cancel₀ hc
    simpa using h
  have hmass' : (∫ x in (0:ℝ)..1, resetSineDensity x) = 1 := by
    have he := integral_resetSineMeasure (fun _ => (1 : ℝ))
    simpa only [mul_one] using he.symm.trans hmass
  have hInt : Integrable (fun x : I => resetSineDensity x) volume :=
    compact_interval_integrable _ (by unfold resetSineDensity; fun_prop)
  constructor
  rw [resetSineMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ resetSineDensity_nonneg)]
  have hDensity : (∫ x : I, resetSineDensity x) = 1 := by
    change (∫ x : ↥(Icc (0:ℝ) 1), resetSineDensity x) = _
    rw [integral_subtype measurableSet_Icc resetSineDensity, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact hmass'
  rw [hDensity, ENNReal.ofReal_one]

def resetSineLaw : ProbabilityMeasure I := ⟨resetSineMeasure,inferInstance⟩

/-- The transform values on the real axis uniquely characterize the probability law. -/
theorem eq_resetSineLaw_of_transform (μ : ProbabilityMeasure I)
    (hf : ∀ t : ℝ, (t^2+(Real.pi/8)^2)*(compactLaplace μ t).re =
      (Real.pi/8)^2-(Real.pi/8)*t*Real.exp (-4*t)) : μ=resetSineLaw := by
  let X (x : I) := -4*(x:ℝ)
  have hmgf : mgf X μ = mgf X resetSineLaw := by
    funext t
    have h := (hf t).trans (sine_laplace_formula t).symm
    have he := mul_left_cancel₀ (by positivity : t^2+(Real.pi/8)^2≠0) h
    rw [compactLaplace,complexMGF_ofReal,Complex.ofReal_re] at he
    convert he using 1
    unfold X mgf resetSineLaw
    congr 1; ext; ring_nf
  have hcomplex : complexMGF X μ=complexMGF X resetSineLaw := by
    funext z
    exact eqOn_complexMGF_of_mgf hmgf (show z ∈ {z : ℂ | z.re∈interior (integrableExpSet X μ)} by
      change z.re ∈ interior (integrableExpSet (fun x : I => -4 * (x:ℝ)) μ)
      rw [scaled_exp_set]
      simp)
  have hm := Measure.ext_of_complexMGF_eq (X:=X) (Y:=X) (by dsimp [X]; fun_prop)
    (by dsimp [X]; fun_prop) hcomplex
  have hemb : MeasurableEmbedding X := by
    have hl : MeasurableEmbedding (fun x : ℝ => (-4:ℝ)*x) := (Homeomorph.mulLeft₀ (-4:ℝ) (by norm_num)).measurableEmbedding
    exact hl.comp unitInterval.measurableEmbedding_coe
  exact Subtype.ext (hemb.map_injective hm)

end ResetSpan
