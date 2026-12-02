import ResetSpan.SharpConstruction
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open Polynomial Set Filter MeasureTheory
open scoped Topology
open Asymptotics
namespace ResetSpan.Newton
open ResetSpan.Quadrature

/-- The degree-`n` Taylor polynomial of the exponential, without its constant
prefactor. -/
def shiftedExp (n : ℕ) (h : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n+1), C ((j.factorial : ℝ)⁻¹)*(X-C h)^j

def expSection (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n+1), z^j/(j.factorial : ℂ)

theorem shiftedExp_degree (n : ℕ) (h : ℝ) : (shiftedExp n h).natDegree≤n := by
  unfold shiftedExp
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hh : j≤n := by simpa using hj
  exact (natDegree_mul_le.trans (by simp)).trans hh

theorem shiftedExp_eval (n : ℕ) (h x : ℝ) :
    (shiftedExp n h).eval x = ∑ j ∈ Finset.range (n+1), (x-h)^j/(j.factorial : ℝ) := by
  unfold shiftedExp
  rw [eval_finsetSum]
  exact Finset.sum_congr rfl (fun j _ => by simp [div_eq_mul_inv,mul_comm])

theorem shiftedExp_eval_complex (n : ℕ) (h x : ℝ) :
    Complex.ofReal ((shiftedExp n h).eval x) = expSection n ((x:ℂ)-h) := by
  rw [shiftedExp_eval,expSection]
  push_cast
  rfl

/-- The odd-degree Taylor polynomial of the exponential is a global minorant,
including points to the left of the center. -/
theorem shiftedExp_minorant (n : ℕ) (hn : Odd n) (h x : ℝ) :
    (C (Real.exp h)*shiftedExp n h).eval x≤Real.exp x := by
  rcases eq_or_ne h x with rfl|hne
  · rw [eval_mul,eval_C,shiftedExp_eval,Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp
    · intro j _ hj
      simp [hj]
  have hc : ContDiff ℝ ⊤ Real.exp := Real.contDiff_exp
  have de (j : ℕ) : iteratedDeriv j Real.exp = Real.exp := by
    simpa using iteratedDeriv_exp_const_mul j 1
  obtain ⟨z,_,hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=n) hne
    (hc.of_le le_top).contDiffOn
  have hTaylor : taylorWithinEval Real.exp n (uIcc h x) h x =
      (C (Real.exp h)*shiftedExp n h).eval x := by
    rw [taylor_within_apply,eval_mul,eval_C,shiftedExp_eval,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      (hc.of_le le_top).contDiffAt left_mem_uIcc,de]
    simp only [smul_eq_mul]
    ring
  rw [hTaylor, de] at hz
  have hn' : Even (n+1) := hn.add_odd (by decide : Odd (1:ℕ))
  apply sub_nonneg.mp
  rw [hz]
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hn'.pow_nonneg _)) (by positivity)

private theorem expSection_succ (n : ℕ) (z : ℂ) :
    expSection (n+1) z = expSection n z + z^(n+1)/((n+1).factorial : ℂ) := by
  exact Finset.sum_range_succ _ _

private theorem shiftedExp_deriv (n : ℕ) (h : ℝ) :
    (shiftedExp (n+1) h).derivative = shiftedExp n h := by
  unfold shiftedExp
  rw [derivative_sum,Finset.sum_range_succ']
  simp only [pow_zero,mul_one,derivative_C,add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [derivative_mul,derivative_C,zero_mul,zero_add,derivative_pow,
    derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,Nat.add_sub_cancel]
  rw [Nat.factorial_succ,Nat.cast_mul]
  have hj : (j.factorial : ℝ) ≠ 0 := by positivity
  have hk : ((j+1:ℕ):ℝ) ≠ 0 := by positivity
  simp only [← mul_assoc,←C_mul]
  congr 2
  field_simp

theorem exp_poly_integrable (ν : ℝ) (P : ℝ[X]) :
    IntegrableOn (fun x : ℝ => Complex.exp ((-1+ν*Complex.I)*(x:ℂ)) * Complex.ofReal (P.eval x)) (Ioi 0) := by
  have hc : Continuous (fun x : ℝ => Complex.exp ((-1+ν*Complex.I)*(x:ℂ)) * Complex.ofReal (P.eval x)) := by fun_prop
  apply (gamma_integrable 0 P).norm.mono' hc.aestronglyMeasurable
  filter_upwards with x
  rw [norm_mul,Complex.norm_exp,Complex.mul_re]
  simp [gammaDensity,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

private theorem exp_poly_tendsto (ν : ℝ) (P : ℝ[X]) :
    Tendsto (fun x : ℝ => Complex.exp ((-1+ν*Complex.I)*(x:ℂ)) * Complex.ofReal (P.eval x)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := P.tendsto_div_exp_atTop.norm
  rw [norm_zero] at ht
  apply ht.congr
  intro x
  rw [norm_mul,Complex.norm_exp,Complex.mul_re]
  simp [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_neg,div_eq_mul_inv,mul_comm]


def sinePole (ν : ℝ) : ℂ := -1+ν*Complex.I

private theorem sinePole_ne_zero (ν : ℝ) : sinePole ν ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [sinePole] at this

def expPolyIntegral (ν : ℝ) (P : ℝ[X]) : ℂ :=
  ∫ x in Ioi (0:ℝ), Complex.exp (sinePole ν*(x:ℂ)) * Complex.ofReal (P.eval x)

theorem expPoly_recur (ν : ℝ) (P : ℝ[X]) :
    expPolyIntegral ν P = (-sinePole ν)⁻¹ *
      (Complex.ofReal (P.eval 0) + expPolyIntegral ν P.derivative) := by
  let a := sinePole ν
  let u (x : ℝ) := Complex.ofReal (P.eval x)
  let v (x : ℝ) := Complex.exp (a*(x:ℂ))
  let d (x : ℝ) := Complex.ofReal (P.derivative.eval x)
  have du (x : ℝ) (_ : x ∈ Ioi 0) : HasDerivAt u (d x) x := (P.hasDerivAt x).ofReal_comp
  have dv (x : ℝ) (_ : x ∈ Ioi 0) : HasDerivAt v (a*v x) x := by
    have he : HasDerivAt (fun z : ℂ => Complex.exp (a*z)) (a*Complex.exp (a*(x:ℂ))) (x:ℂ) := by
      simpa [mul_comm] using (((hasDerivAt_id (x:ℂ)).const_mul a).cexp)
    exact he.comp_ofReal
  have huv : IntegrableOn (u*(fun x => a*v x)) (Ioi 0) := by
    have hi := (exp_poly_integrable ν P).const_mul a
    simp only [IntegrableOn] at *
    convert hi using 1
    funext x
    simp only [Pi.mul_apply,sinePole,u,v,a]
    ring
  have hdv : IntegrableOn (d*v) (Ioi 0) := by
    apply (exp_poly_integrable ν P.derivative).congr
    filter_upwards with x
    simp only [d,v,a,sinePole,Pi.mul_apply,mul_comm]
  have hzero : Tendsto (u*v) (𝓝[>] (0:ℝ)) (𝓝 (Complex.ofReal (P.eval 0))) := by
    have hc : Continuous (u*v) := by dsimp [u,v]; fun_prop
    have ht := hc.continuousAt (x := (0:ℝ)) |>.continuousWithinAt (s := Ioi (0:ℝ)) |>.tendsto
    simpa [u,v] using ht
  have htop : Tendsto (u*v) atTop (𝓝 0) := by
    simpa [u,v,a,sinePole,Pi.mul_def,mul_comm] using exp_poly_tendsto ν P
  have hi := integral_Ioi_mul_deriv_eq_deriv_mul du dv huv hdv hzero htop
  have hv' (x : ℝ) : u x*(a*v x) = a*(v x*u x) := by ring
  simp_rw [hv',integral_const_mul,mul_comm (d _) (v _)] at hi
  change a * expPolyIntegral ν P = 0 - Complex.ofReal (P.eval 0) -
    expPolyIntegral ν P.derivative at hi
  have hn : a≠0 := sinePole_ne_zero ν
  change _ = (-a)⁻¹ * _
  field_simp
  linear_combination hi

/-- Closed expression for the complex Laplace integral of the shifted series. -/
private theorem expPoly_section (ν h : ℝ) (n : ℕ) :
    let β := (-sinePole ν)⁻¹
    (-sinePole ν-1)*expPolyIntegral ν (shiftedExp n h) =
      expSection n (-(h:ℂ)) - β^(n+1)*expSection n (-(h:ℂ)/β) := by
  let d := -sinePole ν
  let β := d⁻¹
  have hd : d ≠ 0 := neg_ne_zero.mpr (sinePole_ne_zero ν)
  have hβ : β≠0 := inv_ne_zero hd
  have hI : d*β=1 := mul_inv_cancel₀ hd
  change (d-1)*expPolyIntegral ν (shiftedExp n h) = _
  induction n with
  | zero =>
    have hp : shiftedExp 0 h = 1 := by simp [shiftedExp]
    rw [hp]
    have H : expPolyIntegral ν 1=β := by
      unfold expPolyIntegral
      simp only [eval_one,Complex.ofReal_one,mul_one]
      rw [integral_exp_mul_complex_Ioi (by simp [sinePole]) 0]
      simp [β,d,div_eq_mul_inv]
    rw [H]
    simp only [expSection,Finset.sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,
      div_one,Nat.zero_add,pow_one,mul_one]
    linear_combination hI
  | succ n ih =>
    have h0 : Complex.ofReal ((shiftedExp (n+1) h).eval 0) = expSection (n+1) (-(h:ℂ)) := by
      rw [shiftedExp_eval_complex]
      simp
    have he := expPoly_recur ν (shiftedExp (n+1) h)
    rw [h0,shiftedExp_deriv] at he
    change _ = β * _ at he
    rw [he]
    have hcancel :
        β^(n+2)*((-(h:ℂ)/β)^(n+1)/((n+1).factorial:ℂ)) =
          β*((-(h:ℂ))^(n+1)/((n+1).factorial:ℂ)) := by
      rw [show n+2=1+(n+1) by omega,pow_add,pow_one,div_pow]
      have hpow : β^(n+1)≠0 := pow_ne_zero _ hβ
      field_simp
    change _ = expSection (n+1) (-(h:ℂ)) - β^(n+2)*expSection (n+1) (-(h:ℂ)/β)
    change (d-1)*expPolyIntegral ν (shiftedExp n h) =
      expSection n (-(h:ℂ)) - β^(n+1)*expSection n (-(h:ℂ)/β) at ih
    have hprod : (d-1)*β = 1-β := by linear_combination hI
    rw [←mul_assoc,hprod]
    calc
      _ = (1-β)*expSection (n+1) (-(h:ℂ)) +
          β*((d-1)*expPolyIntegral ν (shiftedExp n h)) := by
        rw [← hprod]
        ring
      _ = _ := by
        rw [ih,expSection_succ n (-(h:ℂ)/β),mul_add,hcancel,expSection_succ n (-(h:ℂ)),pow_succ]
        ring


theorem shiftedExp_levelMoment (C h : ℝ) (hC : 1≤C) (n : ℕ) :
    let ν := 1/Real.sqrt C
    let β := (-sinePole ν)⁻¹
    levelMoment C hC (Polynomial.C (Real.exp h)*shiftedExp n h) =
      (Complex.ofReal (Real.exp h) *
        (expSection n (-(h:ℂ)) - β^(n+1)*expSection n (-(h:ℂ)/β))).re := by
  dsimp only
  let ν := 1/Real.sqrt C
  have hCp := zero_lt_one.trans_le hC
  have hp : 0<ν := one_div_pos.mpr (Real.sqrt_pos.mpr hCp)
  have hv : C*ν^2=1 := by
    dsimp [ν]
    rw [div_pow,Real.sq_sqrt hCp.le]
    field_simp
  let P := shiftedExp n h
  have hIm (x : ℝ) : (Complex.exp (sinePole ν*(x:ℂ))*Complex.ofReal (P.eval x)).im =
      Real.exp (-x)*Real.sin (ν*x)*P.eval x := by
    simp [Complex.mul_im,Complex.exp_im,Complex.mul_re,sinePole]
  have hQ : levelMoment C hC P = (expPolyIntegral ν P).im/(C*ν) := by
    unfold levelMoment moment
    simp only [LinearMap.coe_mk,AddHom.coe_mk,zero_mul,sub_zero]
    change (∫ x in Ioi 0, waveDensity C ν P x) = _
    have hD (x : ℝ) : waveDensity C ν P x = (Real.exp (-x)*Real.sin (ν*x)*P.eval x)/(C*ν) := by
      simp [waveDensity,wave,div_eq_mul_inv]
      ring
    simp_rw [hD]
    rw [integral_div]
    have hi := integral_im (exp_poly_integrable ν P)
    change (∫ x in Ioi (0:ℝ), RCLike.im (Complex.exp (sinePole ν*(x:ℂ)) *
      Complex.ofReal (P.eval x))) = RCLike.im (expPolyIntegral ν P) at hi
    simp only [RCLike.im_to_complex,hIm] at hi
    rw [hi]
  have he := congrArg Complex.re (expPoly_section ν h n)
  change ((-sinePole ν-1)*expPolyIntegral ν P).re =
    (expSection n (-(h:ℂ)) - (-sinePole ν)⁻¹ ^ (n+1)*expSection n (-(h:ℂ)/(-sinePole ν)⁻¹)).re at he
  have hL : ((-sinePole ν-1)*expPolyIntegral ν P).re = ν*(expPolyIntegral ν P).im := by
    simp [sinePole,Complex.mul_re,Complex.mul_im]
  rw [hL] at he
  change levelMoment C hC (Polynomial.C (Real.exp h)*P) = _
  rw [←smul_eq_C_mul,map_smul,hQ,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,smul_eq_mul]
  change _ = Real.exp h * (expSection n (-(h:ℂ)) -
    (-sinePole ν)⁻¹ ^ (n+1)*expSection n (-(h:ℂ)/(-sinePole ν)⁻¹)).re
  rw [←he]
  congr 1
  rw [div_eq_iff (mul_ne_zero hCp.ne' hp.ne')]
  calc
    _ = (expPolyIntegral ν P).im * 1 := by ring
    _ = (expPolyIntegral ν P).im * (C*ν^2) := by rw [hv]
    _ = _ := by ring


private theorem expSection_norm_error (z : ℂ) (t : ℝ) (ht : 0≤t) (n : ℕ)
    (hz : ‖z‖ ≤ t/3) :
    ‖Complex.exp z-expSection n z‖ ≤ (1/3:ℝ)^(n+1)*Real.exp t := by
  unfold expSection
  apply (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z (n+1)).trans
  let f (j : ℕ) := ‖z‖^j/(j.factorial:ℝ)
  let g (j : ℕ) := t^j/(j.factorial:ℝ)
  have hf : Summable f := NormedSpace.expSeries_div_summable _
  have hg : Summable g := NormedSpace.expSeries_div_summable _
  have hE (a : ℝ) : Real.exp a = ∑' j : ℕ, a^j/(j.factorial:ℝ) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  have he : Real.exp ‖z‖ - ∑ j ∈ Finset.range (n+1), f j = ∑' j, f (j+(n+1)) := by
    have hh := hf.sum_add_tsum_nat_add (n+1)
    rw [← show Real.exp ‖z‖ = ∑' j, f j from hE _] at hh
    linarith
  rw [he]
  have hD : (∑' j, g (j+(n+1))) ≤ Real.exp t := by
    have h := hg.sum_add_tsum_nat_add (n+1)
    rw [← show Real.exp t = ∑' j, g j from hE t] at h
    have hn : 0 ≤ ∑ j ∈ Finset.range (n+1), g j :=
      Finset.sum_nonneg (fun _ _ => by dsimp [g]; positivity)
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left hD (by positivity : 0≤(1/3:ℝ)^(n+1)))
  rw [←tsum_mul_left]
  apply ((summable_nat_add_iff (n+1)).mpr hf).tsum_le_tsum _
    (((summable_nat_add_iff (n+1)).mpr hg).mul_left ((1/3:ℝ)^(n+1)))
  intro j
  have hf' : ‖z‖^(j+(n+1)) ≤ (t/3)^(j+(n+1)) := pow_le_pow_left₀ (norm_nonneg _) hz _
  have hc : (1/3:ℝ)^(j+(n+1))≤(1/3:ℝ)^(n+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  change ‖z‖^(j+(n+1))/(j+(n+1)).factorial ≤
    (1/3:ℝ)^(n+1)*(t^(j+(n+1))/(j+(n+1)).factorial)
  calc
    _ ≤ (t/3)^(j+(n+1))/(j+(n+1)).factorial :=
      div_le_div_of_nonneg_right hf' (by positivity)
    _ = (1/3:ℝ)^(j+(n+1))*(t^(j+(n+1))/(j+(n+1)).factorial) := by
      rw [show t/3=(1/3:ℝ)*t by ring,mul_pow,mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)


private theorem scaled_section_error {ι : Type*} {F : Filter ι} {d : ι → ℕ} {z : ι → ℂ}
    (hd : Tendsto d F atTop) (hz : ∀ᶠ i in F, ‖z i‖ ≤ (d i:ℝ)/3) :
    Tendsto (fun i => Complex.ofReal (Real.exp ((d i:ℝ)/4)) *
      (Complex.exp (z i) - expSection (2*d i-1) (z i))) F (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let r := Real.exp (5/4)/9
  have hr : r < 1 := by
    apply (div_lt_one (by norm_num)).mpr
    have h := Real.exp_lt_exp.mpr (by norm_num : (5/4:ℝ)<2)
    have ht : Real.exp 2 < 9 := by
      rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
      nlinarith [Real.exp_one_lt_three,Real.exp_pos 1]
    exact h.trans ht
  have hr₀ : 0≤r := by dsimp [r]; positivity
  have hr' : ‖r‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr₀] using hr
  apply squeeze_zero_norm' _ ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr').comp hd)
  filter_upwards [hz,hd.eventually (eventually_ge_atTop (1:ℕ))] with i hm hp
  rw [Real.norm_of_nonneg (norm_nonneg _),norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hN : 2*d i-1+1=2*d i := by omega
  calc
    _ ≤ Real.exp ((d i:ℝ)/4)*((1/3:ℝ)^(2*d i-1+1)*Real.exp (d i)) :=
      mul_le_mul_of_nonneg_left (expSection_norm_error (z i) (d i) (by positivity) _ hm) (Real.exp_pos _).le
    _ = r^(d i) := by
      rw [hN, pow_mul,show (1/3:ℝ)^2=1/9 by norm_num]
      rw [mul_left_comm,←Real.exp_add,show (d i:ℝ)/4+(d i:ℝ)=(d i:ℝ)*(5/4) by ring,
        Real.exp_nat_mul]
      simp [r,div_eq_mul_inv,mul_comm,mul_pow]


/-- The largest frequency parameter in the Gaussian interval is (18/(25m))
when (m) is positive. -/
def normalizationLevel (m : ℕ) : ℝ := (max 1 (m:ℝ)/(18/25))^2

theorem normalizationLevel_ge_one (m : ℕ) : 1 ≤ normalizationLevel m := by
  have hnum : 1 ≤ max 1 (m:ℝ) := le_max_left _ _
  have hratio : 1 ≤ max 1 (m:ℝ)/(18/25) := (le_div_iff₀ (by norm_num)).mpr (by linarith)
  unfold normalizationLevel
  nlinarith [sq_nonneg (max 1 (m:ℝ)/(18/25)-1)]

theorem normalization_frequency {m : ℕ} (hm : 0<m) :
    1/Real.sqrt (normalizationLevel m) = (18/25)/(m:ℝ) := by
  have hm' : (1:ℝ)≤m := by exact_mod_cast hm
  unfold normalizationLevel
  rw [max_eq_right hm',Real.sqrt_sq (by positivity)]
  field_simp

/-- Exponential Taylor minorant used to test physically normalized weights. -/
def shiftedMassPoly (k : ℕ) : ℝ[X] :=
  Polynomial.C (Real.exp ((k:ℝ)/4))*shiftedExp (2*k-1) ((k:ℝ)/4)

private theorem scaled_section_tendsto {ι : Type*} {F : Filter ι} {d : ι → ℕ} {z : ι → ℂ}
    (hd : Tendsto d F atTop) {w : ℂ}
    (hbound : ∀ᶠ i in F, ‖z i‖ ≤ (d i:ℝ)/3)
    (hshift : Tendsto (fun i => Complex.ofReal ((d i:ℝ)/4)+z i) F (𝓝 w)) :
    Tendsto (fun i => Complex.ofReal (Real.exp ((d i:ℝ)/4)) *
      expSection (2*d i-1) (z i)) F (𝓝 (Complex.exp w)) := by
  have hc := (Complex.continuous_exp.tendsto w).comp hshift
  have hh := hc.sub (scaled_section_error hd hbound)
  rw [sub_zero] at hh
  apply hh.congr
  intro i
  rw [Function.comp_apply,Complex.exp_add,←Complex.ofReal_exp]
  ring

private theorem pole_power_tendsto {ι : Type*} {F : Filter ι} {d : ι → ℕ} {ν : ι → ℝ}
    {c : ℝ} (hv : Tendsto ν F (𝓝 0))
    (hc : Tendsto (fun i => (d i:ℝ)*ν i) F (𝓝 c)) :
    Tendsto (fun i => ((-sinePole (ν i))⁻¹)^(2*d i)) F
      (𝓝 (Complex.exp ((2*c:ℝ)*Complex.I))) := by
  let y (i : ι) : ℂ := -(ν i:ℂ)*Complex.I
  have hy0 : Tendsto y F (𝓝 (0:ℂ)) := by
    have hv' := Complex.continuous_ofReal.continuousAt.tendsto.comp hv
    simpa [y,Function.comp_def] using hv'.neg.mul_const Complex.I
  have hprod : Tendsto (fun i => (d i:ℂ)*y i) F (𝓝 (-(c:ℂ)*Complex.I)) := by
    have hh := (Complex.continuous_ofReal.continuousAt.tendsto.comp hc).neg.mul_const Complex.I
    apply hh.congr
    intro i
    simp only [Function.comp_apply,y,Complex.ofReal_mul,Complex.ofReal_natCast]
    ring
  have hsmall : Tendsto (fun i => (d i:ℂ)*y i^2) F (𝓝 (0:ℂ)) := by
    have hh := hprod.mul hy0
    rw [mul_zero] at hh
    exact hh.congr fun _ => by ring
  have herror : Tendsto (fun i => (d i:ℂ)*(Complex.log (1+y i)-y i)) F (𝓝 (0:ℂ)) := by
    have hh := (isBigO_refl (fun i => (d i:ℂ)) F).mul
      (Complex.log_sub_self_isBigO.comp_tendsto hy0)
    exact hh.trans_tendsto hsmall
  have hx : Tendsto (fun i => (d i:ℂ)*Complex.log (1+y i)) F (𝓝 (-(c:ℂ)*Complex.I)) := by
    have hh := hprod.add herror
    rw [add_zero] at hh
    exact hh.congr fun _ => by ring
  have hlog := hx.const_mul (-2)
  have he : -(2:ℂ)*(-(c:ℂ)*Complex.I) = ((2*c:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [he] at hlog
  have hlog' : Tendsto (fun i => -(2*(d i:ℂ))*Complex.log (1+y i)) F
      (𝓝 (((2*c:ℝ):ℂ)*Complex.I)) := hlog.congr (fun _ => by ring)
  have hlim := (Complex.continuous_exp.tendsto _).comp hlog'
  apply hlim.congr
  intro i
  have hbase : 1+y i = -sinePole (ν i) := by simp only [y,sinePole]; ring
  simp only [Function.comp_apply,hbase]
  calc
    _ = (Complex.exp (((2*d i:ℕ):ℂ)*Complex.log (-sinePole (ν i))))⁻¹ := by
      rw [← Complex.exp_neg]
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [Complex.exp_nat_mul,Complex.exp_log (neg_ne_zero.mpr (sinePole_ne_zero (ν i))),inv_pow]

/-- The physical shifted mass tends to the explicit cosine profile as contact
degree grows and the product of degree and frequency converges. -/
theorem shifted_mass_tendsto {ι : Type*} {F : Filter ι} {d : ι → ℕ} {C : ι → ℝ} {c : ℝ}
    (hC : ∀ i, 1≤C i) (hd : Tendsto d F atTop)
    (hc : Tendsto (fun i => (d i:ℝ)*(1/Real.sqrt (C i))) F (𝓝 c)) :
    Tendsto (fun i => levelMoment (C i) (hC i) (shiftedMassPoly (d i))) F
      (𝓝 (1-Real.cos ((9/4)*c))) := by
  let ν (i : ι) := 1/Real.sqrt (C i)
  let h (i : ι) : ℝ := (d i:ℝ)/4
  let β (i : ι) : ℂ := (-sinePole (ν i))⁻¹
  let z₁ (i : ι) : ℂ := -(h i:ℂ)
  let z₂ (i : ι) : ℂ := -(h i:ℂ)/β i
  let u : ℂ := ((c/4:ℝ):ℂ)*Complex.I
  have hcast : Tendsto (fun i => (d i:ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hd
  have hdpos : ∀ᶠ i in F, 0<d i := hd.eventually (eventually_gt_atTop 0)
  have hν : Tendsto ν F (𝓝 0) := by
    have aux := hc.mul (tendsto_inv_atTop_zero.comp hcast)
    rw [mul_zero] at aux
    apply aux.congr'
    filter_upwards [hdpos] with i hi
    have hh : (d i:ℝ) ≠ 0 := by exact_mod_cast hi.ne'
    change (d i:ℝ)*ν i*(d i:ℝ)⁻¹=ν i
    field_simp
  have hβ := pole_power_tendsto hν hc
  have hshift1 : Tendsto (fun i => (h i:ℂ)+z₁ i) F (𝓝 0) := by
    simpa [z₁] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (0:ℂ)) F (𝓝 0))
  have hshift2 : Tendsto (fun i => (h i:ℂ)+z₂ i) F (𝓝 u) := by
    have hh : Tendsto (fun i => ((d i:ℝ)*ν i/4:ℝ)) F (𝓝 (c/4)) := hc.div_const 4
    have hs := (Complex.continuous_ofReal.continuousAt.tendsto.comp hh).mul_const Complex.I
    apply hs.congr
    intro i
    simp only [h,z₂,β,sinePole,div_inv_eq_mul,Function.comp_apply,Complex.ofReal_div,
      Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast]
    ring
  have hbound1 : ∀ᶠ i in F, ‖z₁ i‖ ≤ (d i:ℝ)/3 := by
    filter_upwards with i
    simp only [z₁,h,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ)≤d i/4)]
    linarith [Nat.cast_nonneg (α:=ℝ) (d i)]
  have hbound2 : ∀ᶠ i in F, ‖z₂ i‖ ≤ (d i:ℝ)/3 := by
    filter_upwards [hshift2.norm.eventually (Iio_mem_nhds (lt_add_one ‖u‖)),
      hcast.eventually (eventually_ge_atTop (12*(‖u‖+1)))] with i hi hi'
    calc
      ‖z₂ i‖ = ‖((h i:ℂ)+z₂ i)-(h i:ℂ)‖ := by congr 1; ring
      _ ≤ ‖(h i:ℂ)+z₂ i‖+‖(h i:ℂ)‖ := norm_sub_le _ _
      _ ≤ (d i:ℝ)/3 := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by dsimp [h]; positivity)]
        dsimp [h]
        linarith
  have hT1 := scaled_section_tendsto hd hbound1 hshift1
  have hT2 := scaled_section_tendsto hd hbound2 hshift2
  have hT := hT1.sub (hβ.mul hT2)
  have hR := Complex.continuous_re.continuousAt.tendsto.comp hT
  have hval : (Complex.exp 0-Complex.exp (((2*c:ℝ):ℂ)*Complex.I)*Complex.exp u).re =
      1-Real.cos ((9/4)*c) := by
    rw [Complex.exp_zero,← Complex.exp_add]
    have he : (((2*c:ℝ):ℂ)*Complex.I)+u = (((9/4)*c:ℝ):ℂ)*Complex.I := by
      dsimp [u]
      push_cast
      ring
    rw [he]
    simp [Complex.exp_re,Complex.mul_re,Complex.mul_im]
  rw [← hval]
  apply hR.congr'
  filter_upwards [hdpos] with i hi
  have he := shiftedExp_levelMoment (C i) (h i) (hC i) (2*d i-1)
  dsimp only at he
  rw [show 2*d i-1+1=2*d i by omega] at he
  change _ = levelMoment (C i) (hC i) (Polynomial.C (Real.exp (h i))*shiftedExp (2*d i-1) (h i))
  rw [he]
  change (Complex.ofReal (Real.exp (h i))*expSection (2*d i-1) (z₁ i) -
    β i^(2*d i)*(Complex.ofReal (Real.exp (h i))*expSection (2*d i-1) (z₂ i))).re =
    (Complex.ofReal (Real.exp (h i))*(expSection (2*d i-1) (z₁ i) -
      β i^(2*d i)*expSection (2*d i-1) (z₂ i))).re
  congr 1
  ring

/-- The shifted odd Taylor minorant has signed moment strictly above one
at the large-frequency endpoint for all sufficiently large sizes. -/
theorem eventually_normalization_mass :
    ∀ᶠ m : ℕ in atTop,
      1 < levelMoment (normalizationLevel m) (normalizationLevel_ge_one m)
        (Polynomial.C (Real.exp ((m:ℝ)/4))*shiftedExp (2*m-1) ((m:ℝ)/4)) := by
  have hphase : Tendsto (fun m : ℕ => (m:ℝ)*(1/Real.sqrt (normalizationLevel m)))
      atTop (𝓝 (18/25)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    have hne : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
    rw [normalization_frequency hm]
    field_simp
  have hlim := shifted_mass_tendsto (d:=id) normalizationLevel_ge_one tendsto_id hphase
  have hcos : Real.cos ((9/4)*(18/25)) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
    (by linarith [Real.pi_lt_d2]) (by linarith [Real.pi_gt_d2])
  exact hlim.eventually (Ioi_mem_nhds (by linarith))

theorem level_frequency_le {m : ℕ} (hm : 0<m) {C : ℝ} (hC : normalizationLevel m≤C) :
    1/Real.sqrt C ≤ (18/25)/(m:ℝ) := by
  rw [← normalization_frequency hm]
  exact one_div_le_one_div_of_le
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le (normalizationLevel_ge_one m)))
    (Real.sqrt_le_sqrt hC)

/-- The sharp construction reduces the eventual physical span bounds to
positive definiteness and uniform Rayleigh estimates for signed sine moments. -/
theorem eventual_feasible_of_rayleigh (l u : ℕ → ℝ)
    (hpos : ∀ᶠ m : ℕ in atTop, 0<l m ∧ ∀ C (hC : normalizationLevel m≤C),
      let M := levelMoment C ((normalizationLevel_ge_one m).trans hC)
      ∀ f : ℝ[X], f≠0 → f.natDegree<m →
        0<M (f^2) ∧
          (l m*M (f^2) < M (X*f^2) ∧ M (X*f^2) < u m*M (f^2))) :
    ∀ᶠ m : ℕ in atTop, feasible m (u m/l m) := by
  filter_upwards [hpos,eventually_normalization_mass,eventually_ge_atTop (1:ℕ)] with m hM hL hm
  let A := normalizationLevel m
  let B := max A (Real.exp (u m))
  let n := 2*m-1
  let h := (m:ℝ)/4
  have hn : Odd n := by
    refine ⟨m-1,?_⟩
    dsimp [n]
    omega
  have hp : (Polynomial.C (Real.exp h)*shiftedExp n h).natDegree<2*m := by
    apply natDegree_mul_le.trans_lt
    rw [natDegree_C,zero_add]
    have hd := shiftedExp_degree n h
    dsimp [n] at hd ⊢
    omega
  have hb : Real.exp (u m)<1+B :=
    (le_max_right A (Real.exp (u m))).trans_lt (by linarith)
  exact feasible_of_truncated_sine_moments (by omega : 0<m) hM.1
    (normalizationLevel_ge_one m) (le_max_left A (Real.exp (u m)))
    (fun C hC f hf hd => (hM.2 C hC.1 f hf hd).1)
    (fun C hC f hf hd => (hM.2 C hC.1 f hf hd).2)
    _ hp (fun x _ => shiftedExp_minorant n hn h x) hL hb

end ResetSpan.Newton
