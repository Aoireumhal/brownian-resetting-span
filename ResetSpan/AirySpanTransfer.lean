import ResetSpan.Target
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
open Filter Set
open scoped Topology Asymptotics
namespace ResetSpan

/-- The hard-edge leading coefficient (a) and soft-edge correction (b)
determine the two terms in the span expansion. -/
def airySpanCenter (a b d : ℝ) : ℝ := (4/a)*d^2+(b/a)*d^(4/3:ℝ)

def airyEdgeBounds (a b kL kU d l u : ℝ) : Prop :=
  |l-a/d| ≤ kL*Real.log d/d^2 ∧
  |u-(4*d+b*d^(1/3:ℝ))| ≤ kU*Real.log d

def airyRatioError (a b kL kU : ℝ) : ℝ :=
  (2/a)*(kU+kL*((4+|b|)/a))

/-- Quantitative division of soft and hard edge estimates, with a controlled
positive denominator. -/
theorem airy_ratio_error {a b kL kU d l u : ℝ}
    (ha : 0<a) (hd : 1≤d) (hL : 0≤kL)
    (small : kL*Real.log d≤(a/2)*d)
    (h : airyEdgeBounds a b kL kU d l u) :
    0<l ∧ |u/l-airySpanCenter a b d|≤airyRatioError a b kL kU*d*Real.log d := by
  have hdp : 0<d := zero_lt_one.trans_le hd
  have hlog : 0≤Real.log d := Real.log_nonneg hd
  have hn : 0≤kL*Real.log d/d^2 := by positivity
  have hl : a/(2*d)≤l := by
    have hs : kL*Real.log d/d^2≤a/(2*d) := by
      calc
        _ ≤ ((a/2)*d)/d^2 := div_le_div_of_nonneg_right small (sq_nonneg _)
        _ = _ := by field_simp
    have hh := (abs_le.mp h.1).1
    have he : a/d=2*(a/(2*d)) := by field_simp
    linarith only [hs,hh,he]
  have hlp : 0<l := (div_pos ha (by positivity)).trans_le hl
  let u₀ := 4*d+b*d^(1/3:ℝ)
  let l₀ := a/d
  let R := airySpanCenter a b d
  have hroot : 0≤d^(1/3:ℝ) := Real.rpow_nonneg hdp.le _
  have hroot' : d^(1/3:ℝ)≤d := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hd (by norm_num : (1/3:ℝ)≤1)
  have hR : R=u₀*d/a := by
    have hr : d^(4/3:ℝ)=d*d^(1/3:ℝ) := by
      rw [show (4/3:ℝ)=1+1/3 by norm_num,Real.rpow_add hdp,Real.rpow_one]
    dsimp [R,airySpanCenter,u₀]
    rw [hr]
    ring
  have hRa : |R|≤((4+|b|)/a)*d^2 := by
    have hU : |u₀|≤(4+|b|)*d := by
      calc
        _ ≤ |4*d|+|b*d^(1/3:ℝ)| := abs_add_le .. 
        _ = 4*d+|b| *d^(1/3:ℝ) := by
          rw [abs_of_nonneg (by positivity : 0≤4*d),abs_mul,abs_of_nonneg hroot]
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hroot' (abs_nonneg b)]
    rw [hR,abs_div,abs_of_pos ha,abs_mul,abs_of_pos hdp]
    apply (div_le_iff₀ ha).mpr
    have hh := mul_le_mul_of_nonneg_right hU hdp.le
    convert hh using 1
    field_simp
  have hMul : R*l₀=u₀ := by
    rw [hR]
    dsimp [l₀]
    field_simp
  have he : u/l-R=(u-u₀-(l-l₀)*R)/l := by
    field_simp
    nlinarith only [hMul]
  have hTerm : |u-u₀-(l-l₀)*R|≤(kU+kL*((4+|b|)/a))*Real.log d := by
    calc
      _ ≤ |u-u₀|+|(l-l₀)*R| := abs_sub _ _
      _ ≤ kU*Real.log d+(kL*Real.log d/d^2)*(((4+|b|)/a)*d^2) := by
        rw [abs_mul]
        exact add_le_add h.2 (mul_le_mul h.1 hRa (abs_nonneg _) hn)
      _ = _ := by field_simp
  have hinv : l⁻¹≤(2/a)*d := by
    calc
      _ ≤ (a/(2*d))⁻¹ := inv_le_inv₀ hlp (div_pos ha (by positivity)) |>.mpr hl
      _ = _ := by field_simp
  refine ⟨hlp,?_⟩
  rw [he,abs_div,abs_of_pos hlp,div_eq_mul_inv]
  have hC : 0≤(kU+kL*((4+|b|)/a))*Real.log d := (abs_nonneg _).trans hTerm
  exact (mul_le_mul hTerm hinv (inv_nonneg.mpr hlp.le) hC).trans_eq (by
    unfold airyRatioError
    ring)

private theorem rpow_four_thirds_shift {x y : ℝ} (hx : 1≤x)
    (hxy : x≤y) (hgap : y-x≤1) :
    0≤y^(4/3:ℝ)-x^(4/3:ℝ) ∧ y^(4/3:ℝ)-x^(4/3:ℝ)≤2*y := by
  have hxp : 0<x := zero_lt_one.trans_le hx
  have hY : 1≤y := hx.trans hxy
  constructor
  · exact sub_nonneg.mpr (Real.rpow_le_rpow hxp.le hxy (by norm_num))
  · rcases hxy.eq_or_lt with rfl|hlt
    · simp
      positivity
    let F (t : ℝ) := t^(4/3:ℝ)
    have hf : ContinuousOn F (Icc x y) :=
      (Real.continuous_rpow_const (by norm_num : 0≤(4/3:ℝ))).continuousOn
    have hd : ∀ t ∈ Ioo x y, HasDerivAt F ((4/3:ℝ)*t^(1/3:ℝ)) t := by
      intro t ht
      have hp : 0<t := hxp.trans ht.1
      simpa [F,show (4/3:ℝ)-1=1/3 by norm_num] using Real.hasDerivAt_rpow_const
        (Or.inl hp.ne') (p := (4/3:ℝ))
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F (fun t => (4/3:ℝ)*t^(1/3:ℝ))
      hlt hf hd
    have hp : 0<t := hxp.trans ht.1
    have hY' : t^(1/3:ℝ)≤y := (Real.rpow_le_rpow hp.le ht.2.le (by norm_num)).trans
      (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hY (by norm_num : (1/3:ℝ)≤1))
    have hh := (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp he.symm
    have bound : (4/3:ℝ)*t^(1/3:ℝ)*(y-x)≤(4/3:ℝ)*y := by
      exact mul_le_of_le_one_right (by positivity) hgap |>.trans
        (mul_le_mul_of_nonneg_left hY' (by norm_num))
    dsimp [F] at hh
    nlinarith

/-- A difference of one in the quadrature degree is absorbed by the
(O(mlog m)) remainder, including the fractional power. -/
theorem airy_degree_shift {a b x y : ℝ} (ha : 0<a) (hx : 1≤x) (hxy : x≤y)
    (hgap : y-x≤1) :
    |airySpanCenter a b x-airySpanCenter a b y|≤(8/a+2*|b/a|)*y := by
  have hxp : 0<x := zero_lt_one.trans_le hx
  have hY : 0<y := hxp.trans_le hxy
  obtain ⟨hp,hp'⟩ := rpow_four_thirds_shift hx hxy hgap
  have hs : 0≤y^2-x^2 := sub_nonneg.mpr (pow_le_pow_left₀ hxp.le hxy 2)
  have hs' : y^2-x^2≤2*y := by
    rw [show y^2-x^2=(y-x)*(y+x) by ring]
    calc
      _ ≤ 1*(y+x) := mul_le_mul_of_nonneg_right hgap (by positivity)
      _ ≤ _ := by linarith
  have he : |airySpanCenter a b x-airySpanCenter a b y| =
      |(4/a)*(y^2-x^2)+(b/a)*(y^(4/3:ℝ)-x^(4/3:ℝ))| := by
    rw [←abs_neg]
    congr 1
    unfold airySpanCenter
    ring
  rw [he]
  calc
    _ ≤ |(4/a)*(y^2-x^2)|+|(b/a)*(y^(4/3:ℝ)-x^(4/3:ℝ))| := abs_add_le _ _
    _ = (4/a)*(y^2-x^2)+|b/a| *(y^(4/3:ℝ)-x^(4/3:ℝ)) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤4/a),
        abs_of_nonneg hs,abs_of_nonneg hp]
    _ ≤ (4/a)*(2*y)+|b/a| *(2*y) := add_le_add
      (mul_le_mul_of_nonneg_left hs' (by positivity))
      (mul_le_mul_of_nonneg_left hp' (abs_nonneg _))
    _ = _ := by ring


theorem airySpanCenter_coefficients {j α d : ℝ} (hj : 0<j) :
    airySpanCenter (j^2/4) ((2:ℝ)^(4/3:ℝ)*α) d =
      (16/j^2)*d^2+((2:ℝ)^(10/3:ℝ)*α/j^2)*d^(4/3:ℝ) := by
  have hPow : (2:ℝ)^(10/3:ℝ)=4*(2:ℝ)^(4/3:ℝ) := by
    rw [show (10/3:ℝ)=2+4/3 by norm_num,Real.rpow_add (by norm_num : 0<(2:ℝ)),
      show (2:ℝ)^(2:ℝ)=4 by norm_num]
  unfold airySpanCenter
  rw [hPow]
  field_simp
  ring

/-- A lower compression certificate of degree (m) or (m-1) and a degree
(m) upper construction with uniform edge bounds imply the stated span error. -/
theorem airy_span_of_edge_certificates (D : ℕ → ℝ) {a b kL kU : ℝ}
    (ha : 0<a) (hL : 0≤kL) (hU : 0≤kU)
    (h : ∀ᶠ m : ℕ in atTop, ∃ (d : ℕ) (lLower uLower lUpper uUpper : ℝ),
      m-1≤d ∧ d≤m ∧ airyEdgeBounds a b kL kU d lLower uLower ∧
      airyEdgeBounds a b kL kU m lUpper uUpper ∧ uLower/lLower≤D m ∧ D m≤uUpper/lUpper) :
    (fun m : ℕ => D m-airySpanCenter a b m) =O[atTop] (fun m : ℕ => (m:ℝ)*Real.log m) := by
  have z := (isLittleO_log_rpow_atTop (r:=1) zero_lt_one).tendsto_div_nhds_zero
  simp only [Real.rpow_one] at z
  have zz := (z.comp tendsto_natCast_atTop_atTop).const_mul kL
  simp only [mul_zero] at zz
  have hsmall : ∀ᶠ n : ℕ in atTop, kL*Real.log n≤(a/2)*(n:ℝ) := by
    filter_upwards [zz.eventually (Iio_mem_nhds (show 0<a/2 by positivity)),
      eventually_ge_atTop (1:ℕ)] with n hn hn'
    have hp : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    have he : (kL*Real.log n)/(n:ℝ) < a/2 := by
      simpa only [Function.comp_apply,mul_div_assoc] using hn
    exact ((div_lt_iff₀ hp).mp he).le
  obtain ⟨N,hN⟩ := eventually_atTop.mp hsmall
  let K := airyRatioError a b kL kU
  let S := 8/a+2*|b/a|
  have hK : 0≤K := by unfold K airyRatioError; positivity
  have hS : 0≤S := by dsimp [S]; positivity
  apply Asymptotics.IsBigO.of_bound (K+S)
  filter_upwards [h,eventually_ge_atTop (N+1),eventually_ge_atTop (3:ℕ)] with m hm hmN hm3
  obtain ⟨d,lLower,uLower,lUpper,uUpper,hmd,hdm,hLower,hUpper,hdLower,hdUpper⟩ := hm
  have hd1 : (1:ℝ)≤d := by exact_mod_cast (by omega : 1≤d)
  have hm1 : (1:ℝ)≤m := by exact_mod_cast (by omega : 1≤m)
  have hdN : N≤d := by omega
  have hle : (d:ℝ)≤m := by exact_mod_cast hdm
  have hmd' : m≤d+1 := by omega
  have hgap : (m:ℝ)-(d:ℝ)≤1 := by exact_mod_cast (show (m:ℤ)-(d:ℤ)≤1 by omega)
  obtain ⟨_,hRLower⟩ := airy_ratio_error ha hd1 hL (hN d hdN) hLower
  obtain ⟨_,hRUpper⟩ := airy_ratio_error ha hm1 hL (hN m (by omega)) hUpper
  obtain ⟨hRLower, _⟩ := abs_le.mp hRLower
  obtain ⟨_, hRUpper⟩ := abs_le.mp hRUpper
  have hD := (abs_le.mp (airy_degree_shift ha hd1 hle hgap (b:=b))).1
  have hlog : 0≤Real.log (d:ℝ) := Real.log_nonneg hd1
  have hlle : Real.log (d:ℝ)≤Real.log (m:ℝ) :=
    Real.log_le_log (zero_lt_one.trans_le hd1) hle
  have hlog1 : 1≤Real.log (m:ℝ) := by
    apply (Real.le_log_iff_exp_le (zero_lt_one.trans_le hm1)).mpr
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast hm3)
  have hbLower : K*(d:ℝ)*Real.log d≤K*(m:ℝ)*Real.log m := by
    rw [mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK
    exact mul_le_mul hle hlle hlog (by positivity)
  have hBS : S*(m:ℝ)≤S*(m:ℝ)*Real.log m :=
    le_mul_of_one_le_right (by positivity) hlog1
  have hW : 0≤(m:ℝ)*Real.log m := mul_nonneg (by positivity) (Real.log_nonneg hm1)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hW,abs_le]
  change -((K+S)*((m:ℝ)*Real.log m))≤D m-airySpanCenter a b m ∧
    D m-airySpanCenter a b m≤(K+S)*((m:ℝ)*Real.log m)
  change -(K*(d:ℝ)*Real.log d)≤uLower/lLower-airySpanCenter a b d at hRLower
  change uUpper/lUpper-airySpanCenter a b m≤K*(m:ℝ)*Real.log m at hRUpper
  change -(S*(m:ℝ))≤airySpanCenter a b d-airySpanCenter a b m at hD
  constructor
  · linarith only [hRLower,hdLower,hD,hbLower,hBS]
  · nlinarith only [hRUpper,hdUpper,mul_nonneg hS hW]


end ResetSpan
