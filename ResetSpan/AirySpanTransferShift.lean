import ResetSpan.AirySpanTransfer
import ResetSpan.AirySpanTransferOuter

noncomputable section
open Filter Set
open scoped Topology Asymptotics
namespace ResetSpan.Quadrature
open HardEdge

private theorem cube_root_gap {x y : ℝ} (hx : 1≤x) (hxy : x≤y) :
    0≤y^(1/3:ℝ)-x^(1/3:ℝ) ∧ y^(1/3:ℝ)-x^(1/3:ℝ)≤y-x := by
  have hxp := zero_lt_one.trans_le hx
  refine ⟨sub_nonneg.mpr (Real.rpow_le_rpow hxp.le hxy (by norm_num)),?_⟩
  rcases hxy.eq_or_lt with rfl|hlt
  · simp
  let f (t : ℝ) := t^(1/3:ℝ)
  have hc : ContinuousOn f (Icc x y) :=
    (Real.continuous_rpow_const (by norm_num : 0≤(1/3:ℝ))).continuousOn
  have hD : ∀ t ∈ Ioo x y, HasDerivAt f ((1/3:ℝ)*t^(-(2/3):ℝ)) t := by
    intro t ht
    have ht' := hxp.trans ht.1
    have hh := Real.hasDerivAt_rpow_const (Or.inl ht'.ne') (p:=(1/3:ℝ))
    rw [show (1/3:ℝ)-1=-(2/3) by norm_num] at hh
    exact hh
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope f _ hlt hc hD
  have hp : (1/3:ℝ)*t^(-(2/3):ℝ)≤1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (hx.trans ht.1.le)
      (by norm_num)) (by norm_num)).trans (by norm_num)
  have hh := (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp h.symm
  dsimp [f] at hh
  rw [hh]
  exact mul_le_of_le_one_left (sub_nonneg.mpr hxy) hp

private theorem abs_center_gap {b x y : ℝ} (hx : 1≤x) (hxy : x≤y) :
    |(4*y+b*y^(1/3:ℝ))-(4*x+b*x^(1/3:ℝ))|≤(4+|b|)*(y-x) := by
  obtain ⟨hL,hU⟩ := cube_root_gap hx hxy
  rw [show (4*y+b*y^(1/3:ℝ))-(4*x+b*x^(1/3:ℝ)) =
      4*(y-x)+b*(y^(1/3:ℝ)-x^(1/3:ℝ)) by ring]
  apply (abs_add_le ..).trans
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hxy)),abs_mul,abs_of_nonneg hL]
  have h := mul_le_mul_of_nonneg_left hU (abs_nonneg b)
  linarith only [h]

set_option maxHeartbeats 500000 in
/-- The ordinary edge errors survive logarithmic padding and quadratic
relative perturbation, with exactly the accuracy needed for Airy transfer. -/
theorem airy_outer_bounds_of_ordinary {a b e kL kU : ℝ} (ha : 0<a)
    (he : 0≤e) (hL : 0≤kL) (hU : 0≤kU)
    (ordinary : ∀ᶠ n : ℕ in atTop,
      |smallestLaguerreZero n-a/(n:ℝ)|≤kL/(n:ℝ)^2 ∧
      |largestLaguerreZero n-(4*(n:ℝ)+b*(n:ℝ)^(1/3:ℝ))|≤kU) :
    ∃ K₁ K₂ : ℝ,0≤K₁ ∧ 0≤K₂ ∧ ∀ᶠ m : ℕ in atTop,
      airyEdgeBounds a b K₁ K₂ m (airyOuterLower e m) (airyOuterUpper e m) := by
  let c := 1+2/Real.log 2
  have hc : 0≤c := by
    have hh : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
    dsimp [c]
    positivity
  let K₁ := e*(a+kL)+kL+a*c
  let K₂ := e*((4+|b|)*2+kU)+kU+(4+|b|)*c
  have hK₁ : 0≤K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0≤K₂ := by dsimp [K₂]; positivity
  refine ⟨K₁,K₂,hK₁,hK₂,?_⟩
  have hshift : Tendsto (fun m : ℕ => m+airyPadding m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_right _ _) tendsto_id
  filter_upwards [hshift.eventually ordinary,airy_padding_eventually_small,
    eventually_ge_atTop (3:ℕ)] with m hO hS hm
  let d := m+airyPadding m
  let x : ℝ := m
  let y : ℝ := d
  let l := smallestLaguerreZero d
  let u := largestLaguerreZero d
  have hx : 1≤x := by
    change (1:ℝ)≤(m:ℝ)
    exact_mod_cast (by omega : 1≤m)
  have hx' := zero_lt_one.trans_le hx
  have hxy : x≤y := by
    change (m:ℝ)≤(d:ℝ)
    exact_mod_cast (Nat.le_add_right m (airyPadding m))
  have hy : 1≤y := hx.trans hxy
  have hy' := zero_lt_one.trans_le hy
  have hY : y≤2*x := by
    change (d:ℝ)≤2*(m:ℝ)
    exact_mod_cast (show d≤2*m by dsimp [d]; omega)
  have hgap : y-x≤c*Real.log x := by
    dsimp [x,y,d,c]
    push_cast
    have h := airy_padding_log_bound hm
    linarith
  have hm3 : (3:ℝ)≤m := by exact_mod_cast hm
  have hlog : 1≤Real.log x :=
    (Real.le_log_iff_exp_le hx').mpr (Real.exp_one_lt_three.le.trans hm3)
  obtain ⟨hl,hu⟩ := hO
  change |l-a/y|≤kL/y^2 at hl
  change |u-(4*y+b*y^(1/3:ℝ))|≤kU at hu
  have hL' : kL/y^2≤kL/x^2 :=
    div_le_div_of_nonneg_left hL (by positivity) (pow_le_pow_left₀ hx'.le hxy 2)
  have hL'' : kL/y^2≤kL := div_le_self hL (by nlinarith only [hy,sq_nonneg (y-1)])
  have hA : a/y≤a := div_le_self ha.le hy
  have hLabs : |l|≤a+kL := by
    calc
      _ = |(l-a/y)+a/y| := by congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (by rw [abs_of_nonneg (by positivity : 0≤a/y)]; linarith)
  have hHardGap : |a/y-a/x|≤(a*c)*Real.log x/x^2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_left ha.le hx' hxy))]
    calc
      _ = (a*(y-x))/(x*y) := by field_simp; ring
      _ ≤ (a*(c*Real.log x))/(x*y) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgap ha.le) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc a c]
        apply div_le_div_of_nonneg_left (by positivity)
          (by positivity : 0<x^2)
        nlinarith only [mul_le_mul_of_nonneg_left hxy hx'.le]
  have hdist_l : |(1-e/x^2)*l-l|≤e*(a+kL)/x^2 := by
    rw [show (1-e/x^2)*l-l=-(e/x^2)*l by ring,abs_mul,abs_neg,
      abs_of_nonneg (by positivity : 0≤e/x^2)]
    exact (mul_le_mul_of_nonneg_left hLabs (by positivity)).trans_eq (by ring)
  have hroot : y^(1/3:ℝ)≤y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (1/3:ℝ)≤1)
  have hUabs : |u|≤((4+|b|)*2+kU)*x^2 := by
    calc
      _ = |(u-(4*y+b*y^(1/3:ℝ)))+(4*y+b*y^(1/3:ℝ))| := by congr 1; ring
      _ ≤ kU+(|4*y|+|b*y^(1/3:ℝ)|) := (abs_add_le ..).trans (add_le_add hu (abs_add_le ..))
      _ ≤ kU+(4+|b|)*y := by
        simp only [abs_mul,abs_of_nonneg (Real.rpow_nonneg hy'.le (1/3:ℝ)),
          abs_of_nonneg hy'.le,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
        nlinarith only [mul_le_mul_of_nonneg_left hroot (abs_nonneg b)]
      _ ≤ _ := by
        have hC : 0≤4+|b| := by positivity
        have hCC := mul_le_mul_of_nonneg_left hY hC
        have h1 : 1≤x^2 := by nlinarith [sq_nonneg (x-1)]
        have h2 : x≤x^2 := by nlinarith [sq_nonneg (x-1)]
        nlinarith only [hCC,mul_le_mul_of_nonneg_left h1 hU,
          mul_le_mul_of_nonneg_left h2 (by positivity : 0≤(4+|b|)*2)]
  have hdist_u : |(1+e/x^2)*u-u|≤e*((4+|b|)*2+kU) := by
    rw [show (1+e/x^2)*u-u=(e/x^2)*u by ring,abs_mul,
      abs_of_nonneg (by positivity : 0≤e/x^2)]
    exact (mul_le_mul_of_nonneg_left hUabs (by positivity)).trans_eq (by field_simp)
  change |(1-e/x^2)*l-a/x|≤K₁*Real.log x/x^2 ∧
    |(1+e/x^2)*u-(4*x+b*x^(1/3:ℝ))|≤K₂*Real.log x
  constructor
  · rw [show (1-e/x^2)*l-a/x=((1-e/x^2)*l-l)+((l-a/y)+(a/y-a/x)) by ring]
    apply (abs_add_le ..).trans
    have h := add_le_add hdist_l ((abs_add_le ..).trans (add_le_add (hl.trans hL') hHardGap))
    apply h.trans
    rw [←add_div,←add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    dsimp [K₁]
    nlinarith only [mul_le_mul_of_nonneg_left hlog (by positivity : 0≤e*(a+kL)+kL)]
  · rw [show (1+e/x^2)*u-(4*x+b*x^(1/3:ℝ)) =
      ((1+e/x^2)*u-u)+((u-(4*y+b*y^(1/3:ℝ)))+
        ((4*y+b*y^(1/3:ℝ))-(4*x+b*x^(1/3:ℝ)))) by ring]
    apply (abs_add_le ..).trans
    have hcen := (abs_center_gap (b:=b) hx hxy).trans
      (mul_le_mul_of_nonneg_left hgap (by positivity))
    have hh := add_le_add hdist_u ((abs_add_le ..).trans (add_le_add hu hcen))
    apply hh.trans
    dsimp [K₂]
    nlinarith only [mul_le_mul_of_nonneg_left hlog
      (by positivity : 0≤e*((4+|b|)*2+kU)+kU)]



private theorem edgeBounds_mono {a b kL kU jL jU d l u : ℝ} (hd : 1≤d)
    (hL : kL≤jL) (hU : kU≤jU) (h : airyEdgeBounds a b kL kU d l u) :
    airyEdgeBounds a b jL jU d l u :=
  ⟨h.1.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hL (Real.log_nonneg hd)) (sq_nonneg _)),
    h.2.trans (mul_le_mul_of_nonneg_right hU (Real.log_nonneg hd))⟩

/-- Combine the outward physical construction, ordinary edge estimates and
lower compression certificates into the Airy expansion for the infimum. -/
theorem airy_asymptotic_of_ordinary_and_lower_certificates {a b kL kU : ℝ}
    (ha : 0<a) (hL : 0≤kL) (hU : 0≤kU)
    (ordinary : ∀ᶠ n : ℕ in atTop,
      |smallestLaguerreZero n-a/(n:ℝ)|≤kL/(n:ℝ)^2 ∧
      |largestLaguerreZero n-(4*(n:ℝ)+b*(n:ℝ)^(1/3:ℝ))|≤kU)
    (lower : ∃ K₁ K₂ : ℝ,0≤K₁ ∧ 0≤K₂ ∧ ∀ᶠ m : ℕ in atTop,
      ∃ (d : ℕ) (l u : ℝ), m-1≤d ∧ d≤m ∧ airyEdgeBounds a b K₁ K₂ d l u ∧
        u/l≤minimalSpan m) :
    (fun m : ℕ => minimalSpan m-airySpanCenter a b m) =O[atTop]
      (fun m : ℕ => (m:ℝ)*Real.log m) := by
  obtain ⟨e,he,hOuter⟩ := eventual_airy_outer_span
  obtain ⟨jL,jU,hjL,hjU,hUpper⟩ := airy_outer_bounds_of_ordinary ha he.le hL hU ordinary
  obtain ⟨qL,qU,hqL,hqU,hLower⟩ := lower
  let KL := max jL qL
  let KU := max jU qU
  have hKL : 0≤KL := hjL.trans (le_max_left _ _)
  have hKU : 0≤KU := hjU.trans (le_max_left _ _)
  apply airy_span_of_edge_certificates minimalSpan ha hKL hKU
  filter_upwards [hOuter,hUpper,hLower,eventually_ge_atTop (2:ℕ)] with m hr hu hl hm
  obtain ⟨d,l,u,hd,hD,hb,hspan⟩ := hl
  have hd1 : (1:ℝ)≤d := by exact_mod_cast (by omega : 1≤d)
  have hm1 : (1:ℝ)≤m := by exact_mod_cast (by omega : 1≤m)
  exact ⟨d,l,u,airyOuterLower e m,airyOuterUpper e m,hd,hD,
    edgeBounds_mono hd1 (le_max_right _ _) (le_max_right _ _) hb,
    edgeBounds_mono hm1 (le_max_left _ _) (le_max_left _ _) hu,hspan,hr⟩



set_option maxHeartbeats 500000 in
/-- Inward relative (O(1/d)) bounds from the compression comparison suffice
for the full Airy expansion once the two ordinary edge estimates are known. -/
theorem airy_asymptotic_of_ordinary_and_inner_span {a b kL kU : ℝ}
    (ha : 0<a) (hL : 0≤kL) (hU : 0≤kU)
    (ordinary : ∀ᶠ n : ℕ in atTop,
      |smallestLaguerreZero n-a/(n:ℝ)|≤kL/(n:ℝ)^2 ∧
      |largestLaguerreZero n-(4*(n:ℝ)+b*(n:ℝ)^(1/3:ℝ))|≤kU)
    (inward : ∃ e : ℝ,0<e ∧ ∀ᶠ m : ℕ in atTop,
      ∃ d : ℕ, m-1≤d ∧ d≤m ∧
        ((1-e/(d:ℝ))*largestLaguerreZero d)/((1+e/(d:ℝ))*smallestLaguerreZero d)
          ≤minimalSpan m) :
    (fun m : ℕ => minimalSpan m-airySpanCenter a b m) =O[atTop]
      (fun m : ℕ => (m:ℝ)*Real.log m) := by
  apply airy_asymptotic_of_ordinary_and_lower_certificates ha hL hU ordinary
  obtain ⟨e,he,hinner⟩ := inward
  let KL := e*(a+kL)+kL
  let KU := e*(4+|b|+kU)+kU
  have hKL : 0≤KL := by dsimp [KL]; positivity
  have hKU : 0≤KU := by dsimp [KU]; positivity
  refine ⟨KL,KU,hKL,hKU,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp ordinary
  filter_upwards [hinner,eventually_ge_atTop (N+1),eventually_ge_atTop (4:ℕ)] with m hi hmN hm4
  obtain ⟨d,hd,hm,hr⟩ := hi
  let x : ℝ := d
  have hd3 : 3≤d := by omega
  have hx3 : (3:ℝ)≤x := by
    change (3:ℝ)≤(d:ℝ)
    exact_mod_cast hd3
  have hx : 1≤x := by linarith
  have xp : 0<x := zero_lt_one.trans_le hx
  have hlog : 1≤Real.log x :=
    (Real.le_log_iff_exp_le xp).mpr (Real.exp_one_lt_three.le.trans hx3)
  let l := smallestLaguerreZero d
  let u := largestLaguerreZero d
  obtain ⟨hlo,hhi⟩ := hN d (by omega)
  change |l-a/x|≤kL/x^2 at hlo
  change |u-(4*x+b*x^(1/3:ℝ))|≤kU at hhi
  have hx2 : x≤x^2 := by nlinarith [sq_nonneg (x-1)]
  have hLab : |l|≤(a+kL)/x := by
    calc
      _ = |(l-a/x)+a/x| := by congr 1; ring
      _ ≤ kL/x^2+a/x := by
        apply (abs_add_le ..).trans
        rw [abs_of_nonneg (by positivity : 0≤a/x)]
        linarith only [hlo]
      _ ≤ kL/x+a/x := by
        have h : kL/x^2≤kL/x := div_le_div_of_nonneg_left hL xp hx2
        linarith only [h]
      _ = _ := by rw [add_div,add_comm]
  have hroot : x^(1/3:ℝ)≤x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/3:ℝ)≤1)
  have hUab : |u|≤(4+|b|+kU)*x := by
    calc
      _ = |(u-(4*x+b*x^(1/3:ℝ)))+(4*x+b*x^(1/3:ℝ))| := by congr 1; ring
      _ ≤ kU+(|4*x|+|b*x^(1/3:ℝ)|) := (abs_add_le ..).trans (add_le_add hhi (abs_add_le ..))
      _ ≤ _ := by
        simp only [abs_mul,abs_of_nonneg (Real.rpow_nonneg xp.le (1/3:ℝ)),
          abs_of_nonneg xp.le,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
        nlinarith only [mul_le_mul_of_nonneg_left hroot (abs_nonneg b),
          mul_le_mul_of_nonneg_left hx hU]
  refine ⟨d,(1+e/x)*l,(1-e/x)*u,hd,hm,?_,hr⟩
  change |(1+e/x)*l-a/x|≤KL*Real.log x/x^2 ∧
    |(1-e/x)*u-(4*x+b*x^(1/3:ℝ))|≤KU*Real.log x
  constructor
  · rw [show (1+e/x)*l-a/x=(e/x)*l+(l-a/x) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤e/x)]
    calc
      _ ≤ (e/x)*((a+kL)/x)+kL/x^2 := add_le_add (mul_le_mul_of_nonneg_left hLab (by positivity)) hlo
      _ = KL/x^2 := by dsimp [KL]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_mul_of_one_le_right hKL hlog) (sq_nonneg _)
  · rw [show (1-e/x)*u-(4*x+b*x^(1/3:ℝ))=-(e/x)*u+(u-(4*x+b*x^(1/3:ℝ))) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤e/x)]
    calc
      _ ≤ (e/x)*((4+|b|+kU)*x)+kU := add_le_add (mul_le_mul_of_nonneg_left hUab (by positivity)) hhi
      _ = KU := by dsimp [KU]; field_simp
      _ ≤ _ := le_mul_of_one_le_right hKU hlog



theorem airy_expansion_explicit_of_ordinary_and_inner_span {j α kL kU : ℝ}
    (hj : 0<j) (hL : 0≤kL) (hU : 0≤kU)
    (ordinary : ∀ᶠ n : ℕ in atTop,
      |smallestLaguerreZero n-(j^2/4)/(n:ℝ)|≤kL/(n:ℝ)^2 ∧
      |largestLaguerreZero n-(4*(n:ℝ)+((2:ℝ)^(4/3:ℝ)*α)*(n:ℝ)^(1/3:ℝ))|≤kU)
    (inward : ∃ e : ℝ,0<e ∧ ∀ᶠ m : ℕ in atTop,
      ∃ d : ℕ, m-1≤d ∧ d≤m ∧
        ((1-e/(d:ℝ))*largestLaguerreZero d)/((1+e/(d:ℝ))*smallestLaguerreZero d)
          ≤minimalSpan m) :
    (fun m : ℕ => minimalSpan m-
      ((16/j^2)*(m:ℝ)^2+((2:ℝ)^(10/3:ℝ)*α/j^2)*(m:ℝ)^(4/3:ℝ))) =O[atTop]
      (fun m : ℕ => (m:ℝ)*Real.log m) := by
  simpa only [airySpanCenter_coefficients hj] using
    airy_asymptotic_of_ordinary_and_inner_span
      (a:=j^2/4) (b:=(2:ℝ)^(4/3:ℝ)*α) (by positivity) hL hU ordinary inward



/-- The hard-edge estimate, the outward physical construction and the exact
coefficient algebra are internal. It suffices to supply the ordinary
soft-edge (O(1)) remainder and the inward physical compression bound. -/
theorem airy_expansion_of_soft_edge_and_inner_span {α kU : ℝ} (hU : 0≤kU)
    (soft : ∀ᶠ n : ℕ in atTop,
      |largestLaguerreZero n-(4*(n:ℝ)+((2:ℝ)^(4/3:ℝ)*α)*(n:ℝ)^(1/3:ℝ))|≤kU)
    (inward : ∃ e : ℝ,0<e ∧ ∀ᶠ m : ℕ in atTop,
      ∃ d : ℕ, m-1≤d ∧ d≤m ∧
        ((1-e/(d:ℝ))*largestLaguerreZero d)/((1+e/(d:ℝ))*smallestLaguerreZero d)
          ≤minimalSpan m) :
    (fun m : ℕ => minimalSpan m-((16/firstBesselJ1Zero^2)*(m:ℝ)^2+
      ((2:ℝ)^(10/3:ℝ)*α/firstBesselJ1Zero^2)*(m:ℝ)^(4/3:ℝ))) =O[atTop]
      (fun m : ℕ => (m:ℝ)*Real.log m) := by
  obtain ⟨kL,hL,hard⟩ := eventual_ordinary_hard_error
  exact airy_expansion_explicit_of_ordinary_and_inner_span firstBesselJ1Zero_isLeast.1.1 hL hU
    (hard.and soft) inward


end ResetSpan.Quadrature
