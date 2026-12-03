import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace ResetSpan

private def slowShape (q : ℝ) : ℝ := (1+1.4*q^2)*Real.exp (-q)

private theorem slowShape_deriv (q : ℝ) :
    HasDerivAt slowShape ((1.4*(2/7-(q-1)^2))*Real.exp (-q)) q := by
  have hp : HasDerivAt (fun x : ℝ => 1+1.4*x^2) (2.8*q) q := by
    convert (((hasDerivAt_id q).pow 2).const_mul (1.4:ℝ)).const_add 1 using 1
    · funext x
      simp [Pi.pow_apply]
    · change 2.8*q = 1.4*((2:ℝ)*q^1*1)
      ring
  have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-q)) q := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-q)).comp q (hasDerivAt_id q).neg
  unfold slowShape
  convert hp.mul he using 1
  ring

private theorem reciprocal_exp_small {q d : ℝ} (hd : 0<d) (hq : d≤Real.exp q) :
    Real.exp (-q) ≤ 1/d := by
  rw [Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le hd hq

private theorem slow_shape_bound (q : ℝ) (hq : 1≤q) : slowShape q ≤ 0.93 := by
  let r := Real.sqrt (2/7)
  have hr0 : 0≤r := Real.sqrt_nonneg _
  have hr2 : r^2=2/7 := Real.sq_sqrt (by norm_num)
  have r53 : 1.53≤1+r := by nlinarith [mul_nonneg hr0 (by norm_num : 0≤(0.53:ℝ))]
  have increasing : MonotoneOn slowShape (Set.Icc 1 (1+r)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by unfold slowShape; fun_prop) (by unfold slowShape; fun_prop)
    intro t ht
    obtain ⟨hlo,hhi⟩ := interior_subset ht
    rw [(slowShape_deriv t).deriv]
    apply mul_nonneg _ (Real.exp_pos _).le
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr hlo) (by linarith : t-1≤r) 2
    nlinarith only [hr2,hs]
  have decreasing : AntitoneOn slowShape (Set.Ici (1+r)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (by unfold slowShape; fun_prop) (by unfold slowShape; fun_prop)
    intro t ht
    have h := interior_subset ht
    change 1+r≤t at h
    rw [(slowShape_deriv t).deriv]
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    have hs := pow_le_pow_left₀ hr0 (by linarith : r≤t-1) 2
    nlinarith only [hr2,hs]
  have hqr : slowShape q ≤ slowShape (1+r) := by
    by_cases h : q≤1+r
    · exact increasing ⟨hq,h⟩ ⟨by linarith,rfl.le⟩ h
    · exact decreasing Set.self_mem_Ici (le_of_not_ge h) (le_of_not_ge h)
  have dec : AntitoneOn (fun t : ℝ => t*Real.exp (-t)) (Set.Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (by fun_prop) (by fun_prop)
    intro t ht
    have h : 1≤t := interior_subset ht
    have hd := (hasDerivAt_id t).mul ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg)
    change HasDerivAt (fun t : ℝ => t*Real.exp (-t)) _ t at hd
    rw [hd.deriv]
    simp only [Function.comp_def,id_eq,one_mul]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (show 1-t≤0 by linarith) (Real.exp_pos (-t)).le]
  have a := dec (by norm_num : (1.53:ℝ) ∈ Set.Ici 1) (by change 1≤1+r; linarith) r53
  have ex := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1.53) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at ex
  have num : 2.8*1.53*Real.exp (-(1.53:ℝ)) ≤ 0.93 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [ex]
  refine hqr.trans ?_
  unfold slowShape
  have heq : 1+1.4*(1+r)^2=2.8*(1+r) := by nlinarith only [hr2]
  rw [heq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left a (by norm_num)).trans (by simpa only [mul_assoc] using num)

private theorem slow_shape_decreasing : AntitoneOn slowShape (Set.Ici 2) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) (by unfold slowShape; fun_prop) (by unfold slowShape; fun_prop)
  intro t ht
  have h : 2≤t := interior_subset ht
  rw [(slowShape_deriv t).deriv]
  apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) (by linarith : 1≤t-1) 2
  nlinarith only [hs]

/-- The lower C face is strictly negative across the whole slow search interval. -/
theorem slow_lower_face {p v q : ℝ} (hp : p≤1) (hv : v≤0.01) (hql : 1≤q) (hqh : q≤3) :
    (1+1.4*q^2)*(p*Real.exp (-q)+v)<1 := by
  have base : (1+1.4*q^2)*(p*Real.exp (-q)+v) ≤ slowShape q+(1+1.4*q^2)*0.01 := by
    have hp' := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-q)).le
    have h := mul_le_mul_of_nonneg_left (add_le_add hp' hv) (by positivity : 0≤1+1.4*q^2)
    unfold slowShape
    linarith only [h]
  have poly (u : ℝ) (hqu : q≤u) : (1+1.4*q^2)*0.01 ≤ (1+1.4*u^2)*0.01 := by
    have hs := pow_le_pow_left₀ (by linarith : 0≤q) hqu 2
    linarith only [hs]
  by_cases h2 : q≤2
  · linarith only [base,poly 2 h2,slow_shape_bound q hql]
  have q2 : 2≤q := le_of_not_ge h2
  by_cases h25 : q≤2.5
  · have h := slow_shape_decreasing Set.self_mem_Ici q2 q2
    have et := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤2) 9
    norm_num [Finset.sum_range_succ,Nat.factorial] at et
    have e := reciprocal_exp_small (by norm_num : (0:ℝ)<1000/136) (by linarith only [et] : 1000/136≤Real.exp 2)
    unfold slowShape at h base
    linarith only [base,poly 2.5 h25,h,e]
  · have q25 : 2.5≤q := le_of_not_ge h25
    have h := slow_shape_decreasing (by norm_num : (2.5:ℝ) ∈ Set.Ici 2) q2 q25
    have et := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤2.5) 9
    norm_num [Finset.sum_range_succ,Nat.factorial] at et
    have e := reciprocal_exp_small (by norm_num : (0:ℝ)<1000/83) (by linarith only [et] : 1000/83≤Real.exp 2.5)
    unfold slowShape at h base
    linarith only [base,poly 3 hqh,h,e]

/-- The upper C face is positive already at q=3/2. -/
theorem slow_upper_face {p v : ℝ} (hp : 0.99≤p) (hv : 0≤v) :
    1 < (1+1.6*(3/2:ℝ)^2)*(p*Real.exp (-(3/2:ℝ))+v) := by
  have he : Real.exp 1 < (2.72:ℝ) := by linarith [Real.exp_one_lt_d9]
  have e3 : Real.exp 3=(Real.exp 1)^3 := by rw [← Real.exp_nat_mul]; norm_num
  have es : Real.exp (3/2)^2 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hp3 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide : 3≠0)
  have hbound : Real.exp (3/2)<4.5 := by nlinarith [e3,es,Real.exp_pos (3/2)]
  have he' : 1 < 4.6*(p*Real.exp (-(3/2:ℝ))) := by
    rw [Real.exp_neg,← div_eq_mul_inv,← mul_div_assoc,lt_div_iff₀ (Real.exp_pos _)]
    linarith
  nlinarith

theorem slow_endpoints {p C v : ℝ} (hp : 0≤p) (hp' : p≤1) (hc : 0≤C) (hc' : C≤1.6)
    (hv : 0≤v) (hv' : v≤0.01) :
    (1+C)*(p*Real.exp (-1)+v)<1 ∧ (1+C*3^2)*(p*Real.exp (-3)+v)<1 := by
  have he : (2.7:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have e3 : Real.exp 3=(Real.exp 1)^3 := by rw [← Real.exp_nat_mul]; norm_num
  have he3 : (19:ℝ)<Real.exp 3 := by
    have h := pow_lt_pow_left₀ he (by norm_num : (0:ℝ)≤2.7) (by decide : 3≠0)
    rw [e3]; linarith
  have hneg (q d : ℝ) (hd : 0<d) (hh : d < Real.exp q) :
      p*Real.exp (-q)+v ≤ 1/d+0.01 := by
    apply add_le_add _ hv'
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right hp' (Real.exp_pos _).le).trans (one_div_le_one_div_of_le hd hh.le)
  constructor
  · have hh := mul_le_mul (by linarith : 1+C≤2.6) (hneg 1 2.7 (by norm_num) he)
      (add_nonneg (mul_nonneg hp (Real.exp_pos _).le) hv) (by norm_num)
    linarith
  · have hh := mul_le_mul (by linarith : 1+C*3^2≤15.4) (hneg 3 19 (by norm_num) he3)
      (add_nonneg (mul_nonneg hp (Real.exp_pos _).le) hv) (by norm_num)
    linarith
end ResetSpan
