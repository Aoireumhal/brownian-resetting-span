import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! An entire Laplace transform pinned down by its two half-plane estimates. -/
noncomputable section
open Filter Bornology Complex
open scoped Topology Asymptotics
namespace ResetSpan

private theorem quadratic_coeff_re {H : ℂ → ℂ} (hH : Differentiable ℂ H) (h0 : H 0=0)
    {K : ℝ} (hg : ∀ z : ℂ, ‖H z‖ ≤ K*(1+‖z‖)^2) :
    ∃ A B : ℂ, ∀ z : ℂ, H z=A*z^2+B*z := by
  have hO : H =O[cobounded ℂ] (fun z => z^2) := by
    apply Asymptotics.IsBigO.of_bound (4*|K|)
    filter_upwards [eventually_cobounded_le_norm (E:=ℂ) 1] with z hz
    rw [norm_pow]
    calc
      _ ≤ |K| *(1+‖z‖)^2 := (hg z).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
      _ ≤ |K| *(2*‖z‖)^2 := mul_le_mul_of_nonneg_left (by gcongr <;> linarith [norm_nonneg z]) (abs_nonneg _)
      _ = _ := by ring
  obtain ⟨p,hp,he⟩ := hH.exists_eq_polynomial_eval_of_isBigO_pow hO
  have hconst : p.coeff 0=0 := by rw [p.coeff_zero_eq_eval_zero]; exact (congrFun he 0).symm.trans h0
  refine ⟨p.coeff 2,p.coeff 1,fun z => ?_⟩
  rw [congrFun he z]; change p.eval z=_
  rw [Polynomial.eval_eq_sum_range' (n:=3) (by omega)]
  simp [Finset.sum_range_succ,hconst]; ring

/-- The contact bound forces the phase to be pi/8 and determines the real
Laplace transform on the entire real axis. -/
theorem probability_transform_rigidity {F : ℂ → ℂ} {c M : ℝ}
    (hd : Differentiable ℂ F) (hzero : F 0=1) (hc : 0≤c) (hc' : c≤3/4)
    (hpos : ∀ t : ℝ, 0<(F t).re)
    (hleft : ∀ z : ℂ, z.re≤0 → ‖F z‖≤Real.exp (-4*z.re))
    (hright : ∀ z : ℂ, 0<z.re →
      ‖(z^2+(c:ℂ)^2)*F z-(c:ℂ)^2‖ ≤ M*‖1+z‖^2*Real.exp (-4*z.re))
    (hopt : ∀ t : ℝ, 0<t → (t^2+c^2)*(F t).re ≤ c^2) :
    c=Real.pi/8 ∧ ∀ t : ℝ,
      (t^2+c^2)*(F t).re = c^2-c*t*Real.exp (-4*t) := by
  have hcp : 0<c := lt_of_le_of_ne hc (fun h => by
    have h1 := hopt 1 zero_lt_one
    rw [← h] at h1
    norm_num at h1
    exact (by simpa using hpos 1 : 0<(F 1).re).not_ge h1)
  let H (z : ℂ) := Complex.exp (4*z)*((z^2+(c:ℂ)^2)*F z-(c:ℂ)^2)
  have hnorm (z : ℂ) : ‖Complex.exp (4*z)‖=Real.exp (4*z.re) := by simp [Complex.norm_exp,mul_re]
  have hdH : Differentiable ℂ H := by dsimp [H]; fun_prop
  have h0 : H 0=0 := by simp [H,hzero]
  have hK : ∀ z : ℂ, ‖H z‖≤(1+2*c^2+|M|)*(1+‖z‖)^2 := by
    intro z
    rw [show ‖H z‖=Real.exp (4*z.re)*‖(z^2+(c:ℂ)^2)*F z-(c:ℂ)^2‖ by dsimp only [H]; rw [norm_mul,hnorm]]
    rcases le_or_gt z.re 0 with hz | hz
    · have hpre := norm_sub_le ((z^2+(c:ℂ)^2)*F z) ((c:ℂ)^2)
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc] at hpre
      have hzpre := norm_add_le (z^2) ((c:ℂ)^2)
      simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc] at hzpre
      have hprod := mul_le_mul hzpre (hleft z hz) (norm_nonneg _) (by positivity)
      have hExp : Real.exp (4*z.re)≤1 := Real.exp_le_one_iff.mpr (by linarith)
      have hneg : Real.exp (4*z.re)*Real.exp (-4*z.re)=1 := by rw [← Real.exp_add]; ring_nf; simp
      calc
        _ ≤ Real.exp (4*z.re)*((‖z‖^2+c^2)*Real.exp (-4*z.re)+c^2) :=
          mul_le_mul_of_nonneg_left (hpre.trans (add_le_add_left hprod _)) (Real.exp_pos _).le
        _ = ‖z‖^2+c^2+Real.exp (4*z.re)*c^2 := by linear_combination (‖z‖^2+c^2)*hneg
        _ ≤ ‖z‖^2+2*c^2 := by nlinarith only [mul_le_mul_of_nonneg_right hExp (sq_nonneg c)]
        _ ≤ _ := by nlinarith only [norm_nonneg z,sq_nonneg ‖z‖,abs_nonneg M,
          mul_nonneg (sq_nonneg c) (norm_nonneg z),mul_nonneg (sq_nonneg c) (sq_nonneg ‖z‖),
          mul_nonneg (abs_nonneg M) (sq_nonneg (1+‖z‖))]
    · have hh := mul_le_mul_of_nonneg_left (hright z hz) (Real.exp_pos (4*z.re)).le
      have he : Real.exp (4*z.re)*Real.exp (-4*z.re)=1 := by rw [← Real.exp_add]; ring_nf; simp
      have hadd : ‖1+z‖≤1+‖z‖ := by simpa using norm_add_le (1:ℂ) z
      calc
        _ ≤ M*‖1+z‖^2 := hh.trans_eq (by linear_combination (M*‖1+z‖^2)*he)
        _ ≤ |M| *‖1+z‖^2 := by gcongr; exact le_abs_self _
        _ ≤ |M| *(1+‖z‖)^2 := by gcongr
        _ ≤ _ := by gcongr; nlinarith only [sq_nonneg c]
  obtain ⟨A,B,hAB⟩ := quadratic_coeff_re hdH h0 hK
  have hreal (t : ℝ) :
      Real.exp (4*t)*((t^2+c^2)*(F t).re-c^2)=A.re*t^2+B.re*t := by
    have h := congrArg Complex.re (hAB (t:ℂ))
    change (Complex.exp (4*(t:ℂ))*(((t:ℂ)^2+(c:ℂ)^2)*F t-(c:ℂ)^2)).re = _ at h
    rw [show (4:ℂ)*(t:ℂ)=((4*t:ℝ):ℂ) by push_cast; rfl,← Complex.ofReal_exp] at h
    simpa only [← Complex.ofReal_pow,← Complex.ofReal_add,Complex.sub_re,Complex.add_re,
      Complex.mul_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,Complex.ofReal_re] using h
  have hnonpos : A.re≤0 := by
    by_contra! hA
    let t := 1+|B.re| /A.re
    have ht : 0<t := by dsimp [t]; positivity
    have h := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (4*t)).le (sub_nonpos.mpr (hopt t ht))
    rw [hreal] at h
    have hp : 0<A.re*t+B.re := by
      dsimp [t]; rw [mul_add,mul_one,mul_div_cancel₀ _ hA.ne']; linarith only [neg_abs_le B.re,hA]
    nlinarith only [mul_pos hp ht,h]
  have hnonneg : 0≤A.re := by
    by_contra! hA
    let t := 1+(|B.re|+c^2)/(-A.re)
    have ht1 : 1≤t := by dsimp [t]; have := div_nonneg (add_nonneg (abs_nonneg B.re) (sq_nonneg c)) (neg_pos.mpr hA).le; linarith
    have ht : 0<t := zero_lt_one.trans_le ht1
    have hA' : A.re*t=A.re-(|B.re|+c^2) := by dsimp [t]; field_simp [hA.ne]; ring
    have hb' : A.re*t-B.re < -c^2 := by rw [hA']; linarith only [neg_abs_le B.re,hA]
    have hlow : -c^2 ≤ Real.exp (4*(-t))*(((-t)^2+c^2)*(F (-t:ℝ)).re-c^2) := by
      have hf := mul_nonneg (add_nonneg (sq_nonneg (-t)) (sq_nonneg c)) (hpos (-t)).le
      have hexp := Real.exp_le_one_iff.mpr (show 4*(-t)≤0 by linarith)
      nlinarith only [mul_nonneg (Real.exp_pos (4*(-t))).le hf,
        mul_le_mul_of_nonneg_right hexp (sq_nonneg c)]
    rw [hreal] at hlow
    nlinarith only [hlow,mul_lt_mul_of_pos_right hb' ht,mul_le_mul_of_nonneg_right ht1 (sq_nonneg c)]
  have hA0 := le_antisymm hnonpos hnonneg
  have hpair (s : ℝ) (hs : s^2=c^2) :
      (-c^2*Real.cos (4*s)) = -A.re*s^2-B.im*s ∧
      (-c^2*Real.sin (4*s)) = -A.im*s^2+B.re*s := by
    have hh := hAB ((s:ℂ)*Complex.I)
    have hsq : ((s:ℂ)*Complex.I)^2=-(s^2:ℝ) := by rw [mul_pow,Complex.I_sq]; push_cast; ring
    have harg : (4:ℂ)*((s:ℂ)*Complex.I)=((4*s:ℝ):ℂ)*Complex.I := by push_cast; ring
    dsimp only [H] at hh
    rw [hsq,harg,Complex.exp_mul_I,show (-(s^2:ℝ):ℂ)+(c:ℂ)^2=0 by rw [hs]; push_cast; ring,
      zero_mul,zero_sub] at hh
    have hr := congrArg Complex.re hh
    have hi := congrArg Complex.im hh
    simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,← Complex.ofReal_pow,← Complex.ofReal_neg,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,Complex.mul_re,Complex.mul_im,mul_zero,zero_mul,sub_zero,
      Complex.I_re,Complex.I_im,mul_one,neg_zero,zero_add,add_zero] at hr hi
    constructor <;> nlinarith only [hr,hi]
  obtain ⟨h1,h2⟩ := hpair c rfl
  obtain ⟨h3,h4⟩ := hpair (-c) (by ring)
  rw [show 4*(-c)=-(4*c) by ring,Real.cos_neg] at h3
  rw [show 4*(-c)=-(4*c) by ring,Real.sin_neg] at h4
  have hcos : Real.cos (4*c)=0 := by
    apply (mul_eq_zero.mp (show c^2*Real.cos (4*c)=0 by rw [hA0] at h1 h3; linarith only [h1,h3])).resolve_left (pow_ne_zero _ hcp.ne')
  have hphase : 4*c=Real.pi/2 := Real.strictAntiOn_cos.injOn
    (show 4*c∈Set.Icc 0 Real.pi from ⟨by positivity,by linarith only [hc',Real.pi_gt_three]⟩)
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩ (hcos.trans Real.cos_pi_div_two.symm)
  have hB : B.re= -c := by
    rw [hphase,Real.sin_pi_div_two] at h2 h4
    have hp : (B.re+c)*c=0 := by nlinarith only [h2,h4]
    linarith only [(mul_eq_zero.mp hp).resolve_right hcp.ne']
  refine ⟨by linarith only [hphase],fun t => ?_⟩
  have h := hreal t
  rw [hA0,hB,zero_mul,zero_add] at h
  have he : Real.exp (-4*t)*Real.exp (4*t)=1 := by rw [← Real.exp_add]; ring_nf; simp
  linear_combination Real.exp (-4*t)*h - ((t^2+c^2)*(F t).re-c^2)*he

end ResetSpan
