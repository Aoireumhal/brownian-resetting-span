import ResetSpan.SincMoment
import ResetSpan.LaguerreLargestZero
import ResetSpan.HardEdgeOrthogonality
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Pi.Bounds

/-! A positive Gaussian rule of slightly higher degree approximates the signed sinc moments.
The real-variable sine Taylor remainder holds on the full positive half-line. -/

noncomputable section
open Finset Set MeasureTheory Filter Polynomial
open scoped Topology
namespace ResetSpan.Quadrature
open HardEdge

/-- The degree below K truncation of sinc(ν x). -/
def sincTaylor (K : ℕ) (ν : ℝ) : ℝ[X] :=
  ∑ j ∈ range K, monomial j (iteratedDeriv (j+1) Real.sin 0 * ν^j / (j+1).factorial)

theorem natDegree_sincTaylor (K : ℕ) (ν : ℝ) : (sincTaylor K ν).natDegree ≤ K := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_monomial_le _).trans (mem_range.mp hi).le

private theorem sinTaylor_eq (K : ℕ) (ν x : ℝ) (h : ν*x ≠ 0) :
    taylorWithinEval Real.sin K (uIcc 0 (ν*x)) 0 (ν*x) = (ν*x)*(sincTaylor K ν).eval x := by
  rw [taylor_within_apply,sum_range_succ']
  have hu := uniqueDiffOn_uIcc h.symm
  have hz : (0:ℝ) ∈ uIcc 0 (ν*x) := left_mem_uIcc
  simp only [iteratedDerivWithin_zero,Real.sin_zero,smul_zero,add_zero,sub_zero]
  unfold sincTaylor
  rw [eval_finsetSum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [iteratedDerivWithin_eq_iteratedDeriv hu Real.contDiff_sin.contDiffAt hz,eval_monomial]
  simp only [smul_eq_mul,mul_pow,pow_succ]
  ring

theorem sincTaylor_error {K : ℕ} (ν x : ℝ) (hy : 0 < ν*x) :
    |Real.sinc (ν*x) - (sincTaylor K ν).eval x| ≤ (ν*x)^K / (K+1).factorial := by
  obtain ⟨z,_,hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=K) (ne_of_lt hy)
    Real.contDiff_sin.contDiffOn
  rw [sinTaylor_eq K ν x hy.ne',sub_zero] at hz
  have h := congrArg abs hz
  rw [abs_div,abs_mul,abs_of_nonneg (pow_nonneg hy.le _),abs_of_nonneg (by positivity : 0≤((K+1).factorial:ℝ))] at h
  rw [Real.sinc_of_ne_zero hy.ne',div_sub' hy.ne',abs_div,abs_of_pos hy,div_le_iff₀ hy]
  calc
    _ = |iteratedDeriv (K+1) Real.sin z| * (ν*x)^(K+1) / (K+1).factorial := by
      simpa only [mul_comm ((sincTaylor K ν).eval x)] using h
    _ ≤ 1 * (ν*x)^(K+1) / (K+1).factorial :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.abs_iteratedDeriv_sin_le_one _ _)
        (pow_nonneg hy.le _)) (by positivity)
    _ = _ := by rw [pow_succ,one_mul]; ring

private theorem gamma_monomial_bound {n K : ℕ} {s : Finset ℝ} {w : ℝ → ℝ}
    {U : ℝ} (hw : ∀ x∈s, 0 ≤ w x ∧ 0<x ∧ x ≤ U)
    (exactness : ∀ f : ℝ[X], f.natDegree < 2*n → gammaMoment 1 f = ∑ x∈s,w x*f.eval x)
    (F : ℝ[X]) (hF : F.natDegree+K<2*n) (hpos : ∀ x : ℝ, 0<x → 0≤F.eval x) :
    gammaMoment 1 (X^K*F) ≤ U^K*gammaMoment 1 F := by
  have hd : (X^K*F).natDegree<2*n := by
    apply natDegree_mul_le.trans_lt
    rw [natDegree_X_pow]
    omega
  rw [exactness _ hd, exactness _ (by omega),mul_sum]
  apply sum_le_sum
  intro x hx
  obtain ⟨hw,hx',hxU⟩ := hw x hx
  rw [eval_mul,eval_pow,eval_X,mul_left_comm (U^K)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hx'.le hxU K) (hpos x hx')) hw

theorem abs_sinc_gauss_error {n K : ℕ} {s : Finset ℝ} {w : ℝ → ℝ}
    {U ν : ℝ} (hν : 0<ν) (hw : ∀ x∈s, 0 ≤ w x ∧ 0<x ∧ x ≤ U)
    (exactness : ∀ f : ℝ[X], f.natDegree < 2*n → gammaMoment 1 f = ∑ x∈s,w x*f.eval x)
    (F : ℝ[X]) (hF : F.natDegree+K<2*n) (hpos : ∀ x : ℝ, 0<x → 0≤F.eval x) :
    |sincMoment ν F - ∑ x∈s,w x*Real.sinc (ν*x)*F.eval x| ≤
      (2*(ν*U)^K / (K+1).factorial) * gammaMoment 1 F := by
  let T := sincTaylor K ν
  let a := ν^K / ((K+1).factorial:ℝ)
  let H := a • (X^K*F)
  have ha : 0≤a := by dsimp [a]; positivity
  have hd : (T*F).natDegree<2*n := natDegree_mul_le.trans_lt (by
    have := natDegree_sincTaylor K ν; dsimp only [T]; omega)
  have err (x : ℝ) (hx : 0<x) : |(Real.sinc (ν*x)-T.eval x)*F.eval x| ≤ H.eval x := by
    simp only [H,eval_smul,eval_mul,eval_pow,eval_X,smul_eq_mul,abs_mul,abs_of_nonneg (hpos x hx)]
    have he := sincTaylor_error (K:=K) ν x (mul_pos hν hx)
    apply le_trans (mul_le_mul_of_nonneg_right he (hpos x hx))
    dsimp [a]; rw [mul_pow]; ring_nf; rfl
  have hi := sinc_integral_le ν F (T*F+H) (by
    intro x hx; rw [eval_add,eval_mul]; nlinarith only [(abs_le.mp (err x hx)).2])
  have lo := le_sinc_integral ν F (T*F-H) (by
    intro x hx; rw [eval_sub,eval_mul]; nlinarith only [(abs_le.mp (err x hx)).1])
  have hH : H.natDegree<2*n := by
    apply (natDegree_smul_le _ _).trans_lt
    apply natDegree_mul_le.trans_lt
    rw [natDegree_X_pow]; omega
  have discrete : |(∑ x∈s,w x * Real.sinc (ν*x)*F.eval x) - gammaMoment 1 (T*F)| ≤ gammaMoment 1 H := by
    rw [exactness _ hd,exactness _ hH,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro x hx
    obtain ⟨h0,hx',_⟩ := hw x hx
    rw [eval_mul,show w x*Real.sinc (ν*x)*F.eval x-w x*(T.eval x*F.eval x)=
      w x*((Real.sinc (ν*x)-T.eval x)*F.eval x) by ring,abs_mul,abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (err x hx') h0
  simp only [map_add,map_sub] at hi lo
  have hBd := gamma_monomial_bound (K:=K) hw exactness F hF hpos
  have hH' : gammaMoment 1 H ≤ a*(U^K*gammaMoment 1 F) := by
    simpa [H] using mul_le_mul_of_nonneg_left hBd ha
  rw [abs_le] at discrete ⊢
  dsimp [a] at hH'
  rw [mul_pow,show 2*(ν^K*U^K)/((K+1).factorial:ℝ)*gammaMoment 1 F =
    2*(ν^K/((K+1).factorial:ℝ)*(U^K*gammaMoment 1 F)) by ring]
  constructor <;> linarith only [discrete.1,discrete.2,hi,lo,hH']

/-- On the physical construction interval, a single positive Gauss rule works for
all frequencies. Its degree exceeds the target by a fixed number depending only on ε. -/
theorem eventual_sinc_gauss_comparison :
    ∃ c : ℝ, 0<c ∧ ∀ ε : ℝ, 0<ε → ∃ K : ℕ, ∀ᶠ m : ℕ in atTop,
      ∃ (s : Finset ℝ) (w : ℝ → ℝ),
        (∀ x∈s, 0<w x ∧ 0<x ∧ smallestLaguerreZero (m+K) ≤ x ∧ x ≤ largestLaguerreZero (m+K)) ∧
        (∀ F : ℝ[X], F.natDegree<2*m → gammaMoment 1 F = ∑ x∈s,w x*F.eval x) ∧
        ∀ ν : ℝ, 0<ν → ν≤(18/25)/(m:ℝ) →
          (∀ x∈s,c≤Real.sinc (ν*x)) ∧ ∀ F : ℝ[X], F.natDegree<2*m →
          (∀ y : ℝ,0<y→0≤F.eval y) →
          |sincMoment ν F - ∑ x∈s,w x*Real.sinc (ν*x)*F.eval x| ≤ ε*gammaMoment 1 F := by
  obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn (s:=Icc (0:ℝ) 3)
    (nonempty_Icc.mpr (by norm_num)) Real.continuous_sinc.continuousOn
  refine ⟨Real.sinc v, Real.sinc_pos (by rw [abs_of_nonneg hv.1]; exact hv.2.trans_lt Real.pi_gt_three),
    ?_⟩
  intro ε hε
  have ht := (Real.summable_pow_div_factorial 3).tendsto_atTop_zero
  obtain ⟨K,hK⟩ := ((ht.eventually_lt_const (by linarith : 0<ε/2))).exists
  refine ⟨K,?_⟩
  have hsmall := (tendsto_add_atTop_nat K).eventually eventually_smallestLaguerreZero_spec
  filter_upwards [eventually_ge_atTop (24*K+1),hsmall] with m hm hsmin
  have hm0 : 0<m := by omega
  have hn : 0<m+K := by omega
  obtain ⟨s,w,_,hsw,hroots,hex⟩ := gammaMoment_one_gauss hn
  let U := 4*((m+K:ℕ):ℝ)
  have hu : largestLaguerreZero (m+K) ≤ U := by
    obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    dsimp [U]; rw [he,Nat.cast_succ]
    exact (largestLaguerreZero_spec n).2.2.1.le
  have hsup (x : ℝ) (hx : x∈s) := (largestLaguerreZero_isGreatest (m+K) hn).2 ((hroots x).mp hx)
  have hW (x : ℝ) (hx : x∈s) : 0 ≤ w x ∧ 0<x ∧ x ≤ U :=
    ⟨(hsw x hx).2.le,(hsw x hx).1,(hsup x hx).trans hu⟩
  refine ⟨s,w,fun x hx => ⟨(hsw x hx).2,(hsw x hx).1,
      hsmin.2 ⟨(hsw x hx).1,(hroots x).mp hx⟩,hsup x hx⟩,fun F hF => hex F (by omega),?_⟩
  intro ν hν hmax
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm0
  have hprod : ν*U ≤ 3 := by
    apply le_trans (mul_le_mul_of_nonneg_right hmax (by dsimp [U]; positivity))
    dsimp [U]
    push_cast
    field_simp
    have h' : (24:ℝ)*K+1 ≤ m := by exact_mod_cast hm
    linarith
  refine ⟨fun x hx => hmin ⟨(mul_pos hν (hsw x hx).1).le,
    (mul_le_mul_of_nonneg_left ((hsup x hx).trans hu) hν.le).trans hprod⟩,?_⟩
  intro F hF hpos
  have hG : 0≤gammaMoment 1 F := by
    rw [hex F (by omega)]
    exact sum_nonneg fun x hx => mul_nonneg (hsw x hx).2.le (hpos x (hsw x hx).1)
  apply (abs_sinc_gauss_error (K:=K) hν hW hex F (by omega) hpos).trans
  apply mul_le_mul_of_nonneg_right _ hG
  have hB : (ν*U)^K ≤ (3:ℝ)^K := pow_le_pow_left₀
    (mul_nonneg hν.le (by dsimp [U]; positivity)) hprod K
  have hfac : (K.factorial:ℝ) ≤ (K+1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ K)
  have hden : (0:ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos K
  calc
    _ ≤ 2*3^K/(K.factorial:ℝ) := div_le_div₀ (by positivity) (by linarith only [hB]) hden hfac
    _ ≤ ε := by rw [mul_div_assoc]; linarith only [hK]

end ResetSpan.Quadrature
