import ResetSpan.Interpolation
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.Algebra.Polynomial
noncomputable section
open MeasureTheory Set Polynomial
namespace ResetSpan.Quadrature

def sampleNorm (k : ℕ) (p : ℝ[X]) :=
  ∫ x in Icc 1 ((k:ℝ)+1), |p.eval x| *x*Real.exp (-x)

private theorem sampleNorm_nonneg (k : ℕ) (p : ℝ[X]) : 0≤sampleNorm k p := by
  apply setIntegral_nonneg measurableSet_Icc
  intro x hx
  exact mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith [hx.1])) (Real.exp_pos _).le

/-- One controlled polynomial value in any interval of length h within [1,k+1]. -/
theorem cell_sample (k : ℕ) (p : ℝ[X]) {a h : ℝ} (hh : 0<h) (ha : 1≤a) (hb : a+h≤(k:ℝ)+1) :
    ∃ x ∈ Icc a (a+h), |p.eval x| ≤ Real.exp ((k:ℝ)+1)*sampleNorm k p/h := by
  have hab : a≤a+h := by linarith
  have hfun : Continuous (fun x : ℝ => |p.eval x| *x*Real.exp (-x)) := by fun_prop
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) p.continuous.abs.continuousOn
  let c := |p.eval x| *Real.exp (-((k:ℝ)+1))
  have hlow (z : ℝ) (hz : z∈Icc a (a+h)) : c ≤ |p.eval z| *z*Real.exp (-z) := by
    have h1 : |p.eval x| ≤ |p.eval z| := hmin hz
    have h2 : |p.eval z| ≤ |p.eval z| *z := by nlinarith [mul_nonneg (abs_nonneg (p.eval z)) (show 0≤z-1 by linarith [hz.1])]
    exact mul_le_mul (h1.trans h2) (Real.exp_le_exp.mpr (by linarith [hz.2])) (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (by linarith [hz.1]))
  have hc := setIntegral_ge_of_const_le (μ := volume) measurableSet_Icc (measure_Icc_lt_top.ne)
    (f := fun z => |p.eval z| *z*Real.exp (-z)) hlow hfun.integrableOn_Icc
  rw [Real.volume_real_Icc_of_le hab,smul_eq_mul] at hc
  have hsub : (Icc a (a+h):Set ℝ) ⊆ Icc 1 ((k:ℝ)+1) := Icc_subset_Icc ha hb
  have htotal : (∫ z in Icc a (a+h),|p.eval z| *z*Real.exp (-z))≤sampleNorm k p := by
    apply setIntegral_mono_set hfun.integrableOn_Icc _ (Filter.Eventually.of_forall hsub)
    filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Icc] with t ht
    change 0 ≤ |p.eval t| *t*Real.exp (-t)
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith [ht.1])) (Real.exp_pos _).le
  refine ⟨x,hx,(le_div_iff₀ hh).mpr ?_⟩
  change (a+h-a)*(|p.eval x| *Real.exp (-((k:ℝ)+1))) ≤ _ at hc
  have h := mul_le_mul_of_nonneg_left (hc.trans htotal) (Real.exp_pos ((k:ℝ)+1)).le
  rw [Real.exp_neg] at h
  field_simp at h
  linarith

/-- The estimate suppressing all polynomial tail and anchor errors uniformly in k. -/
theorem polynomial_tail {k : ℕ} (hk : 0<k) (p : ℝ[X]) (hp : p.natDegree≤2*k)
    (y : ℝ) (hy : 200*(k:ℝ)≤y) : |p.eval y|≤Real.exp (y/4)*sampleNorm k p := by
  classical
  let d := 2*k
  let h := (k:ℝ)/(2*((d:ℝ)+1))
  let a := fun i : ℕ => 1+2*(i:ℝ)*h
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  have hd : (d:ℝ)=2*(k:ℝ) := by dsimp [d]; push_cast; ring
  have hh : 0<h := by dsimp [h]; positivity
  have hrel : 2*((d:ℝ)+1)*h=k := by dsimp [h]; field_simp
  have hsmall : 1/6≤h := by
    dsimp [h]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hbound (i : ℕ) (hi : i≤d) : a i+h≤(k:ℝ)+1 := by
    have he : (i:ℝ)≤d := by exact_mod_cast hi
    dsimp [a]
    nlinarith [mul_le_mul_of_nonneg_right he hh.le]
  choose u hu hv using fun i : Fin (d+1) =>
    cell_sample k p hh (by dsimp [a]; linarith [mul_nonneg (by positivity : 0≤2*(i.val:ℝ)) hh.le] : 1≤a i.val) (hbound _ (by omega))
  let x := fun i : ℕ => if h : i<d+1 then u ⟨i,h⟩ else 0
  have hcell (i) (hi : i≤d) : x i∈Icc (a i) (a i+h) := by
    simpa only [x,dif_pos (Nat.lt_succ_of_le hi)] using hu ⟨i,Nat.lt_succ_of_le hi⟩
  have hval (i) (hi : i≤d) : |p.eval (x i)|≤6*Real.exp ((k:ℝ)+1)*sampleNorm k p := by
    have he := hv ⟨i,Nat.lt_succ_of_le hi⟩
    change |p.eval (u _)| ≤_ at he
    simp only [x,dif_pos (Nat.lt_succ_of_le hi)]
    apply he.trans
    apply (div_le_iff₀ hh).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hsmall (mul_nonneg (Real.exp_pos ((k:ℝ)+1)).le (sampleNorm_nonneg k p))]
  have sep {i j : ℕ} (hi : i≤d) (hj : j≤d) (hle : i<j) : h*((j:ℝ)-i)≤ x j-x i := by
    have he : (i:ℝ)+1 ≤ j := by exact_mod_cast hle
    have h1 := (hcell i hi).2
    have h2 := (hcell j hj).1
    dsimp [a] at h1 h2
    nlinarith only [h1,h2,mul_le_mul_of_nonneg_right he hh.le]
  have hsep (i : ℕ) (hi : i≤d) (j : ℕ) (hj : j≤d) :
      h*|(i:ℝ)-(j:ℝ)| ≤ |x i-x j| := by
    rcases lt_trichotomy i j with hlt|rfl|hgt
    · have hij : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt.le
      rw [abs_sub_comm,abs_sub_comm (x i),abs_of_nonneg (sub_nonneg.mpr hij)]
      exact (sep hi hj hlt).trans (le_abs_self _)
    · simp
    · have hji : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hgt.le
      rw [abs_of_nonneg (sub_nonneg.mpr hji)]
      exact (sep hj hi hgt).trans (le_abs_self _)
  have hn := sampleNorm_nonneg k p
  have hy' : 0≤y := le_trans (by positivity) hy
  have H := sampled_growth d x h (6*Real.exp ((k:ℝ)+1)*sampleNorm k p) y hh (by positivity) hy'
    (fun i hi => ⟨le_trans (by dsimp [a]; positivity) (hcell i hi).1,
      (hcell i hi).2.trans ((hbound i hi).trans (by linarith))⟩) hsep p hp hval
  have hdh : (k:ℝ)≤3*h*d := by rw [hd]; nlinarith [mul_le_mul_of_nonneg_left hsmall (by positivity : 0≤6*(k:ℝ))]
  have hrate : 2*y/h ≤ (18*y/k)*((d:ℝ)/3) := by
    rw [div_le_iff₀ hh]
    rw [show 18*y/k*((d:ℝ)/3)*h = (6*y*d*h)/k by ring,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hdh (by positivity : 0≤2*y)]
  have hfactor : (2*y/h)^d ≤ (18*y/k)^d*d.factorial := by
    have hpow := pow_le_pow_left₀ (by positivity : 0≤2*y/h) hrate d
    rw [mul_pow] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_left (factorial_growth d) (by positivity))
  have hprod := mul_le_mul_of_nonneg_right (absorb_interpolation hk hy) hn
  apply H.trans
  apply (div_le_iff₀ (by positivity)).mpr
  have hfac := mul_le_mul_of_nonneg_left hfactor (by positivity : 0≤6*Real.exp ((k:ℝ)+1)*sampleNorm k p)
  change _≤_ at hfac
  dsimp [d] at hfac
  nlinarith only [hfac,mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg (2*k).factorial)]
end ResetSpan.Quadrature
