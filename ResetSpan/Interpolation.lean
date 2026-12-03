import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
noncomputable section
open Finset Polynomial
namespace ResetSpan.Quadrature

/-- The discrete product of distances to all grid indices except i. -/
theorem index_product (d i : ℕ) (hi : i≤d) :
    ∏ j ∈ (range (d+1)).erase i, |(i:ℝ)-(j:ℝ)| = (i.factorial:ℝ)*(d-i).factorial := by
  induction d with
  | zero =>
    have he : i=0 := by omega
    subst i
    norm_num [Finset.range_one]
  | succ d ih =>
    by_cases he : i=d+1
    · subst i
      rw [range_add_one,erase_insert (by simp : d+1 ∉ range (d+1))]
      have hh : (∏ j ∈ range (d+1),|(d+1:ℕ)-(j:ℝ)|) =
          ∏ j ∈ range (d+1),((d+1:ℕ)-(j:ℝ)) := by
        apply prod_congr rfl
        intro j hj
        apply abs_of_nonneg
        exact sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hj).le)
      rw [hh,prod_range_natCast_sub,← Nat.descFactorial_eq_prod_range,Nat.descFactorial_self]
      simp
    · have hle : i≤d := by omega
      rw [range_add_one,erase_insert_of_ne (Ne.symm he),prod_insert (by simp)]
      rw [ih hle,abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast hi))]
      have hs : d+1-i=(d-i)+1 := by omega
      rw [hs,Nat.factorial_succ]
      push_cast [Nat.cast_sub hle]
      ring

theorem factorial_growth (d : ℕ) : ((d:ℝ)/3)^d ≤ d.factorial := by
  have he := Real.pow_div_factorial_le_exp (x := (d:ℝ)) (by positivity) d
  have hd : Real.exp (d:ℝ)=(Real.exp 1)^d := by simpa using Real.exp_nat_mul 1 d
  rw [hd,div_le_iff₀ (by positivity)] at he
  have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le d
  rw [div_pow,div_le_iff₀ (by positivity)]
  nlinarith only [he,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg d.factorial)]

/-- Quantitative interpolation outside a sampled interval. -/
theorem sampled_growth (d : ℕ) (u : ℕ → ℝ) (h M y : ℝ) (hp : 0<h) (hM : 0≤M) (hy : 0≤y)
    (hu : ∀ i≤d, 0≤u i ∧ u i≤y)
    (hsep : ∀ i≤d, ∀ j≤d, h*|(i:ℝ)-(j:ℝ)| ≤ |u i-u j|)
    (p : ℝ[X]) (hd : p.natDegree≤d) (hv : ∀ i≤d, |p.eval (u i)|≤M) :
    |p.eval y|≤ M*(2*y/h)^d/(d.factorial:ℝ) := by
  classical
  let s := range (d+1)
  have hmem (i : ℕ) : i∈s ↔ i≤d := by simp [s,Nat.lt_succ_iff]
  have hin : Set.InjOn u s := by
    intro i hi j hj he
    have hh := hsep i ((hmem i).mp hi) j ((hmem j).mp hj)
    rw [he,sub_self,abs_zero] at hh
    have hz := nonpos_of_mul_nonpos_right hh hp
    have he' : (i:ℝ)=(j:ℝ) := sub_eq_zero.mp (abs_nonpos_iff.mp hz)
    exact_mod_cast he'
  have hh : p.degree < s.card :=
    p.degree_le_natDegree.trans_lt (by simpa [s] using (show (p.natDegree:WithBot ℕ)<(d+1:ℕ) by exact_mod_cast Nat.lt_succ_of_le hd))
  have hrep := Lagrange.eq_interpolate hin hh
  have hQ (i : ℕ) (hi : i∈s) : |(Lagrange.basis s u i).eval y| ≤
          (y/h)^d / ((i.factorial:ℝ)*(d-i).factorial) := by
    let t := s.erase i
    have ht : t.card=d := by simp [t,s,Finset.card_erase_of_mem hi]
    have hform : |(Lagrange.basis s u i).eval y| =
        (∏ j∈t, |y-u j|) / ∏ j∈t, |u i-u j| := by
      simp [Lagrange.basis,Lagrange.basisDivisor,eval_prod,Finset.abs_prod,abs_mul,
        abs_inv,Finset.prod_mul_distrib,div_eq_mul_inv,t,mul_comm]
    have hnum : (∏ j∈t, |y-u j|)≤y^d := by
      rw [←ht,← Finset.prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro j hj
      obtain ⟨hl,hr⟩ := hu j ((hmem j).mp (Finset.mem_of_mem_erase hj))
      rw [abs_of_nonneg (sub_nonneg.mpr hr)]
      linarith
    have hden : h^d*((i.factorial:ℝ)*(d-i).factorial) ≤ ∏ j∈t,|u i-u j| := by
      have he := Finset.prod_le_prod₀ (s := t) (fun j _ => mul_nonneg hp.le (abs_nonneg ((i:ℝ)-(j:ℝ))))
        (fun j hj => hsep i ((hmem i).mp hi) j ((hmem j).mp (Finset.mem_of_mem_erase hj)))
      rwa [Finset.prod_mul_distrib,Finset.prod_const,ht,show (∏ j∈t,|(i:ℝ)-(j:ℝ)|) = _ from index_product d i ((hmem i).mp hi)] at he
    have hdenpos : 0< h^d*((i.factorial:ℝ)*(d-i).factorial) := by positivity
    rw [hform,div_pow,div_div]
    exact div_le_div₀ (pow_nonneg hy _) hnum hdenpos hden
  have choose_id (i : ℕ) (hi : i∈s) :
      (y/h)^d/((i.factorial:ℝ)*(d-i).factorial)= (y/h)^d*(d.choose i)/(d.factorial:ℝ) := by
    have he : (d.choose i:ℝ)*i.factorial*(d-i).factorial=d.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial ((hmem i).mp hi)
    field_simp
    nlinarith only [congrArg (fun v : ℝ => (y/h)^d*v) he]
  have hchoose : (∑ i∈s,(d.choose i:ℝ))=2^d := by exact_mod_cast Nat.sum_range_choose d
  conv_lhs => rw [hrep,Lagrange.interpolate_apply,eval_finsetSum]
  calc
    _ ≤ ∑ i∈s, |(C (p.eval (u i))*Lagrange.basis s u i).eval y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i∈s, M*((y/h)^d*(d.choose i)/d.factorial) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [eval_mul,eval_C,abs_mul]
      exact mul_le_mul (hv i ((hmem i).mp hi)) ((hQ i hi).trans_eq (choose_id i hi)) (abs_nonneg _) hM
    _ = _ := by
      simp_rw [show ∀ i : ℕ, M*((y/h)^d*(d.choose i)/d.factorial)=(M*(y/h)^d/d.factorial)*(d.choose i) from fun i => by ring]
      rw [← Finset.mul_sum,hchoose,show 2*y/h=2*(y/h) by ring,mul_pow]
      ring

/-- Absorb the interpolation growth for y ≥ 80 k into one quarter of the
exponential rate, uniformly for every positive integer k. -/
theorem absorb_interpolation {k : ℕ} (hk : 0<k) {y : ℝ} (hy : 80*(k:ℝ)≤y) :
    6*Real.exp ((k:ℝ)+1)*(18*y/k)^(2*k) ≤ Real.exp (y/4) := by
  have hp : (0:ℝ)<k := by exact_mod_cast hk
  have hy' : 0≤y := le_trans (by positivity) hy
  let z := y/(80*k)
  have hz : 0≤z := by dsimp [z]; positivity
  have hz1 : 1 ≤ z := (le_div_iff₀ (by positivity : 0<80*(k:ℝ))).2 (by linarith)
  have hz' : z ≤ Real.exp (z-1) := by linarith [Real.add_one_le_exp (z-1)]
  have hc : (1440:ℝ)≤Real.exp 8 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.7) (show (2.7:ℝ)≤Real.exp 1 by linarith [Real.exp_one_gt_d9]) 8
    rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
  have hs : (6:ℝ)≤Real.exp 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.7) (show (2.7:ℝ)≤Real.exp 1 by linarith [Real.exp_one_gt_d9]) 2
    rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
  have hterm : 18*y/k≤Real.exp (8+(z-1)) := by
    rw [Real.exp_add,show 18*y/k=1440*z by dsimp [z]; ring]
    exact mul_le_mul hc hz' hz (Real.exp_pos _).le
  have hpow := pow_le_pow_left₀ (by positivity : 0≤18*y/k) hterm (2*k)
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  calc
    _ ≤ Real.exp 2*Real.exp ((k:ℝ)+1)*(Real.exp (8+(z-1)))^(2*k) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le) hpow (by positivity) (by positivity)
    _ = Real.exp ((2+((k:ℝ)+1))+(2*k:ℕ)*(8+(z-1))) := by rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    _ ≤ Real.exp (y/4) := by
      apply Real.exp_le_exp.mpr
      have hzv : (80*(k:ℝ))*z=y := by dsimp [z]; field_simp
      push_cast
      nlinarith only [hk',hy,hzv,mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hz1),hz1]
end ResetSpan.Quadrature
