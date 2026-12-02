import ResetSpan.GaussReference
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Order.Interval.Set.Infinite
noncomputable section
open Polynomial Set MeasureTheory
namespace ResetSpan.Quadrature

def gammaDensity (j : ℕ) (p : ℝ[X]) (x : ℝ) := Real.exp (-x)*x^j*p.eval x

private theorem gammaMonoDensity (j n : ℕ) (c : ℝ) :
    gammaDensity j (monomial n c) = fun x => c*(Real.exp (-x)*x^(j+n)) := by
  funext x
  simp only [gammaDensity,eval_monomial,pow_add]
  ring

theorem gamma_integrable (j : ℕ) (p : ℝ[X]) : IntegrableOn (gammaDensity j p) (Ioi 0) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    have he : gammaDensity j (f+g)= gammaDensity j f+gammaDensity j g := by
      funext x; simp only [gammaDensity,eval_add,Pi.add_apply,mul_add]
    rw [he]; exact hf.add hg
  | monomial n c =>
    rw [gammaMonoDensity]
    have h := Real.GammaIntegral_convergent (by positivity : 0<((j+n:ℕ):ℝ)+1)
    change Integrable _ (volume.restrict (Ioi (0:ℝ)))
    simpa only [add_sub_cancel_right,Real.rpow_natCast] using h.const_mul c

def gammaMoment (j : ℕ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x in Ioi 0, gammaDensity j p x
  map_add' p q := by
    simpa only [gammaDensity,eval_add,mul_add] using integral_add (gamma_integrable j p) (gamma_integrable j q)
  map_smul' c p := by
    have h (x : ℝ) : gammaDensity j (c • p) x=c*gammaDensity j p x := by
      simp only [gammaDensity,smul_eq_C_mul,eval_mul,eval_C]; ring
    simp only [h,integral_const_mul,RingHom.id_apply,smul_eq_mul]

theorem gamma_monomial (j n : ℕ) (c : ℝ) :
    gammaMoment j (monomial n c) = c * (j+n).factorial := by
  change (∫ x in Ioi 0, gammaDensity j (monomial n c) x)=_
  rw [gammaMonoDensity,integral_const_mul]
  have h := Real.Gamma_eq_integral (by positivity : 0<((j+n:ℕ):ℝ)+1)
  simpa only [add_sub_cancel_right,Real.rpow_natCast,Real.Gamma_nat_eq_factorial] using congrArg (c*·) h.symm

theorem gamma_square_pos (j : ℕ) (p : ℝ[X]) (hp : p ≠ 0) : 0 < gammaMoment j (p^2) := by
  change 0<∫ x in Ioi 0, gammaDensity j (p^2) x
  have hm : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), 0≤gammaDensity j (p^2) x := by
    filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with x hx
    simp only [gammaDensity,eval_pow]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (le_of_lt hx) _)) (sq_nonneg _)
  apply (setIntegral_pos_iff_support_of_nonneg_ae hm (gamma_integrable j (p^2))).mpr
  have hcont : Continuous (gammaDensity j (p^2)) := by
    unfold gammaDensity
    exact ((Real.continuous_exp.comp continuous_id.neg).mul (continuous_id.pow _)).mul (p^2).continuous
  apply (hcont.isOpen_support.inter isOpen_Ioi).measure_pos volume
  obtain ⟨z,hz,hn⟩ := (Ioi_infinite (0:ℝ)).exists_notMem_finset p.roots.toFinset
  have hne : p.eval z ≠ 0 := fun he => hn (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he))
  refine ⟨z,?_,hz⟩
  change gammaDensity j (p^2) z ≠ 0
  simp only [gammaDensity,eval_pow]
  exact (mul_pos (mul_pos (Real.exp_pos _) (pow_pos hz _)) (sq_pos_of_ne_zero hne)).ne'

theorem gamma_parts (p : ℝ[X]) :
    gammaMoment 2 (derivative p) = gammaMoment 2 p - 2*gammaMoment 1 p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add]; linarith
  | monomial n c =>
    cases n with
    | zero => rw [gamma_monomial,gamma_monomial,derivative_monomial]; norm_num [Nat.factorial]; ring
    | succ n =>
      rw [derivative_monomial_succ,gamma_monomial,gamma_monomial,gamma_monomial]
      rw [show 2+(n+1)=(2+n)+1 by omega,Nat.factorial_succ,show 1+(n+1)=2+n by omega]
      push_cast
      ring

theorem gamma_lower_node_estimate (k : ℕ) (p : ℝ[X]) (h : p.natDegree<k) :
    2*gammaMoment 1 (p^2) ≤ (k:ℝ)*gammaMoment 2 (p^2) :=
  adjacent_weight_bound (gammaMoment 1) (gammaMoment 2)
    (fun q => by by_cases hh : q=0; simp [hh]; exact (gamma_square_pos 1 q hh).le)
    (gamma_square_pos 2) gamma_parts k p h
end ResetSpan.Quadrature
