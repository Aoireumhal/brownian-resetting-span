import ResetSpan.Model
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Second variation of the Brownian contact along a stationary parameter path. -/

noncomputable section
open Finset
namespace ResetSpan

/-- Scalar Taylor data with zero velocity; acceleration is the unscaled second derivative. -/
structure StationaryJet (f : ℝ → ℝ) (v a : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f 0
  val : f 0=v
  slope : deriv f 0=0
  accel : iteratedDeriv 2 f 0=a

namespace StationaryJet
variable {f g : ℝ → ℝ} {v w a b : ℝ}

protected theorem hasDeriv (h : StationaryJet f v a) : HasDerivAt f 0 0 := by
  simpa only [h.slope] using (h.smooth.differentiableAt (by decide)).hasDerivAt

protected theorem const (c : ℝ) : StationaryJet (fun _ => c) c 0 :=
  ⟨contDiffAt_const,rfl,by simp,by rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ']; simp only [show deriv (fun _ : ℝ => c) = 0 by funext x; simp,iteratedDeriv_one,deriv_zero,Pi.zero_apply]⟩

protected theorem add (h : StationaryJet f v a) (k : StationaryJet g w b) :
    StationaryJet (fun t => f t+g t) (v+w) (a+b) := by
  refine ⟨h.smooth.add k.smooth,by rw [h.val,k.val],?_,?_⟩
  · exact (h.hasDeriv.add k.hasDeriv).deriv.trans (by ring)
  · change iteratedDeriv 2 (f+g) 0=_
    rw [iteratedDeriv_add h.smooth k.smooth,h.accel,k.accel]

protected theorem neg (h : StationaryJet f v a) : StationaryJet (fun t => -f t) (-v) (-a) :=
  ⟨h.smooth.neg,congrArg Neg.neg h.val,(h.hasDeriv.neg).deriv.trans (by ring),
    (iteratedDeriv_fun_neg 2 f 0).trans (congrArg Neg.neg h.accel)⟩

protected theorem mul (h : StationaryJet f v a) (k : StationaryJet g w b) :
    StationaryJet (fun t => f t*g t) (v*w) (a*w+v*b) := by
  refine ⟨h.smooth.mul k.smooth,by rw [h.val,k.val],(h.hasDeriv.mul k.hasDeriv).deriv.trans (by ring),?_⟩
  change iteratedDeriv 2 (f*g) 0=_
  rw [iteratedDeriv_mul h.smooth k.smooth]
  norm_num [sum_range_succ,h.accel,k.accel,h.slope,k.slope,h.val,k.val]; ring

protected theorem exp (h : StationaryJet f v a) :
    StationaryJet (fun t => Real.exp (f t)) (Real.exp v) (a*Real.exp v) := by
  refine ⟨h.smooth.exp,congrArg Real.exp h.val,h.hasDeriv.exp.deriv.trans (by ring),?_⟩
  change iteratedDeriv 2 (Real.exp ∘ f) 0=_
  rw [iteratedDeriv_comp_two Real.contDiff_exp.contDiffAt h.smooth,h.slope,h.accel,h.val]
  simp [mul_comm]

protected theorem sum {ι : Type*} [Fintype ι] {F : ι → ℝ → ℝ} {v a : ι → ℝ}
    (h : ∀ i,StationaryJet (F i) (v i) (a i)) :
    StationaryJet (fun t => ∑ i,F i t) (∑ i,v i) (∑ i,a i) := by
  refine ⟨ContDiffAt.sum (fun i _ => (h i).smooth),by simp only [fun i => (h i).val],?_,?_⟩
  · simpa only [sum_const_zero] using (HasDerivAt.fun_sum (u:=univ) (fun i _ => (h i).hasDeriv)).deriv
  · rw [iteratedDeriv_fun_sum (fun i _ => (h i).smooth)]
    exact sum_congr rfl (fun i _ => (h i).accel)

end StationaryJet

/-- The first-order spatial variation of the Laplace law under weight and site accelerations. -/
def laplaceVariation {ι : Type*} [Fintype ι] (p a dp da : ι → ℝ) (q : ℝ) : ℝ :=
  ∑ i, (dp i-p i*da i*q)*Real.exp (-a i*q)

theorem stationary_contact_second {ι : Type*} [Fintype ι] {P A : ℝ → ι → ℝ}
    {p a dp da : ι → ℝ} {Q : ℝ → ℝ} {q dq : ℝ} (C : ℝ)
    (hp : ∀ i, StationaryJet (fun t => P t i) (p i) (dp i))
    (ha : ∀ i, StationaryJet (fun t => A t i) (a i) (da i))
    (hq : StationaryJet Q q dq) (hapos : ∀ i, 0<a i) :
    iteratedDeriv 2 (fun t => contact (P t) (A t) C (Q t)) 0 =
      (1+C*q^2)*laplaceVariation p a dp da q + dq*deriv (contact p a C) q := by
  have hAtoms (i : ι) := (hp i).mul (((ha i).neg.mul hq).exp)
  have hL := StationaryJet.sum hAtoms
  have hC := (StationaryJet.const 1).add ((StationaryJet.const C).mul (hq.mul hq))
  have h := (hC.mul hL).add (StationaryJet.const (-1))
  have hf : (fun t => contact (P t) (A t) C (Q t)) =
      fun t => (1+C*(Q t*Q t))*(∑ i, P t i*Real.exp (-A t i*Q t))+(-1) := by
    funext t; simp only [contact,laplace,pow_two,sub_eq_add_neg]
  rw [hf,h.accel,(contact_deriv p a hapos C q).deriv]
  simp only [laplaceVariation,jet,jetTerm,pow_one,Nat.cast_one,
    zero_mul,zero_add,add_zero]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  field_simp [(hapos i).ne']
  ring

end ResetSpan
