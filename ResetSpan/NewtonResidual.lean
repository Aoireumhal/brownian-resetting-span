import ResetSpan.TaylorJet
import ResetSpan.Confluent
import ResetSpan.ExpIntertwine
noncomputable section
open Polynomial Set
namespace ResetSpan.Newton
open ResetSpan.Quadrature

abbrev Parameters := ℝ × (ℝ × ℝ)

def atoms {k : ℕ} (B : End (2*k)) (z : NodeParams k) :=
  ∑ i, z.1 i • (NormedSpace.exp ((-z.2 i) • B) (unitVec (2*k) 0))

def anchor (n : ℕ) (B : End n) (p b : ℝ) :=
  (p*b^2*Real.exp (-b)) • (NormedSpace.exp ((-b) • B) (unitVec n 0))

def residual (k : ℕ) (b : ℝ) (t : Parameters × NodeParams k) : V (2*k) :=
  let B := operator (2*k) t.1.1
  multiplier (2*k) b t.1.2.2 B (atoms B t.2 + anchor (2*k) B t.1.2.1 b) - unitVec (2*k) 0

theorem residual_smooth (k : ℕ) (b : ℝ) : ContDiff ℝ ⊤ (residual k b) := by
  have he : ContDiff ℝ ⊤ (NormedSpace.exp : End (2*k) → End (2*k)) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  unfold residual multiplier atoms anchor operator
  fun_prop

theorem atoms_shift {k : ℕ} (z : NodeParams k) :
    atoms (shift (2*k)) z=powerMoments z := by
  funext i
  simp [atoms,powerMoments,Finset.sum_apply,exp_shift_coordinate,mul_div_assoc]

theorem anchor_shift (n : ℕ) (p b : ℝ) :
    anchor n (shift n) p b = taylorVec n (fun s => p*b^2*Real.exp (-b*s)) := by
  funext i
  simp only [anchor,taylorVec,Pi.smul_apply,smul_eq_mul,iteratedDeriv_const_mul_field,
    iteratedDeriv_exp_const_mul,exp_shift_coordinate,mul_one]
  ring

theorem residual_at_zero {k : ℕ} (b p C : ℝ) (z : NodeParams k) :
    residual k b ((0,p,C),z) = multiplier (2*k) b C (shift (2*k))
      (powerMoments z+anchor (2*k) (shift (2*k)) p b)-unitVec (2*k) 0 := by
  simp [residual,operator,atoms_shift]

theorem reference_zero {k : ℕ} (b p C τ : ℝ) (z : NodeParams k) (hc : 1≤C) (ht : 0<τ)
    (hτ : C*τ^2=(b^2)⁻¹)
    (mom : ∀ i : Fin (2*k), moment hc ht p b (X^(i:ℕ))=
      ∑ j, z.1 j * (z.2 j)^(i:ℕ)) : residual k b ((0,p,C),z)=0 := by
  let F (s : ℝ) := 1/(C*(s^2+τ^2))
  let g (s : ℝ) := p*b^2*Real.exp (-b*s)
  have hCp : 0<C := by linarith
  have hden (s : ℝ) : 0<C*(s^2+τ^2) := mul_pos hCp (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht))
  have hF : ContDiff ℝ ⊤ F := by unfold F; fun_prop (disch := exact fun x => (hden x).ne')
  have hg : ContDiff ℝ ⊤ g := by unfold g; fun_prop
  have htarg : ContDiff ℝ ⊤ (fastTarget C τ p b) := hF.sub hg
  have hfull : (fun x => fastTarget C τ p b x + g x) = F := by
    funext s; dsimp [fastTarget,g,F]; ring
  have hmatch : powerMoments z=taylorVec (2*k) (fastTarget C τ p b) := by
    funext i
    rw [taylorVec,target_at_one hc ht,mom]
    unfold powerMoments
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [show -(z.2 j)=(-1)*z.2 j by ring,mul_pow]
    ring
  have hprod : (fun s => ((b^2)⁻¹+C*s^2)*F s)=(fun _ => 1) := by
    funext s
    rw [← hτ]
    dsimp [F]
    field_simp [(hden s).ne']
    <;> ring
  rw [residual_at_zero,hmatch,anchor_shift,← jet_add _ _ _ htarg hg,hfull,← jet_denominator _ _ _ F hF,hprod,jet_const_one,sub_self]

theorem reference_invertible {k : ℕ} (hk : 0<k) (b p C : ℝ) (z : NodeParams k)
    (hc : 0<C) (hy : Function.Injective z.2) (hw : ∀ i, z.1 i≠0) :
    (fderiv ℝ (residual k b) ((0,p,C),z) ∘L ContinuousLinearMap.inr ℝ Parameters (NodeParams k)).IsInvertible := by
  let pars : Parameters := (0,p,C)
  let embed := fun w : NodeParams k => (pars,w)
  have hem : HasFDerivAt embed (ContinuousLinearMap.inr ℝ Parameters (NodeParams k)) z := by
    exact (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hr := ((residual_smooth k b).differentiable (by decide) (pars,z)).hasFDerivAt.comp z hem
  let M := multiplier (2*k) b C (shift (2*k))
  let a := anchor (2*k) (shift (2*k)) p b
  have hm := (@powerMoments_smooth k).differentiable (by decide) z |>.hasFDerivAt
  have hd := (M.hasFDerivAt.comp z (hm.add_const a)).sub_const (unitVec (2*k) 0)
  have eq : residual k b ∘ embed = fun s => M (powerMoments s + a) - unitVec (2*k) 0 :=
    funext fun s => residual_at_zero b p C s
  rw [eq] at hr
  rw [hr.unique hd]
  exact (multiplier_invertible (2*k) b C hc).comp (moments_invertible hk z hy hw)

end ResetSpan.Newton
