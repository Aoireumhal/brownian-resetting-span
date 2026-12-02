import ResetSpan.NewtonResidual
import ResetSpan.AtomIdent
noncomputable section
namespace ResetSpan.Newton
open ResetSpan.Quadrature

def fastWeights {k : ℕ} (z : NodeParams k) : Fin k → ℝ := fun i => z.1 i*Real.exp (z.2 i)

def profile {k : ℕ} (z : NodeParams k) (p b s : ℝ) :=
  atomicEval z.2 (fastWeights z) (p*b^2) b (fun a => Real.exp (-a*s))

def profileSlope {k : ℕ} (z : NodeParams k) (p b s : ℝ) :=
  atomicEval z.2 (fastWeights z) (p*b^2) b (fun a => (-a)*Real.exp (-a*s))

theorem profile_deriv {k : ℕ} (z : NodeParams k) (p b s : ℝ) :
    HasDerivAt (profile z p b) (profileSlope z p b s) s := by
  have term (d a : ℝ) : HasDerivAt (fun x => d*Real.exp (-a*x)) (d*((-a)*Real.exp (-a*s))) s := by
    convert (((hasDerivAt_id s).const_mul (-a)).exp.const_mul d) using 1 <;> first | rfl | (simp only [id_eq,mul_one,Pi.mul_apply]; ring)
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => term (fastWeights z i) (z.2 i))).add (term (p*b^2) b)

theorem eval_exponential {k j : ℕ} (hj : j<k) (δ a : ℝ) :
    value (2*k) δ (j*δ) (NormedSpace.exp (a • operator (2*k) δ) (unitVec (2*k) 0))=Real.exp (a*(j*δ)) ∧
    slope (2*k) δ (j*δ) (NormedSpace.exp (a • operator (2*k) δ) (unitVec (2*k) 0))=Real.exp (a*(j*δ))*a := by
  have hi := initial_evaluation hj δ
  simpa only [hi.1,hi.2,mul_one,zero_add] using
    exp_intertwine_jet (operator (2*k) δ) (value (2*k) δ (j*δ)) (slope (2*k) δ (j*δ))
      (j*δ) (fun v => (intertwines hj δ v).1) (fun v => (intertwines hj δ v).2) a (unitVec (2*k) 0)

theorem eval_atoms {k j : ℕ} (hj : j<k) (δ p b : ℝ) (z : NodeParams k) :
    let B := operator (2*k) δ
    let U := atoms B z+anchor (2*k) B p b
    value (2*k) δ (j*δ) U = profile z p b (1+j*δ) ∧
    slope (2*k) δ (j*δ) U = profileSlope z p b (1+j*δ) := by
  let x : ℝ := j*δ
  have fast (a : ℝ) : Real.exp a * Real.exp (-a*(1+x)) = Real.exp (-a*x) := by
    rw [← Real.exp_add]; congr 1; ring
  have slow : Real.exp (-b)*Real.exp (-b*x)=Real.exp (-b*(1+x)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [atoms,anchor,map_add,map_sum,map_smul,smul_eq_mul,
    fun a => (eval_exponential hj δ a).1,fun a => (eval_exponential hj δ a).2,
    profile,profileSlope,atomicEval,fastWeights]
  constructor
  · apply congrArg₂ (·+·)
    · apply Finset.sum_congr rfl; intro i _
      change z.1 i*Real.exp (-(z.2 i)*x)=_*(Real.exp (-(z.2 i)*(1+x)))
      rw [← fast,mul_assoc]
    · change p*b^2*Real.exp (-b)*Real.exp (-b*x)=_
      rw [mul_assoc,slow]
  · apply congrArg₂ (·+·)
    · apply Finset.sum_congr rfl; intro i _
      change z.1 i*(Real.exp (-(z.2 i)*x)* -z.2 i)=z.1 i*Real.exp (z.2 i)*((-z.2 i)*Real.exp (-(z.2 i)*(1+x)))
      rw [← fast]; ring
    · change p*b^2*Real.exp (-b)*(Real.exp (-b*x)* -b)=p*b^2*((-b)*Real.exp (-b*(1+x)))
      rw [←slow]; ring

/-- Scalar value and slope of the physical matching polynomial at a repeated node. -/
theorem contact_equations {k j : ℕ} (hj : j<k) (δ p C b : ℝ) (z : NodeParams k)
    (hr : residual k b ((δ,p,C),z)=0) :
    let s : ℝ := 1+j*δ
    ((b^2)⁻¹+C*s^2)*profile z p b s=1 ∧
    ((b^2)⁻¹+C*s^2)*profileSlope z p b s + 2*C*s*profile z p b s=0 := by
  let x : ℝ := j*δ
  let B := operator (2*k) δ
  let U := atoms B z+anchor (2*k) B p b
  let L := value (2*k) δ x
  let D := slope (2*k) δ x
  have opL (v : V (2*k)) : L (B v)=x*L v := (intertwines hj δ v).1
  have opD (v : V (2*k)) : D (B v)=L v+x*D v := (intertwines hj δ v).2
  have eq : multiplier (2*k) b C B U=unitVec (2*k) 0 := sub_eq_zero.mp hr
  have va := congrArg L eq
  have sl := congrArg D eq
  have st := initial_evaluation hj δ
  have raw := eval_atoms hj δ p b z
  change L U=profile z p b (1+x) ∧ D U=profileSlope z p b (1+x) at raw
  change L (unitVec (2*k) 0)=1 ∧ D (unitVec (2*k) 0)=0 at st
  simp only [multiplier,pow_two,add_apply,smul_apply,one_apply_eq_self,mul_apply_eq_comp,map_add,
    map_smul,smul_eq_mul,opL,opD,raw.1,raw.2,st.1,st.2] at va sl
  change ((b^2)⁻¹+C*(1+x)^2)*profile z p b (1+x)=1 ∧
    ((b^2)⁻¹+C*(1+x)^2)*profileSlope z p b (1+x)+2*C*(1+x)*profile z p b (1+x)=0
  constructor <;> first | linear_combination va | linear_combination sl

end ResetSpan.Newton
