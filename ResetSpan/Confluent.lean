import ResetSpan.GaussExistence
import ResetSpan.ParameterGlue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
noncomputable section
open Polynomial Set
namespace ResetSpan.Quadrature
abbrev NodeParams (k : ℕ) := (Fin k → ℝ) × (Fin k → ℝ)
abbrev JetSpace (k : ℕ) := Fin (2*k) → ℝ

def testJet {k : ℕ} (y w u v : Fin k → ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun P := ∑ i, (u i * P.eval (y i) + w i*v i*P.derivative.eval (y i))
  map_add' P Q := by
    simp only [eval_add,map_add,mul_add,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  map_smul' r P := by
    simp only [smul_eq_C_mul,map_smul,eval_mul,eval_C,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [derivative_mul]
    ring

/-- Invertibility of the confluent moment system, also when a node is zero. -/
theorem kernel_confluent {k : ℕ} (hk : 0<k) (y w u v : Fin k → ℝ)
    (hy : Function.Injective y) (hw : ∀ i, w i ≠ 0)
    (h : ∀ n : Fin (2*k), testJet y w u v (X^(n:ℕ)) = 0) : u=0 ∧ v=0 := by
  classical
  let T := testJet y w u v
  have hz (P : ℝ[X]) (hP : P.natDegree<2*k) : T P=0 := by
    rw [← ofFn_comp_toFn_eq_id_of_natDegree_lt hP,ofFn_eq_sum_monomial,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [← C_mul_X_pow_eq_monomial,← smul_eq_C_mul,map_smul,h i,smul_zero]
  let Q (i : Fin k) := Lagrange.basis Finset.univ y i
  have qself (i : Fin k) : (Q i).eval (y i)=1 :=
    Lagrange.eval_basis_self hy.injOn (Finset.mem_univ i)
  have qother (i j : Fin k) (hne : i≠j) : (Q i).eval (y j)=0 :=
    Lagrange.eval_basis_of_ne hne (Finset.mem_univ j)
  have qdeg (i : Fin k) : (Q i).natDegree=k-1 := by
    simpa [Q] using Lagrange.natDegree_basis hy.injOn (Finset.mem_univ i)
  have v0 : v=0 := by
    funext i
    let P := (X-C (y i))*(Q i)^2
    have hdeg : P.natDegree<2*k := by
      apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_pow,qdeg]
      simp only [natDegree_X_sub_C]
      omega
    have ht := hz P hdeg
    change (∑ j, (u j * P.eval (y j) + w j*v j*P.derivative.eval (y j)))=0 at ht
    rw [Finset.sum_eq_single i] at ht
    · simpa [P,derivative_mul,derivative_pow,qself,hw i] using ht
    · intro j _ hji
      simp [P,derivative_mul,derivative_pow,qother i j hji.symm]
    · simp
  refine ⟨?_,v0⟩
  funext i
  have ht := hz ((Q i)^2) (by rw [natDegree_pow,qdeg]; omega)
  change (∑ j, (u j * ((Q i)^2).eval (y j) + w j*v j*((Q i)^2).derivative.eval (y j)))=0 at ht
  rw [Finset.sum_eq_single i] at ht
  · simpa [v0,qself] using ht
  · intro j _ hji
    simp [v0,qother i j hji.symm]
  · simp

def powerMoments {k : ℕ} (z : NodeParams k) : JetSpace k :=
  fun n => ∑ i, z.1 i * (-(z.2 i))^(n:ℕ) / (n.val.factorial : ℝ)

theorem powerMoments_smooth {k : ℕ} : ContDiff ℝ ⊤ (@powerMoments k) := by
  unfold powerMoments
  fun_prop

/-- Directional differentiation of a weighted atomic polynomial moment. -/
theorem pathMoment_deriv {k : ℕ} (z h : NodeParams k) (P : ℝ[X]) :
    HasDerivAt (fun t : ℝ => ∑ i, (z.1 i+t*h.1 i)*P.eval (z.2 i+t*h.2 i))
      (testJet z.2 z.1 h.1 h.2 P) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  have hp (a b : ℝ) : HasDerivAt (fun t : ℝ => a+t*b) b 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const b).const_add a)
  have he := (P.hasDerivAt (z.2 i)).comp_of_eq 0 (hp (z.2 i) (h.2 i)) (by simp)
  convert (hp (z.1 i) (h.1 i)).mul he using 1 <;> first | rfl | (simp only [Function.comp_apply,Pi.mul_apply,zero_mul,add_zero]; ring)

theorem moments_derivative {k : ℕ} (z h : NodeParams k) (n : Fin (2*k)) :
    fderiv ℝ powerMoments z h n =
      ((-1:ℝ)^(n:ℕ)/n.val.factorial) * testJet z.2 z.1 h.1 h.2 (X^(n:ℕ)) := by
  let path := fun t : ℝ => z+t • h
  have hp : HasDerivAt path h 0 := by
    simpa [path] using (((hasDerivAt_id (0:ℝ)).smul_const h).const_add z)
  have hz : path 0 = z := by simp [path]
  have hm := (@powerMoments_smooth k).differentiable (by decide) |>.differentiableAt (x := z) |>.hasFDerivAt
  have hh := (hm.comp_hasDerivAt_of_eq 0 hp hz.symm)
  have hx := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2*k) => ℝ) n).hasFDerivAt.comp_hasDerivAt 0 hh
  have hstar := (pathMoment_deriv z h (X^(n:ℕ))).const_mul (((-1:ℝ)^(n:ℕ))/n.val.factorial)
  exact hx.unique (hstar.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => by
    simp [Function.comp_def,path,powerMoments,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show -(t*h.2 i) + -z.2 i=(-1)*(z.2 i+t*h.2 i) by ring,mul_pow]
    ring)))

theorem moments_invertible {k : ℕ} (hk : 0<k) (z : NodeParams k)
    (hy : Function.Injective z.2) (hw : ∀ i, z.1 i≠0) :
    (fderiv ℝ powerMoments z).IsInvertible := by
  let T := fderiv ℝ powerMoments z
  have hi : Function.Injective T.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro h h0
    have ht (i : Fin (2*k)) : testJet z.2 z.1 h.1 h.2 (X^(i:ℕ))=0 := by
      have he := congrFun h0 i
      change fderiv ℝ powerMoments z h i = 0 at he
      rw [moments_derivative] at he
      exact (mul_eq_zero.mp he).resolve_left (div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity))
    obtain ⟨ha,hb⟩ := kernel_confluent hk z.2 z.1 h.1 h.2 hy hw ht
    exact Prod.ext ha hb
  have hdim : Module.finrank ℝ (NodeParams k) = Module.finrank ℝ (JetSpace k) := by
    simp [NodeParams,JetSpace,Module.finrank_prod,two_mul]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  exact ⟨(LinearEquiv.ofBijective T.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

end ResetSpan.Quadrature
