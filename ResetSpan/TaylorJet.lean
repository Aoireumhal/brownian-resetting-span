import ResetSpan.Newton
import ResetSpan.RationalJet
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
noncomputable section
open Polynomial Set
namespace ResetSpan.Newton

def taylorVec (n : ℕ) (f : ℝ → ℝ) : V n :=
  fun i => iteratedDeriv i.val f 1 / i.val.factorial

private theorem times_id_jet (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) :
    ∀ (n : ℕ) (x : ℝ), iteratedDeriv (n+1) (fun s => s*f s) x =
       x*iteratedDeriv (n+1) f x + (n+1:ℕ)*iteratedDeriv n f x := by
  have derivs (r : ℕ) (x : ℝ) : HasDerivAt (iteratedDeriv r f) (iteratedDeriv (r+1) f x) x := by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv r (by simp) x).hasDerivAt
  intro n
  induction n with
  | zero =>
    intro x
    simpa [iteratedDeriv_one,add_comm,Pi.mul_def,id_def] using ((hasDerivAt_id x).mul (hf.differentiable (by decide) x).hasDerivAt).deriv
  | succ n ih =>
    intro x
    rw [iteratedDeriv_succ,show iteratedDeriv (n+1) (fun s => s*f s)=_ from funext ih]
    have h := (((hasDerivAt_id x).mul (derivs (n+1) x)).add ((derivs n x).const_mul ((n+1:ℕ):ℝ))).deriv
    convert h using 1
    · rfl
    · simp only [id_eq]
      push_cast
      ring

theorem jet_mul_id (n : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) :
    taylorVec n (fun s => s*f s) = (1+shift n : End n) (taylorVec n f) := by
  funext i
  obtain ⟨r,hr⟩ := i
  cases r with
  | zero => simp [taylorVec,shift_coord_zero]
  | succ r =>
    change iteratedDeriv (r+1) (fun s => s*f s) 1 / (r+1).factorial =
      iteratedDeriv (r+1) f 1 / (r+1).factorial + shift n (taylorVec n f) ⟨r+1,hr⟩
    rw [shift_coord_succ hr,times_id_jet f hf,one_mul,Nat.factorial_succ]
    simp only [taylorVec,Nat.cast_mul]
    have h0 : (r.factorial:ℝ) ≠ 0 := by positivity
    have h1 : ((r+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp
    <;> ring

theorem jet_add (n : ℕ) (f g : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    taylorVec n (fun x => f x + g x)= taylorVec n f+taylorVec n g := by
  funext i
  simp [taylorVec,iteratedDeriv_fun_add (hf.of_le le_top).contDiffAt (hg.of_le le_top).contDiffAt,add_div]

theorem jet_smul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    taylorVec n (fun x => c*f x)=c • taylorVec n f := by
  funext i
  simp [taylorVec,iteratedDeriv_fun_const_smul_field,← smul_eq_mul]
  change c * _ / _ = c * (_ / _)
  ring

theorem jet_const_one (n : ℕ) : taylorVec n (fun _ => 1)=unitVec n 0 := by
  funext i
  rcases i with ⟨r,hr⟩
  cases r <;> simp [taylorVec,unitVec,iteratedDeriv_const]

def multiplier (n : ℕ) (b C : ℝ) (B : End n) : End n :=
  (b^2)⁻¹ • 1 + C • (1+B)^2

theorem jet_denominator (n : ℕ) (b C : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) :
    taylorVec n (fun s => ((b^2)⁻¹ + C*s^2)*f s) =
      multiplier n b C (shift n) (taylorVec n f) := by
  have h : (fun s => ((b^2)⁻¹+C*s^2)*f s) =
      fun s => (b^2)⁻¹*f s + C*(s*(s*f s)) := by funext s; ring
  rw [h,jet_add n _ _ (by fun_prop) (by fun_prop),jet_smul,jet_smul,jet_mul_id n _ (by fun_prop),jet_mul_id n f hf]
  simp [multiplier,pow_two]

theorem multiplier_invertible (n : ℕ) (b C : ℝ) (hc : 0<C) :
    (multiplier n b C (shift n)).IsInvertible := by
  let T := multiplier n b C (shift n)
  have co (v : V n) (i : Fin n) : T v i =
      ((b^2)⁻¹+C)*v i + C*(2*shift n v i+shift n (shift n v) i) := by
    simp [T,multiplier,pow_two,map_add]
    ring
  have hi : Function.Injective T.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v h0
    have he (i : Fin n) : ((b^2)⁻¹+C)*v i + C*(2*shift n v i+shift n (shift n v) i)=0 :=
      (co v i).symm.trans (congrFun h0 i)
    have hn : (b^2)⁻¹+C≠0 := (add_pos_of_nonneg_of_pos (inv_nonneg.mpr (sq_nonneg b)) hc).ne'
    have hs (r : ℕ) (hr : r<n) : v ⟨r,hr⟩ = 0 ∧ shift n v ⟨r,hr⟩=0 := by
      induction r with
      | zero =>
        have eq := he ⟨0,hr⟩
        simp only [shift_coord_zero, mul_zero,zero_add,add_zero] at eq
        exact ⟨(mul_eq_zero.mp eq).resolve_left hn,shift_coord_zero hr v⟩
      | succ r ih =>
        obtain ⟨a,d⟩ := ih (by omega)
        have e := shift_coord_succ hr v
        rw [a] at e
        have eq := he ⟨r+1,hr⟩
        rw [e,shift_coord_succ hr,d] at eq
        simp only [mul_zero,zero_add,add_zero] at eq
        exact ⟨(mul_eq_zero.mp eq).resolve_left hn,e⟩
    funext i
    exact (hs i.val i.isLt).1
  exact ⟨(LinearEquiv.ofBijective T.toLinearMap ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv,rfl⟩

end ResetSpan.Newton
