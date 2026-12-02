import ResetSpan.SpanContactsNewton
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic

noncomputable section
open Polynomial Finset Filter
open scoped Topology
namespace ResetSpan.Newton

/-- The offsets used for an equally spaced cluster whose center is fixed. -/
def centeredOffset {k : ℕ} (i : Fin k) : ℝ := (i.val:ℝ)-((k:ℝ)-1)/2

theorem centeredOffset_rev {k : ℕ} (i : Fin k) :
    centeredOffset i.rev = -centeredOffset i := by
  have hi : i.val+1≤k := by omega
  unfold centeredOffset
  rw [Fin.val_rev,Nat.cast_sub (by omega)]
  push_cast
  ring

theorem centeredOffset_sum (k : ℕ) : ∑ i : Fin k, centeredOffset i = 0 := by
  have h := (Equiv.sum_comp (Fin.revPerm : Fin k ≃ Fin k) centeredOffset)
  simp only [Fin.revPerm_apply,centeredOffset_rev,Finset.sum_neg_distrib] at h
  linarith

theorem centeredOffset_square_pos {k : ℕ} (hk : 2≤k) :
    0 < ∑ i : Fin k, (centeredOffset i)^2 := by
  let i : Fin k := ⟨0, by omega⟩
  have hii : centeredOffset i ≠ 0 := by
    have h : (2:ℝ)≤k := by exact_mod_cast hk
    dsimp [centeredOffset,i]
    linarith
  exact (sq_pos_of_ne_zero hii).trans_le
    (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (centeredOffset j))
      (Finset.mem_univ i))

/-- A signed absolute splitting parameter keeps the midpoint fixed while using
the usual positive-spacing Newton operator based at the left endpoint. -/
theorem centeredCluster_contacts {ι : Type*} [Fintype ι] {k : ℕ} (C q δ : ℝ)
    (p a : ι → ℝ) (ha : ∀ i, 0<a i)
    (hbase : 0 < q-((k:ℝ)-1)/2*δ)
    (h : clusterResidual k C (δ/(q-((k:ℝ)-1)/2*δ), q-((k:ℝ)-1)/2*δ, p, a)=0)
    (j : Fin k) :
    contact p a C (q+δ*centeredOffset j)=0 ∧
      jet p a C 1 (q+δ*centeredOffset j)=0 := by
  let b := q-((k:ℝ)-1)/2*δ
  have hb : 0<b := hbase
  have hq' : b*(1+(j.val:ℝ)*(δ/b)) = q+δ*centeredOffset j := by
    rw [mul_add,mul_one,←mul_assoc,mul_comm b (j.val:ℝ),mul_assoc,mul_div_cancel₀ δ hb.ne']
    dsimp [b,centeredOffset]
    ring
  have ht := clusterResidual_implies_contacts j.isLt (δ/b) C b p a ha hb h
  dsimp only at ht
  rwa [hq'] at ht

/-- Viewing the double-root product as a polynomial in the splitting parameter. -/
def splitPoly {ι : Type*} (s : Finset ι) (d : ι → ℝ) (x : ℝ) : ℝ[X] :=
  ∏ i ∈ s, (C x-C (d i)*X)^2

private theorem mul_coeff_two (P Q : ℝ[X]) :
    (P*Q).coeff 2=P.coeff 0*Q.coeff 2+P.coeff 1*Q.coeff 1+P.coeff 2*Q.coeff 0 := by
  rw [coeff_mul,Nat.antidiagonal_eq_map]
  norm_num [sum_range_succ,Function.Embedding.coeFn_mk]
  rfl

private theorem linear_square_coeffs (x d : ℝ) :
    let P := (C x-C d*X)^2
    P.coeff 0=x^2 ∧ P.coeff 1= -2*x*d ∧ P.coeff 2=d^2 := by
  have e : (C x-C d*X)^2 = C (x^2)+C (-2*x*d)*X+C (d^2)*X^2 := by
    simp only [map_mul,map_pow,map_neg,map_ofNat]
    ring
  dsimp only
  rw [e]
  norm_num only [coeff_add,coeff_C,coeff_C_mul,coeff_X_pow,coeff_X,ite_true,ite_false,
    mul_one,mul_zero,zero_add,add_zero,Nat.reduceEqDiff]
  trivial

private theorem splitPoly_low_coeff {ι : Type*} (s : Finset ι) (d : ι → ℝ) (x : ℝ) :
    let P := splitPoly s d x
    let S := ∑ i ∈ s,d i
    let T := ∑ i ∈ s,(d i)^2
    P.coeff 0=x^(2*s.card) ∧
      P.coeff 1=(-2*S)*x^(2*s.card-1) ∧
      P.coeff 2=(2*S^2-T)*x^(2*s.card-2) := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num [splitPoly,coeff_one]
  | @insert a s ha ih =>
    dsimp only at ih ⊢
    obtain ⟨h0,h1,h2⟩ := ih
    obtain ⟨ha0,ha1,ha2⟩ := linear_square_coeffs x (d a)
    simp only [splitPoly,prod_insert ha,sum_insert ha,card_insert_of_notMem ha]
    change ((C x-C (d a)*X)^2*splitPoly s d x).coeff 0=_ ∧
      ((C x-C (d a)*X)^2*splitPoly s d x).coeff 1=_ ∧
      ((C x-C (d a)*X)^2*splitPoly s d x).coeff 2=_
    rw [mul_coeff_zero,mul_coeff_one,mul_coeff_two,ha0,ha1,ha2,h0,h1,h2]
    by_cases hs : s.card=0
    · have he := Finset.card_eq_zero.mp hs
      subst s
      simp only [Finset.card_empty,Finset.sum_empty,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub]
      constructor
      · ring
      constructor <;> ring
    · have h0pow : 2*(s.card+1)=2+2*s.card := by omega
      have h1pow : 2*(s.card+1)-1=1+2*s.card := by omega
      have h2pow : 2*(s.card+1)-2=2*s.card := by omega
      have hh1 : x^2*x^(2*s.card-1) = x*x^(2*s.card) := by
        rw [←pow_add,←pow_succ']
        congr 1
        omega
      have hh2 : x^2*x^(2*s.card-2) = x^(2*s.card) := by
        rw [←pow_add]
        congr 1
        omega
      have hh3 : x*x^(2*s.card-1) = x^(2*s.card) := by
        rw [←pow_succ']
        congr 1
        omega
      constructor
      · rw [h0pow,pow_add]
      constructor
      · rw [h1pow,pow_add,pow_one]
        linear_combination (-2*∑ i∈s,d i)*hh1
      · rw [h2pow]
        linear_combination (2*(∑ i∈s,d i)^2-∑ i∈s,(d i)^2)*hh2+
          (4*d a*(∑ i∈s,d i))*hh3

/-- The second coefficient of the double-root polynomial is negative after
centering, and its first coefficient vanishes. -/
theorem centered_split_coefficients {k : ℕ} (x : ℝ) :
    let P := splitPoly univ (@centeredOffset k) x
    P.coeff 0=x^(2*k) ∧ P.coeff 1=0 ∧
      P.coeff 2= -(∑ i : Fin k,(centeredOffset i)^2)*x^(2*k-2) := by
  have h := splitPoly_low_coeff (univ : Finset (Fin k)) centeredOffset x
  dsimp only at h ⊢
  simpa [centeredOffset_sum] using h


theorem poly_eval_jet (P : ℝ[X]) (n : ℕ) :
    iteratedDeriv n P.eval 0 = (n.factorial:ℝ)*P.coeff n := by
  have h (j : ℕ) : iteratedDeriv j P.eval = (derivative^[j] P).eval := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
      funext x
      exact ((derivative^[j] P).hasDerivAt x).deriv
  rw [h]
  change (derivative^[n] P).eval 0 = _
  rw [←coeff_zero_eq_eval_zero,coeff_iterate_derivative,zero_add,Nat.descFactorial_self,nsmul_eq_mul]

theorem power_jet {n r : ℕ} (hn : n≤r) (f : ℝ → ℝ) (hf : ContDiffAt ℝ n f 0) :
    iteratedDeriv n (fun x => x^r*f x) 0 = if n=r then (n.factorial:ℝ)*f 0 else 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hf]
  simp_rw [iteratedDeriv_fun_pow_zero]
  split_ifs with he
  · subst r
    rw [Finset.sum_eq_single_of_mem n (by simp)]
    · simp
    · intro i _ hi
      simp [hi]
  · apply Finset.sum_eq_zero
    intro i hi
    have hne : i≠r := fun hir => by simp only [Finset.mem_range] at hi; omega
    simp [hne]

/-- The cross-jet left by orthogonally centered double roots. The only local
input about the remainder is smoothness in the two variables differentiated. -/
theorem centered_split_second_jet {k : ℕ} (hk : 2≤k) (F H : ℝ → ℝ → ℝ)
    (factor : ∀ᶠ x : ℝ in 𝓝 0, ∀ᶠ δ : ℝ in 𝓝 0,
      F δ x = (∏ i : Fin k,(x-δ*centeredOffset i)^2)*H δ x)
    (smooth : ∀ᶠ x : ℝ in 𝓝 0, ContDiffAt ℝ 2 (fun δ => H δ x) 0)
    (h0 : ContDiffAt ℝ (2*k-2:ℕ) (H 0) 0)
    (h2 : ContDiffAt ℝ (2*k-2:ℕ) (fun x => iteratedDeriv 2 (fun δ => H δ x) 0) 0) :
    ∀ n≤2*k-2,
      iteratedDeriv n (fun x => (iteratedDeriv 2 (fun δ => F δ x) 0)/2) 0 =
      if n=2*k-2 then (n.factorial:ℝ)* (-(∑ i : Fin k,(centeredOffset i)^2)*H 0 0) else 0 := by
  intro n hn
  let s := ∑ i : Fin k,(centeredOffset i)^2
  let J (x : ℝ) := iteratedDeriv 2 (fun δ => H δ x) 0 / 2
  have hEq : (fun x => (iteratedDeriv 2 (fun δ => F δ x) 0)/2) =ᶠ[𝓝 0]
      (fun x => -s*(x^(2*k-2)*H 0 x)+x^(2*k)*J x) := by
    filter_upwards [factor,smooth] with x hx hs
    let P := splitPoly (Finset.univ : Finset (Fin k)) centeredOffset x
    have hp (δ : ℝ) : P.eval δ = ∏ i : Fin k, (x-δ*centeredOffset i)^2 := by
      simp [P,splitPoly,eval_prod,mul_comm δ]
    have hEvt : (fun δ => F δ x) =ᶠ[𝓝 0] (fun δ => P.eval δ*H δ x) := hx.mono fun δ h => by
      change F δ x = P.eval δ*H δ x
      rw [hp]
      exact h
    have hPs : ContDiffAt ℝ 2 (fun δ => P.eval δ) 0 := by simp_rw [hp]; fun_prop
    rw [hEvt.iteratedDeriv_eq 2,iteratedDeriv_fun_mul hPs hs]
    have hP := centered_split_coefficients (k:=k) x
    change P.coeff 0=x^(2*k) ∧ P.coeff 1=0 ∧ P.coeff 2= -s*x^(2*k-2) at hP
    norm_num [Finset.sum_range_succ,poly_eval_jet,hP.1,hP.2.1,hP.2.2,
      ←coeff_zero_eq_eval_zero,iteratedDeriv_zero,J]
    ring
  rw [hEq.iteratedDeriv_eq n]
  have hA : ContDiffAt ℝ n (fun x : ℝ => -s*(x^(2*k-2)*H 0 x)) 0 := by
    have h0' : ContDiffAt ℝ n (H 0) 0 := h0.of_le (by exact_mod_cast hn)
    fun_prop
  have hJ : ContDiffAt ℝ n J 0 :=
    (h2.of_le (by exact_mod_cast hn)).div_const 2
  have hB : ContDiffAt ℝ n (fun x : ℝ => x^(2*k)*J x) 0 := by fun_prop
  rw [iteratedDeriv_fun_add hA hB,iteratedDeriv_const_mul_field,
    power_jet hn _ (h0.of_le (by exact_mod_cast hn)),
    power_jet (by omega : n≤2*k) _ hJ]
  simp only [ite_eq_right (by omega : n≠2*k),add_zero]
  split_ifs <;> ring

/-- In the last retained slow row a negative leading contact coefficient
produces a strictly positive second-order split term. -/
theorem centered_split_second_jet_pos {k : ℕ} (hk : 2≤k) (F H : ℝ → ℝ → ℝ)
    (factor : ∀ᶠ x : ℝ in 𝓝 0, ∀ᶠ δ : ℝ in 𝓝 0,
      F δ x = (∏ i : Fin k,(x-δ*centeredOffset i)^2)*H δ x)
    (smooth : ∀ᶠ x : ℝ in 𝓝 0, ContDiffAt ℝ 2 (fun δ => H δ x) 0)
    (h0 : ContDiffAt ℝ (2*k-2:ℕ) (H 0) 0)
    (h2 : ContDiffAt ℝ (2*k-2:ℕ) (fun x => iteratedDeriv 2 (fun δ => H δ x) 0) 0)
    (hneg : H 0 0<0) :
    0 < iteratedDeriv (2*k-2) (fun x => iteratedDeriv 2 (fun δ => F δ x) 0/2) 0 := by
  rw [centered_split_second_jet hk F H factor smooth h0 h2 _ le_rfl,ite_eq_left rfl]
  exact mul_pos (by positivity)
    (mul_pos_of_neg_of_neg (neg_lt_zero.mpr (centeredOffset_square_pos hk)) hneg)

end ResetSpan.Newton
