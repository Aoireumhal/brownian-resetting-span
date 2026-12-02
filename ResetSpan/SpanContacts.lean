import ResetSpan.Model
import ResetSpan.RationalJet
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Signed moments forced by a repeated Brownian resetting contact. -/

noncomputable section
open Polynomial Set
namespace ResetSpan
open Quadrature

variable {ι : Type*} [Fintype ι]

private theorem laplace_smooth (p a : ι → ℝ) : ContDiff ℝ ⊤ (laplace p a) := by
  unfold laplace
  fun_prop

private theorem contact_smooth (p a : ι → ℝ) (C : ℝ) :
    ContDiff ℝ ⊤ (contact p a C) := by
  unfold contact
  exact (by fun_prop : ContDiff ℝ ⊤ (fun q : ℝ => 1+C*q^2)).mul
    (laplace_smooth p a) |>.sub contDiff_const

private theorem laplace_iterated (p a : ι → ℝ) (n : ℕ) :
    iteratedDeriv n (laplace p a) =
      fun q => ∑ i, p i*(-a i)^n*Real.exp (-a i*q) := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; simp only [pow_zero, mul_one]; rfl
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext q
      apply HasDerivAt.deriv
      apply HasDerivAt.fun_sum
      intro i _
      convert (((hasDerivAt_id q).const_mul (-a i)).exp).const_mul
        (p i*(-a i)^n) using 1 <;> simp [pow_succ, mul_assoc, mul_left_comm, mul_comm]

private theorem one_add_quadratic_pos {u : ℝ} (hu : 0<u) (s : ℝ) :
    0<1+u*s^2 := by positivity

private theorem rational_smooth {u : ℝ} (hu : 0<u) :
    ContDiff ℝ ⊤ (fun s : ℝ => (1+u*s^2)⁻¹) :=
  (by fun_prop : ContDiff ℝ ⊤ (fun s : ℝ => 1+u*s^2)).inv
    (fun s => (one_add_quadratic_pos hu s).ne')

/-- The rescaled inverse square root is the frequency of the signed sine moment. -/
def contactFrequency (u : ℝ) : ℝ := (Real.sqrt u)⁻¹

theorem contactFrequency_pos {u : ℝ} (hu : 0<u) :
    0<contactFrequency u := inv_pos.mpr (Real.sqrt_pos.2 hu)

private theorem contactFrequency_sq {u : ℝ} (hu : 0<u) :
    contactFrequency u ^ 2 = u⁻¹ := by
  rw [contactFrequency, inv_pow, Real.sq_sqrt hu.le]

/-- The moment functional at contact coordinate 1, with the same normalization
as the physical expression `laplace p a 1`. -/
def contactMoment {u : ℝ} (hu : 0<u) : ℝ[X] →ₗ[ℝ] ℝ :=
  u⁻¹ • moment (C:=1) le_rfl (contactFrequency_pos hu) 0 0

theorem contactMoment_integral {u : ℝ} (hu : 0<u) (P : ℝ[X]) :
    contactMoment hu P =
      u⁻¹ * ∫ x in Ioi (0:ℝ), waveDensity 1 (contactFrequency u) P x := by
  change u⁻¹ * ((∫ x in Ioi (0:ℝ), waveDensity 1 (contactFrequency u) P x) -
    0 * 0^2 * Real.exp (-0) * P.eval 0) = _
  simp

private theorem rational_iterated {u : ℝ} (hu : 0<u) (n : ℕ) :
    iteratedDeriv n (fun s : ℝ => (1+u*s^2)⁻¹) 1 =
      (-1:ℝ)^n*contactMoment hu (X^n) := by
  have he : (fun s : ℝ => (1+u*s^2)⁻¹) =
      fun s => u⁻¹ * fastTarget 1 (contactFrequency u) 0 0 s := by
    funext s
    simp only [fastTarget, one_mul, zero_mul, sub_zero, contactFrequency_sq hu]
    rw [div_eq_mul_inv, one_mul, ← mul_inv]
    congr 1
    field_simp
    ring_nf
  rw [he]
  change iteratedDeriv n (fun s => u⁻¹ • fastTarget 1 (contactFrequency u) 0 0 s) 1 = _
  rw [iteratedDeriv_fun_const_smul_field, target_at_one le_rfl (contactFrequency_pos hu)]
  change u⁻¹ * ((-1:ℝ)^n * moment le_rfl (contactFrequency_pos hu) 0 0 (X^n)) =
    (-1:ℝ)^n * (u⁻¹ * moment le_rfl (contactFrequency_pos hu) 0 0 (X^n))
  ring_nf

private theorem atomMoment_eq_linear (p a : ι → ℝ) :
    ∃ L : ℝ[X] →ₗ[ℝ] ℝ, ∀ P, L P = ∑ i, (p i*Real.exp (-a i))*P.eval (a i) := by
  let L : ℝ[X] →ₗ[ℝ] ℝ := {
    toFun := fun P => ∑ i, (p i*Real.exp (-a i))*P.eval (a i)
    map_add' := ?_
    map_smul' := ?_ }
  exact ⟨L, fun _ => rfl⟩
  · intro P Q
    simp [mul_add, Finset.sum_add_distrib]
  · intro r P
    simp only [smul_eq_C_mul, eval_mul, eval_C, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring_nf

private theorem contact_monomials_at_one (p a : ι → ℝ) {u : ℝ} (hu : 0<u) {d : ℕ}
    (h : ∀ j<d, iteratedDeriv j (contact p a u) 1 = 0) (n : ℕ) (hn : n<d) :
    contactMoment hu (X^n) = ∑ i, (p i*Real.exp (-a i))*(a i)^n := by
  let R := fun s : ℝ => (1+u*s^2)⁻¹
  have hm : (fun s => laplace p a s - R s) = contact p a u * R := by
    funext s
    simp only [contact, Pi.mul_apply, R]
    field_simp [(one_add_quadratic_pos hu s).ne']
  have hh := iteratedDeriv_fun_sub (x:=1) (n:=n) ((laplace_smooth p a).of_le (by simp)).contDiffAt
    ((rational_smooth hu).of_le (by simp)).contDiffAt
  rw [hm, iteratedDeriv_mul ((contact_smooth p a u).of_le (by simp)).contDiffAt
    ((rational_smooth hu).of_le (by simp)).contDiffAt] at hh
  have hz : iteratedDeriv n (laplace p a) 1 - iteratedDeriv n R 1 = 0 := by
    rw [← hh]
    apply Finset.sum_eq_zero
    intro j hj
    rw [h j (by simp at hj; omega)]
    simp
  have he := sub_eq_zero.mp hz
  change iteratedDeriv n (laplace p a) 1 = iteratedDeriv n (fun s : ℝ => (1+u*s^2)⁻¹) 1 at he
  rw [laplace_iterated, rational_iterated hu] at he
  simp only [mul_one] at he
  have term (i : ι) : p i*(-a i)^n*Real.exp (-a i) =
      (-1:ℝ)^n*((p i*Real.exp (-a i))*a i^n) := by
    conv_lhs => rw [← neg_one_mul (a i), mul_pow]
    ring_nf
  simp_rw [term, ← Finset.mul_sum] at he
  exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0)) he).symm

/-- All polynomial moments below the contact order coincide. -/
theorem contact_moments_at_one (p a : ι → ℝ) {u : ℝ} (hu : 0<u) {d : ℕ}
    (h : ∀ j<d, iteratedDeriv j (contact p a u) 1 = 0)
    (P : ℝ[X]) (hP : P.natDegree<d) :
    contactMoment hu P = ∑ i, (p i*Real.exp (-a i))*P.eval (a i) := by
  obtain ⟨L, hL⟩ := atomMoment_eq_linear p a
  rw [← hL P, ← ofFn_comp_toFn_eq_id_of_natDegree_lt hP, ofFn_eq_sum_monomial, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, map_smul, hL]
  congr 1
  simpa only [eval_pow, eval_X] using contact_monomials_at_one p a hu h i.val i.isLt

/-- A physical contact at an arbitrary positive frequency produces the same
moment identities after scaling all distances by that frequency. -/
theorem contact_moments (p a : ι → ℝ) {C q : ℝ} (hC : 0<C) (hq : 0<q) {d : ℕ}
    (h : ∀ j<d, iteratedDeriv j (contact p a C) q = 0)
    (P : ℝ[X]) (hP : P.natDegree<d) :
    contactMoment (show 0<C*q^2 by positivity) P =
      ∑ i, (p i*Real.exp (-(q*a i)))*P.eval (q*a i) := by
  apply contact_moments_at_one p (fun i => q*a i) _ _ P hP
  intro j hj
  have he : contact p (fun i => q*a i) (C*q^2) = fun x => contact p a C (q*x) := by
    funext x
    simp only [contact, laplace]
    rw [show C*q^2*x^2 = C*(q*x)^2 by ring_nf]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [show -(q*a i)*x = -a i*(q*x) by ring_nf]
  rw [he, iteratedDeriv_comp_const_mul ((contact_smooth p a C).of_le (by simp))]
  simp only [mul_one, h j hj, mul_zero]

private theorem exists_nonzero_eval (a : ι → ℝ) (ha : Function.Injective a)
    (P : ℝ[X]) (hP : P ≠ 0) (hdeg : P.natDegree < Fintype.card ι) :
    ∃ i, P.eval (a i) ≠ 0 := by
  classical
  by_contra! h
  have hs : Finset.univ.image a ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hP).mpr (h i))
  have hc := (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le _).trans P.card_roots')
  rw [Finset.card_image_of_injective _ ha, Finset.card_univ] at hc
  omega

/-- Each signed Rayleigh quotient below twice the contact multiplicity belongs
to the convex hull of the scaled reset sites. -/
theorem contact_rayleigh_bounds (p a : ι → ℝ) (hp : ∀ i, 0 < p i)
    (ha : Function.Injective a) {C q : ℝ} (hC : 0<C) (hq : 0<q) {k : ℕ}
    (hk : k ≤ Fintype.card ι)
    (h : ∀ j<2*k, iteratedDeriv j (contact p a C) q = 0)
    {l b : ℝ} (hl : ∀ i, l ≤ a i) (hb : ∀ i, a i ≤ b)
    (P : ℝ[X]) (hP : P ≠ 0) (hd : P.natDegree < k) :
    let M := contactMoment (show 0<C*q^2 by positivity)
    0 < M (P^2) ∧ q*l ≤ M (X*P^2) / M (P^2) ∧ M (X*P^2) / M (P^2) ≤ q*b := by
  let M := contactMoment (show 0<C*q^2 by positivity)
  let W (i : ι) := (p i*Real.exp (-(q*a i)))*(P.eval (q*a i))^2
  have hW (i : ι) : 0 ≤ W i := by dsimp [W]; positivity [hp i]
  have h1 : (P^2).natDegree < 2*k := by rw [natDegree_pow]; omega
  have h2 : (X*P^2).natDegree < 2*k := by
    have he := natDegree_mul_le (p := (X : ℝ[X])) (q := P^2)
    rw [natDegree_X, natDegree_pow] at he
    omega
  have eq1 : M (P^2) = ∑ i, W i := by
    simpa only [eval_pow, W] using contact_moments p a hC hq h (P^2) h1
  have eq2 : M (X*P^2) = ∑ i, (q*a i)*W i := by
    rw [contact_moments p a hC hq h (X*P^2) h2]
    simp only [eval_mul, eval_X, eval_pow, W]
    apply Finset.sum_congr rfl
    intro i _
    ring_nf
  obtain ⟨i, hi⟩ := exists_nonzero_eval (fun i => q*a i)
    (fun _ _ he => ha (mul_left_cancel₀ hq.ne' he)) P hP (hd.trans_le hk)
  have hi' : 0<W i := mul_pos (mul_pos (hp i) (Real.exp_pos _))
    (sq_pos_of_ne_zero hi)
  have hpos : 0 < M (P^2) := by
    rw [eq1]
    exact hi'.trans_le (Finset.single_le_sum (fun j _ => hW j) (Finset.mem_univ i))
  refine ⟨hpos, (le_div_iff₀ hpos).mpr ?_, (div_le_iff₀ hpos).mpr ?_⟩
  · rw [eq1, eq2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hl i) hq.le) (hW i)
  · rw [eq1, eq2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb i) hq.le) (hW i)

end ResetSpan
