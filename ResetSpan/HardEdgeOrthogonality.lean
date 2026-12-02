import ResetSpan.LaguerreRecurrence
import ResetSpan.GaussPack
import Mathlib.Algebra.Group.ForwardDiff

/-! Laguerre orthogonality against the gamma moment functional. -/

noncomputable section

open Finset Polynomial Set MeasureTheory
open scoped fwdDiff

namespace ResetSpan.HardEdge

private theorem alternating_choose_choose {j n : ℕ} (hj : j < n) (a : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℝ)^k * (n.choose k : ℝ) * ((a + k).choose j : ℝ) = 0 := by
  let f : ℕ → ℝ := fun t => (t.choose j : ℝ)
  have hdiff : (Δ_[1]^[n] f) a = 0 := by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, n = d + 1 + j := ⟨n - (j + 1), by omega⟩
    have hconst (l : ℕ) : Δ_[1]^[l] (fun _ : ℕ => (0 : ℝ)) = fun _ => 0 := by
      induction l with
      | zero => rfl
      | succ l ih =>
        rw [Function.iterate_succ_apply', ih, fwdDiff_const]
    rw [hd, Function.iterate_add_apply, show (Δ_[1]^[j] f) = (fun _ : ℕ => (1 : ℝ)) by
      simpa [f] using (fwdDiff_iter_choose (R := ℝ) 0 j),
      Function.iterate_succ_apply (f := Δ_[1]), fwdDiff_const, hconst]
  rw [fwdDiff_iter_eq_sum_shift] at hdiff
  have hf (k : ℕ) (hk : k ∈ range (n + 1)) :
      (-1 : ℝ)^k = (-1 : ℝ)^n * (-1 : ℝ)^(n-k) := by
    have hkn := Finset.mem_range.mp hk
    have he : n = k + (n-k) := by omega
    conv_rhs => lhs; rw [he, pow_add]
    rw [mul_assoc, ← mul_pow]
    norm_num
  calc
    _ = (-1 : ℝ)^n * ∑ k ∈ range (n + 1), ((-1 : ℤ) ^ (n-k) * n.choose k) • f (a + k • 1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [hf k hk]
      simp [f, zsmul_eq_mul, mul_assoc]
    _ = 0 := by rw [hdiff, mul_zero]

private theorem laguerre_monomial_coeff_moment {n j k : ℕ} :
    ((-1 : ℝ)^k * ((n+1).choose (k+1) : ℝ) / k.factorial) * ((1 + (k+j)).factorial : ℝ) =
      ((n : ℝ) + 1) * (j.factorial : ℝ) *
        ((-1 : ℝ)^k * (n.choose k : ℝ) * (((j+1)+k).choose j : ℝ)) := by
  have hb : ((n : ℝ) + 1) * (n.choose k : ℝ) =
      ((n+1).choose (k+1) : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have hf : (((j+1+k).choose j : ℕ) : ℝ) * (j.factorial : ℝ) * ((k+1).factorial : ℝ) =
      ((1+(k+j)).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := j+1+k) (k := j) (by omega)
    rw [show j+1+k-j = k+1 by omega] at h
    have he : (j+1+k).factorial = (1+(k+j)).factorial := by congr 1; omega
    exact_mod_cast h.trans he
  calc
    _ = (-1 : ℝ)^k * ((n+1).choose (k+1) : ℝ) *
        ((((j+1+k).choose j : ℕ) : ℝ) * (j.factorial : ℝ) * ((k:ℝ)+1)) := by
      rw [← hf, Nat.factorial_succ]
      push_cast
      have hne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
      field_simp
    _ = _ := by
      linear_combination - ((-1 : ℝ)^k * (j.factorial : ℝ) *
        (((j+1+k).choose j : ℕ) : ℝ)) * hb

/-- Parameter-one Laguerre polynomials are orthogonal to each lower monomial. -/
theorem gammaMoment_laguerrePolyOne_mul_X_pow {n j : ℕ} (hj : j < n) :
    Quadrature.gammaMoment 1 (laguerrePolyOne n * X^j) = 0 := by
  unfold laguerrePolyOne
  rw [Finset.sum_mul, map_sum]
  simp_rw [← monomial_one_right_eq_X_pow, monomial_mul_monomial, mul_one,
    Quadrature.gamma_monomial, laguerre_monomial_coeff_moment, ← Finset.mul_sum]
  rw [alternating_choose_choose hj, mul_zero]

/-- Orthogonality in the moment functional for the weight x exp(-x). -/
theorem gammaMoment_laguerrePolyOne_mul {n : ℕ} (Q : ℝ[X]) (hQ : Q.natDegree < n) :
    Quadrature.gammaMoment 1 (laguerrePolyOne n * Q) = 0 := by
  conv_lhs => enter [2, 2]; rw [Q.as_sum_range_C_mul_X_pow' hQ]
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [show laguerrePolyOne n * (C (Q.coeff j) * X ^ j) =
    Q.coeff j • (laguerrePolyOne n * X ^ j) by rw [smul_eq_C_mul]; ring,
    map_smul, gammaMoment_laguerrePolyOne_mul_X_pow (Finset.mem_range.mp hj), smul_zero]

private theorem gammaMoment_pos_of_nonneg (j : ℕ) {p : ℝ[X]} (hp : p ≠ 0)
    (hpos : ∀ x ∈ Set.Ioi 0, 0 ≤ p.eval x) : 0 < Quadrature.gammaMoment j p := by
  change 0 < ∫ x in Set.Ioi 0, Quadrature.gammaDensity j p x
  have hm : ∀ᵐ x ∂volume.restrict (Set.Ioi (0:ℝ)), 0 ≤ Quadrature.gammaDensity j p x := by
    filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with x hx
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (le_of_lt hx) _)) (hpos x hx)
  apply (setIntegral_pos_iff_support_of_nonneg_ae hm (Quadrature.gamma_integrable j p)).mpr
  have hcont : Continuous (Quadrature.gammaDensity j p) := by
    unfold Quadrature.gammaDensity
    exact ((Real.continuous_exp.comp continuous_id.neg).mul (continuous_id.pow _)).mul p.continuous
  apply (hcont.isOpen_support.inter isOpen_Ioi).measure_pos volume
  obtain ⟨z,hz,hn⟩ := (Ioi_infinite (0:ℝ)).exists_notMem_finset p.roots.toFinset
  have hne : p.eval z ≠ 0 := fun he => hn (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he))
  exact ⟨z, (mul_pos (mul_pos (Real.exp_pos _) (pow_pos hz _))
    (lt_of_le_of_ne (hpos z hz) hne.symm)).ne', hz⟩

private theorem nodal_sign_extends {p : ℝ[X]} {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo < hi)
    (hroot : ∀ x : ℝ, p.eval x = 0 → x < lo)
    (hsg : ∀ x ∈ Set.Ioo 0 hi, 0 ≤ p.eval x) :
    ∀ x ∈ Set.Ioi 0, 0 ≤ p.eval x := by
  intro x hx
  by_cases hxb : x < hi
  · exact hsg x ⟨hx, hxb⟩
  · by_contra! hn
    have hlox : lo ≤ x := hhi.le.trans (le_of_not_gt hxb)
    have hsgl : 0 ≤ p.eval lo := hsg lo ⟨hlo, hhi⟩
    obtain ⟨z, hz, hpz⟩ := intermediate_value_Icc' hlox p.continuous.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (p.eval x) (p.eval lo) from ⟨hn.le, hsgl⟩)
    exact (not_lt_of_ge hz.1) (hroot z hpz)

/-- A generalized Laguerre polynomial of parameter one has n distinct positive roots. -/
theorem exists_roots_laguerrePolyOne (n : ℕ) :
    ∃ s : Finset ℝ, s.card = n ∧ (∀ x ∈ s, 0 < x) ∧
      ∀ x : ℝ, x ∈ s ↔ IsRoot (laguerrePolyOne n) x := by
  classical
  let p := laguerrePolyOne n
  have hnd : p.natDegree = n := natDegree_laguerrePolyOne n
  have hp : p ≠ 0 := by
    intro he
    have he' := congrArg (fun f : ℝ[X] => f.coeff n) he
    change (laguerrePolyOne n).coeff n = (0 : ℝ[X]).coeff n at he'
    rw [coeff_laguerrePolyOne, Nat.choose_self, coeff_zero] at he'
    have hne : (-1 : ℝ)^n * (1 : ℝ) / (n.factorial : ℝ) ≠ 0 := by positivity
    exact hne (by simpa using he')
  obtain ⟨B, hB⟩ := (p.roots.toFinset.finite_toSet).bddAbove
  let lo : ℝ := max B 0 + 1
  let hi : ℝ := lo + 1
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hhi : lo < hi := lt_add_one lo
  have hroot (x : ℝ) (hx : p.eval x = 0) : x < lo := by
    apply (hB (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hx))).trans_lt
    exact (le_max_left B 0).trans_lt (lt_add_one _)
  obtain ⟨s, hm, hsg⟩ := Quadrature.sign_nodes p hp 0 hi
  have hsub : s ⊆ p.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hm x hx).2)
  have hle : s.card ≤ n := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (hnd ▸ p.card_roots'))
  have hcard : s.card = n := by
    apply le_antisymm hle
    by_contra! hlt
    have ho := gammaMoment_laguerrePolyOne_mul (Quadrature.nodes s)
      (by rwa [Quadrature.nodes_degree])
    let q := p * Quadrature.nodes s
    have hq : q ≠ 0 := mul_ne_zero hp (Quadrature.nodes_monic s).ne_zero
    have hqr (x : ℝ) (hx : q.eval x = 0) : x < lo := by
      rw [eval_mul, mul_eq_zero] at hx
      rcases hx with hx | hx
      · exact hroot x hx
      · have hm' : x ∈ s := by
          have hh := (mem_roots (Quadrature.nodes_monic s).ne_zero).mpr hx
          simpa only [Quadrature.nodes, roots_prod_X_sub_C, Finset.mem_val] using hh
        exact hroot x (hm x hm').2
    rcases hsg with h | h
    · exact (gammaMoment_pos_of_nonneg 1 hq (nodal_sign_extends hlo hhi hqr h)).ne' ho
    · have hneg := gammaMoment_pos_of_nonneg 1 (neg_ne_zero.mpr hq)
        (nodal_sign_extends hlo hhi
          (by simpa only [eval_neg, neg_eq_zero] using hqr)
          (by simpa only [eval_neg, neg_nonneg] using h))
      exact hneg.ne' (by rw [map_neg, ho, neg_zero])
  have hroots := roots_eq_of_natDegree_le_card_of_ne_zero
    (fun x hx => (hm x hx).2) (by rw [hcard, hnd]) hp
  refine ⟨s, hcard, fun x hx => (hm x hx).1.1, fun x => ?_⟩
  change x ∈ s ↔ p.IsRoot x
  rw [← mem_roots hp, hroots, Finset.mem_val]

/-- The unsigned Laguerre Gaussian rule integrates all polynomials of degree below 2n
with positive weights on the distinct positive roots of the classical polynomial. -/
theorem gammaMoment_one_gauss {n : ℕ} (hn : 0 < n) :
    ∃ (s : Finset ℝ) (w : ℝ → ℝ), s.card = n ∧
      (∀ x ∈ s, 0 < x ∧ 0 < w x) ∧
      (∀ x : ℝ, x ∈ s ↔ IsRoot (laguerrePolyOne n) x) ∧
      ∀ f : ℝ[X], f.natDegree < 2*n →
        Quadrature.gammaMoment 1 f = ∑ x ∈ s, w x * f.eval x := by
  classical
  obtain ⟨s, hs, hpos, hroot⟩ := exists_roots_laguerrePolyOne n
  let p := laguerrePolyOne n
  have hp : p ≠ 0 := by
    intro he
    have h := natDegree_laguerrePolyOne n
    change p.natDegree = n at h
    simp [he] at h
    omega
  have hroots : p.roots = s.val := roots_eq_of_natDegree_le_card_of_ne_zero
    (fun x hx => (hroot x).mp hx) (by dsimp [p]; rw [natDegree_laguerrePolyOne, hs]) hp
  have hfactor : C p.leadingCoeff * Quadrature.nodes s = p := by
    have hc : p.roots.card = p.natDegree := by
      rw [hroots]
      change s.card = (laguerrePolyOne n).natDegree
      rw [natDegree_laguerrePolyOne]
      exact hs
    have he := C_leadingCoeff_mul_prod_multiset_X_sub_C hc
    simpa only [hroots, Quadrature.nodes, Finset.prod_eq_multiset_prod] using he
  have horth (Q : ℝ[X]) (hQ : Q.natDegree < n) :
      Quadrature.gammaMoment 1 (Quadrature.nodes s * Q) = 0 := by
    have hz := gammaMoment_laguerrePolyOne_mul Q hQ
    change Quadrature.gammaMoment 1 (p * Q) = 0 at hz
    rw [← hfactor, mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (leadingCoeff_ne_zero.mpr hp)
  let L := Quadrature.gammaMoment 1
  let Q (z : ℝ) := Lagrange.basis s id z
  let w (z : ℝ) := L (Q z)
  have hinj : InjOn (id : ℝ → ℝ) s := Function.injective_id.injOn
  have hmonic := Quadrature.nodes_monic s
  have hdegree : (Quadrature.nodes s).natDegree = n := (Quadrature.nodes_degree s).trans hs
  have hzero (z : ℝ) (hz : z ∈ s) : (Quadrature.nodes s).eval z = 0 := by
    unfold Quadrature.nodes
    rw [eval_prod]
    exact Finset.prod_eq_zero hz (by simp)
  have hexact (f : ℝ[X]) (hf : f.natDegree < 2*n) : L f = ∑ z ∈ s, w z * f.eval z := by
    let r := f %ₘ Quadrature.nodes s
    let q := f /ₘ Quadrature.nodes s
    have hcomp : r + Quadrature.nodes s * q = f := modByMonic_add_div f (Quadrature.nodes s)
    have hq : q.natDegree < n := by
      dsimp [q]
      rw [natDegree_divByMonic f hmonic, hdegree]
      omega
    have hfr : L f = L r := by rw [← hcomp, map_add, horth q hq, add_zero]
    have hr : r.degree < s.card := by
      simpa only [← Quadrature.nodes_degree s, ← degree_eq_natDegree hmonic.ne_zero] using
        degree_modByMonic_lt f hmonic
    have heval (z : ℝ) (hz : z ∈ s) : r.eval z = f.eval z := by
      simpa only [eval_add, eval_mul, hzero z hz, zero_mul, add_zero] using congrArg (eval z) hcomp
    rw [hfr, Lagrange.eq_interpolate_of_eval_eq _ hinj hr heval, Lagrange.interpolate_apply, map_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [← smul_eq_C_mul, map_smul]
    change f.eval z * w z = w z * f.eval z
    exact mul_comm _ _
  refine ⟨s, w, hs, fun z hz => ⟨hpos z hz, ?_⟩, hroot, hexact⟩
  have hqn : Q z ≠ 0 := Lagrange.basis_ne_zero hinj hz
  have hd : (Q z).natDegree = n-1 := by simpa only [Q, hs] using Lagrange.natDegree_basis hinj hz
  have hd2 : ((Q z)^2).natDegree < 2*n := by rw [natDegree_pow, hd]; omega
  have hsq : 0 < L ((Q z)^2) := Quadrature.gamma_square_pos 1 (Q z) hqn
  rw [hexact _ hd2, Finset.sum_eq_single z] at hsq
  · simpa only [Q, eval_pow, show (Lagrange.basis s id z).eval z = 1 from
      Lagrange.eval_basis_self hinj hz, one_pow, mul_one] using hsq
  · intro v hv hne
    have hvv : (Q z).eval v = 0 := Lagrange.eval_basis_of_ne hne.symm hv
    simp [hvv]
  · exact fun h => (h hz).elim

theorem gammaMoment_succ_shift (j : ℕ) (p : ℝ[X]) :
    Quadrature.gammaMoment j (X * p) = Quadrature.gammaMoment (j + 1) p := by
  change (∫ x in Ioi 0, Quadrature.gammaDensity j (X * p) x) =
    ∫ x in Ioi 0, Quadrature.gammaDensity (j+1) p x
  simp only [Quadrature.gammaDensity, eval_mul, eval_X, pow_succ, mul_assoc]

/-- The unsigned gamma law with density proportional to `P² x exp(-x)` has mean and
variance both equal to the given Laguerre zero. The identities are unnormalized. -/
theorem laguerrePolyOne_mean_variance {n : ℕ} (hn : 0 < n) {ξ : ℝ}
    (hξ : IsRoot (laguerrePolyOne n) ξ) :
    ∃ P : ℝ[X], P ≠ 0 ∧ P.natDegree + 1 = n ∧
      Quadrature.gammaMoment 2 (P^2) = ξ * Quadrature.gammaMoment 1 (P^2) ∧
      Quadrature.gammaMoment 1 ((X - C ξ)^2 * P^2) = ξ * Quadrature.gammaMoment 1 (P^2) ∧
      Quadrature.gammaMoment 3 (P^2) = (ξ^2 + ξ) * Quadrature.gammaMoment 1 (P^2) := by
  let p := laguerrePolyOne n
  have hnd : p.natDegree = n := natDegree_laguerrePolyOne n
  obtain ⟨P, hfac⟩ := dvd_iff_isRoot.mpr hξ
  change p = (X - C ξ) * P at hfac
  have hp0 : p ≠ 0 := by
    intro hz
    simp [hz] at hnd
    omega
  have hP : P ≠ 0 := by
    intro hz
    exact hp0 (by simp [hfac, hz])
  have hd : P.natDegree + 1 = n := by
    rw [hfac, natDegree_mul (X_sub_C_ne_zero _) hP, natDegree_X_sub_C] at hnd
    exact (Nat.add_comm _ _).trans hnd
  have hPdeg : P.natDegree < n := by omega
  have ho : Quadrature.gammaMoment 1 (p * P) = 0 :=
    gammaMoment_laguerrePolyOne_mul P hPdeg
  have hm : Quadrature.gammaMoment 2 (P^2) = ξ * Quadrature.gammaMoment 1 (P^2) := by
    have he : X * P^2 = p * P + ξ • P^2 := by rw [hfac, smul_eq_C_mul]; ring
    rw [← Quadrature.gamma_shift, he, map_add, ho, zero_add, map_smul, smul_eq_mul]
  have hd' : (X * P.derivative).natDegree < n := by
    by_cases h0 : P.natDegree = 0
    · have hz : P.derivative = 0 := by rw [eq_C_of_natDegree_eq_zero h0, derivative_C]
      simpa [hz] using hn
    · have hder := natDegree_derivative_lt h0
      exact (natDegree_mul_le (p := (X : ℝ[X])) (q := P.derivative)).trans_lt
        (by rw [natDegree_X]; omega)
  have hmixed : Quadrature.gammaMoment 2 (p * P.derivative) = 0 := by
    rw [← Quadrature.gamma_shift, show X * (p * P.derivative) = p * (X * P.derivative) by ring]
    exact gammaMoment_laguerrePolyOne_mul _ hd'
  have hvar : Quadrature.gammaMoment 2 (p * P) = Quadrature.gammaMoment 1 (p^2) := by
    have he : X * (p * P) = p^2 + ξ • (p * P) := by rw [hfac, smul_eq_C_mul]; ring
    rw [← Quadrature.gamma_shift, he, map_add, map_smul, ho, smul_zero, add_zero]
  have hdprod : (p * P).derivative = P^2 + (2 : ℝ) • (p * P.derivative) := by
    rw [derivative_mul, smul_eq_C_mul, show p.derivative = P + (X-C ξ)*P.derivative by
      rw [hfac, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]]
    rw [hfac, show C (2 : ℝ) = (2 : ℝ[X]) from map_ofNat _ _]
    ring
  have hp := Quadrature.gamma_parts (p * P)
  rw [hdprod, map_add, map_smul, hmixed, smul_zero, add_zero, ho, mul_zero, sub_zero, hvar] at hp
  have hv : Quadrature.gammaMoment 1 ((X - C ξ)^2 * P^2) =
      ξ * Quadrature.gammaMoment 1 (P^2) := by
    rw [← mul_pow, ← hfac, ← hp, hm]
  refine ⟨P, hP, hd, hm, hv, ?_⟩
  have hex : X * (X * P^2) =
      (X - C ξ)^2 * P^2 + (2 * ξ) • (X * P^2) - ξ^2 • P^2 := by
    simp only [smul_eq_C_mul, map_mul, map_ofNat, map_pow]
    ring
  rw [← gammaMoment_succ_shift 2, ← gammaMoment_succ_shift 1, hex, map_sub, map_add,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, Quadrature.gamma_shift, hm, hv]
  ring

end ResetSpan.HardEdge
