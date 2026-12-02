import ResetSpan.GaussRule
import Mathlib.Algebra.Polynomial.Derivative
noncomputable section
open Polynomial
namespace ResetSpan.Quadrature

private theorem expand_sq (L : ℝ[X] →ₗ[ℝ] ℝ) (u v : ℝ[X]) (c : ℝ) :
    L ((u+c • v)^2) = L (u^2)+2*c*L (u*v)+c^2*L (v^2) := by
  have he : (u+c • v)^2 = u^2+(2*c) • (u*v)+c^2 • (v^2) := by
    simp only [smul_eq_C_mul,map_mul,map_ofNat,map_pow]
    ring
  rw [he,map_add,map_add,map_smul,map_smul]
  rfl

/-- Two adjacent Laguerre weights satisfy this identity by integration by parts.
Its finite-dimensional consequence loses only the factor k/2. -/
theorem adjacent_weight_bound (A B : ℝ[X] →ₗ[ℝ] ℝ)
    (hA : ∀ f : ℝ[X], 0≤A (f^2)) (hB : ∀ f : ℝ[X], f≠0 → 0<B (f^2))
    (parts : ∀ f : ℝ[X], B (derivative f)=B f-2*A f) :
    ∀ (k : ℕ) (f : ℝ[X]), f.natDegree<k → 2*A (f^2) ≤ (k:ℝ)*B (f^2) := by
  intro k
  induction k with
  | zero => exact fun _ hn => (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    intro f hf
    by_cases hn : n=0
    · subst n
      have he := eq_C_of_natDegree_eq_zero (by omega : f.natDegree=0)
      rw [he]
      have hh := parts (C (f.coeff 0)^2)
      rw [← map_pow,derivative_C,map_zero] at hh
      rw [map_pow] at hh
      norm_num
      linarith
    have hnpos : 0<n := Nat.pos_of_ne_zero hn
    obtain ⟨e,hm,hd,ho⟩ := exists_monic_orthogonal B hnpos
      (fun q hq _ => by simpa only [pow_two] using hB q hq)
    let r := f %ₘ e
    let q := f /ₘ e
    have dh : q.natDegree=0 := by dsimp [q]; rw [natDegree_divByMonic _ hm,hd]; omega
    let c := q.coeff 0
    let t := c • e
    have he : r+t=f := by
      have hh := modByMonic_add_div f e
      change r+e*q=f at hh
      rw [eq_C_of_natDegree_eq_zero dh] at hh
      simpa only [t,smul_eq_C_mul,c,mul_comm (C (q.coeff 0)) e] using hh
    have hr : r.natDegree<n := by
      by_cases hz : r=0
      · simpa [hz] using hnpos
      · apply (natDegree_lt_iff_degree_lt hz).mpr
        simpa only [← hd,← degree_eq_natDegree hm.ne_zero] using degree_modByMonic_lt f hm
    have horth (g : ℝ[X]) (hg : g.natDegree<n) : B (t*g)=0 := by
      simp [t,smul_mul_assoc,ho g hg]
    have hcross : B (r*t)=0 := by rw [mul_comm]; exact horth r hr
    have hte : B (t^2)=2*A (t^2) := by
      have hdt : t.derivative.natDegree<n := by
        by_cases ht : t.natDegree=0
        · rw [eq_C_of_natDegree_eq_zero ht]; simp [hnpos]
        · exact (natDegree_derivative_lt ht).trans_le (by
            change (c • e).natDegree ≤ n
            exact (natDegree_smul_le _ _).trans hd.le)
      have hh := parts (t^2)
      have hder : derivative (t^2) = (2:ℝ) • (t*derivative t) := by
        simp only [pow_two,derivative_mul,smul_eq_C_mul,map_ofNat]
        ring
      rw [hder,map_smul,horth _ hdt] at hh
      simpa using (sub_eq_zero.mp (by simpa using hh.symm : B (t^2)-2*A (t^2)=0))
    have hneg := hA (r+(-(n:ℝ)) • t)
    rw [expand_sq] at hneg
    have hsum (M : ℝ[X] →ₗ[ℝ] ℝ) : M (f^2)=M (r^2)+2*M (r*t)+M (t^2) := by
      simpa only [← he,one_smul,mul_one,one_pow,one_mul] using expand_sq M r t 1
    rw [hsum A,hsum B,hcross,mul_zero,add_zero,Nat.cast_succ]
    have hih := ih r hr
    have hnreal : (0:ℝ)<n := by exact_mod_cast hnpos
    apply le_of_mul_le_mul_left (a := (n:ℝ)) _ hnreal
    nlinarith only [mul_le_mul_of_nonneg_left hih (by positivity : 0≤(n:ℝ)+1),
      hneg,congrArg (fun a : ℝ => (n:ℝ)*((n:ℝ)+1)*a) hte]
end ResetSpan.Quadrature
