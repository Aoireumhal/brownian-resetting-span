import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rayleigh bounds for the finite Jacobi matrix of the Laguerre weight x exp(-x).
Index zero is the last basis vector, so a test supported on the outermost d
coordinates is the indicator of the first d indices in this convention. -/

noncomputable section
open Filter Finset
open scoped Topology
namespace ResetSpan.LaguerreEdge

def mass (n : ℕ) (v : ℕ → ℝ) : ℝ := ∑ i ∈ range n, v i ^ 2

def off (n i : ℕ) : ℝ := Real.sqrt (((n : ℝ) - i) * ((n : ℝ) - i - 1))

def energy (n : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, (2 * ((n : ℝ) - i) * v i ^ 2 + 2 * off n i * v i * v (i+1))

def topEdge (n : ℕ) : ℝ :=
  sSup {x | ∃ v : ℕ → ℝ, v n = 0 ∧ 0 < mass n v ∧ x = energy n v / mass n v}

theorem off_bounds {n i : ℕ} (hi : i < n) :
    (n:ℝ)-i-1 ≤ off n i ∧ off n i ≤ (n:ℝ)-i := by
  have h : (i:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hi
  unfold off
  have ht : 0 ≤ ((n:ℝ)-i)*((n:ℝ)-i-1) := mul_nonneg (by linarith) (by linarith)
  have hs := Real.sq_sqrt ht
  have hp := Real.sqrt_nonneg (((n:ℝ)-i)*((n:ℝ)-i-1))
  constructor <;> nlinarith

private theorem shift_mass_le {n : ℕ} (v : ℕ → ℝ) (hz : v n = 0) :
    (∑ i ∈ range n, v (i+1)^2) ≤ mass n v := by
  have h := Finset.sum_range_succ' (fun i => v i ^ 2) n
  rw [Finset.sum_range_succ, hz] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
  unfold mass
  linarith [sq_nonneg (v 0)]

theorem energy_le {n : ℕ} (v : ℕ → ℝ) (hz : v n = 0) :
    energy n v ≤ 4 * n * mass n v := by
  have term (i : ℕ) (hi : i ∈ range n) :
      2*((n:ℝ)-i)*v i^2 + 2*off n i*v i*v (i+1) ≤
        3*n*v i^2 + n*v (i+1)^2 := by
    have hb := (off_bounds (mem_range.mp hi)).2
    have hp := Real.sqrt_nonneg (((n:ℝ)-i)*((n:ℝ)-i-1))
    change 0 ≤ off n i at hp
    have hi' : 0 ≤ (i:ℝ) := by positivity
    have ha := mul_nonneg hp (sq_nonneg (v i-v (i+1)))
    have h1 := mul_nonneg (show 0 ≤ (n:ℝ) - off n i by linarith) (sq_nonneg (v i))
    have h2 := mul_nonneg (show 0 ≤ (n:ℝ) - off n i by linarith) (sq_nonneg (v (i+1)))
    nlinarith only [ha,h1,h2,mul_nonneg hi' (sq_nonneg (v i))]
  apply (sum_le_sum term).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact (show 3 * (n:ℝ) * mass n v + n * (∑ i ∈ range n, v (i+1)^2) ≤ _ by
    nlinarith only [mul_le_mul_of_nonneg_left (shift_mass_le v hz) (Nat.cast_nonneg (α := ℝ) n)])

private theorem bound_ratios (n : ℕ) :
    ∀ x ∈ {x : ℝ | ∃ v : ℕ → ℝ, v n = 0 ∧ 0 < mass n v ∧ x = energy n v / mass n v},
      x ≤ 4*n := by
  rintro x ⟨v,hv,hm,rfl⟩
  exact (div_le_iff₀ hm).2 (energy_le v hv)

def window (d i : ℕ) : ℝ := if i<d then 1 else 0

private theorem mass_window (d k : ℕ) : mass (d+k) (window d) = d := by
  unfold mass
  rw [sum_range_add]
  simp [window, Nat.not_lt.mpr, Finset.sum_congr rfl
    (fun (i : ℕ) (h : i ∈ range d) => ite_eq_left_of_eq_true _ _ (eq_true (mem_range.mp h)))]

private theorem window_energy_lower (d k : ℕ) :
    2*(k:ℝ)*(2*(d+1)-1) ≤ energy (d+1+k) (window (d+1)) := by
  unfold energy
  rw [sum_range_add, sum_range_succ]
  have tail : ∀ j ∈ range k, window (d+1) (d+1+j) = 0 := by
    intro j _
    simp [window, show ¬ d+1+j < d+1 by omega]
  have mid (i : ℕ) (hi : i ∈ range d) :
      4*(k:ℝ) ≤ 2*((d+1+k:ℕ)- (i:ℝ)) * window (d+1) i ^ 2 +
        2*off (d+1+k) i*window (d+1) i*window (d+1) (i+1) := by
    have hid := mem_range.mp hi
    have hin : i < d+1+k := by omega
    have hiz : (i:ℝ) ≤ d := by exact_mod_cast hid.le
    have hb := (off_bounds hin).1
    simp only [window, ite_eq_left_of_eq_true _ _ (eq_true (show i<d+1 by omega)), ite_eq_left_of_eq_true _ _ (eq_true (show i+1<d+1 by omega)), one_pow,mul_one]
    push_cast at *
    linarith
  have hm := Finset.sum_le_sum mid
  simp only [sum_const, card_range, nsmul_eq_mul] at hm
  have tailSum : (∑ j ∈ range k, (2 * ((d+1+k:ℕ)-(d+1+j:ℕ):ℝ) * window (d+1) (d+1+j)^2 + 2 * off (d+1+k) (d+1+j) * window (d+1) (d+1+j) * window (d+1) (d+1+j+1))) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [tail j hj]
  rw [tailSum, add_zero]
  rw [show window (d+1) d = 1 by simp [window], show window (d+1) (d+1) = 0 by simp [window]]
  simp only [one_pow,mul_one,mul_zero,add_zero]
  push_cast at *
  linarith

theorem topEdge_bounds (d k : ℕ) :
    2*(k:ℝ)*(2*(d+1)-1)/(d+1) ≤ topEdge (d+1+k) ∧
      topEdge (d+1+k) ≤ 4*(d+1+k) := by
  let n := d+1+k
  have mz : window (d+1) n = 0 := by simp [window, n, show ¬ d+1+k < d+1 by omega]
  have hm : mass n (window (d+1)) = (d:ℝ)+1 := by
    simpa only [n, Nat.cast_succ] using mass_window (d+1) k
  have hp : 0 < mass n (window (d+1)) := by rw [hm]; positivity
  let S := {x : ℝ | ∃ v : ℕ → ℝ, v n = 0 ∧ 0 < mass n v ∧ x = energy n v / mass n v}
  have hx : energy n (window (d+1)) / mass n (window (d+1)) ∈ S := ⟨_,mz,hp,rfl⟩
  have hu := bound_ratios n
  have h1 := le_csSup (show BddAbove S from ⟨_,hu⟩) hx
  have h2 := csSup_le (show S.Nonempty from ⟨_,hx⟩) hu
  constructor
  · apply le_trans _ h1
    rw [hm]; exact div_le_div_of_nonneg_right (window_energy_lower d k) (by positivity)
  · change sSup S ≤ 4*((d:ℝ)+1+k)
    simpa only [n,Nat.cast_add,Nat.cast_one] using h2

/-- A window with fixed width, translated towards the top index. -/
theorem tendsto_of_window_bounds (e : ℕ → ℝ)
    (bound : ∀ d k : ℕ, 2*(k:ℝ)*(2*(d+1)-1)/(d+1) ≤ e (d+1+k) ∧
      e (d+1+k) ≤ 4*(d+1+k)) :
    Tendsto (fun n : ℕ => e n / n) atTop (𝓝 4) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨d, hd⟩ := exists_nat_gt (4 / ε)
  have hD : 0 < (d:ℝ)+1 := by positivity
  have hεD : 4 < ε*((d:ℝ)+1) := by
    have := (div_lt_iff₀ hε).mp hd
    nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (8*((d:ℝ)+1)/ε)
  refine ⟨max N (d+1), ?_⟩
  intro n hn
  have hnD : d+1 ≤ n := (le_max_right _ _).trans hn
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hεn : 8*((d:ℝ)+1) < ε*(n:ℝ) := by
    have h := (div_lt_iff₀ hε).mp hN
    have h' : (N:ℝ) ≤ n := by exact_mod_cast hnN
    nlinarith [mul_le_mul_of_nonneg_left h' hε.le]
  let k := n - (d+1)
  have hn' : d+1+k=n := by dsimp [k]; omega
  have hk : (d:ℝ)+1+k=n := by exact_mod_cast hn'
  obtain ⟨hl, hu⟩ := bound d k
  rw [hn'] at hl hu
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hnp).mpr (by linarith)))]
  have hl' := (div_le_iff₀ hD).mp hl
  have h1 := mul_lt_mul_of_pos_right hεn hD
  have h2 := mul_lt_mul_of_pos_right hεD hnp
  have h3 : (4-ε)*(n:ℝ) < e n := by
    apply (mul_lt_mul_iff_left₀ hD).mp
    rw [← hk] at h1 h2 ⊢
    nlinarith only [hl',h1,h2,hD.le]
  linarith [(lt_div_iff₀ hnp).mpr h3]

/-- The leading upper edge in the Laguerre Jacobi variational problem. -/
theorem tendsto_topEdge_div :
    Tendsto (fun n : ℕ => topEdge n / n) atTop (𝓝 4) :=
  tendsto_of_window_bounds _ topEdge_bounds

end ResetSpan.LaguerreEdge
