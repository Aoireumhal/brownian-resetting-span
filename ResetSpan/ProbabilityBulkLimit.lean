import ResetSpan.DistributionLayout
import ResetSpan.ProbabilityBulk
import ResetSpan.ProbabilityBulkFactor

/-! Passing the physical contact and optimality inequalities to a limiting transform. -/

noncomputable section
open Filter
open scoped Topology
namespace ResetSpan

/-- The physical normalization bounds the macroscopic phase strictly below the
first sinc sign change at the outer edge. -/
theorem layout_eventually_phase_le {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) :
    ∀ᶠ n in atTop, (N n:ℝ)*(L n).frequency ≤ 3/4 := by
  have hd := layout_degree_tendsto hN L
  have hratio := layout_degree_ratio hN L
  filter_upwards [hd.eventually uniform_physical_contact_frequency_slack,
    hd.eventually (eventually_gt_atTop 0),
    hratio.eventually (Ioi_mem_nhds (by norm_num : (24/25:ℝ)<1))] with n hs hdpos hrat
  let T := L n
  have hm : 0<(N n:ℝ) := by exact_mod_cast T.positive
  have hnu : (T.d:ℝ)*T.frequency ≤ 18/25 :=
    hs _ _ _ T.actual_rayleigh (contact_mass_bound _ _ T.weights_nonneg T.weights_sum
      T.C_pos T.q_pos hdpos T.jets)
  have hr : 24/25 ≤ (T.d:ℝ)/(N n:ℝ) := hrat.le
  calc
    _ = (25/24)*(24/25*((N n:ℝ)*T.frequency)) := by ring
    _ ≤ (25/24)*(((T.d:ℝ)/(N n:ℝ))*((N n:ℝ)*T.frequency)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hr (mul_nonneg hm.le T.frequency_pos.le)) (by norm_num)
    _ = (25/24)*((T.d:ℝ)*T.frequency) := by field_simp
    _ ≤ (25/24)*(18/25) := mul_le_mul_of_nonneg_left hnu (by norm_num)
    _ = _ := by norm_num

theorem layout_phase_limit_bounds {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) {c : ℝ}
    (hc : Tendsto (fun n => (N n:ℝ)*(L n).frequency) atTop (𝓝 c)) :
    0≤c ∧ c≤3/4 := by
  refine ⟨?_, le_of_tendsto hc (layout_eventually_phase_le hN L)⟩
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds hc
  intro n
  exact mul_nonneg (Nat.cast_nonneg _) (L n).frequency_pos.le

namespace MinimizingContactLayout
variable {m : ℕ} (L : MinimizingContactLayout m)

/-- The scaled Laplace transform of a finite physical layout. -/
def scaledComplexLap (z : ℂ) : ℂ :=
  complexLap L.p (fun i => L.q*L.a i/(m:ℝ)) z

private theorem phase_sq_mul : ((m:ℝ)*L.frequency)^2*L.C*L.q^2 = (m:ℝ)^2 := by
  have hu : 0<L.C*L.q^2 := by positivity [L.C_pos,L.q_pos]
  unfold frequency contactFrequency
  rw [mul_pow,inv_pow,Real.sq_sqrt hu.le]
  field_simp [L.C_pos.ne',L.q_pos.ne']

theorem scaledComplexLap_optimal {t : ℝ} (ht : 0<t) :
    (t^2+((m:ℝ)*L.frequency)^2)*(L.scaledComplexLap (t:ℂ)).re ≤
      ((m:ℝ)*L.frequency)^2 := by
  have hm : 0<(m:ℝ) := by exact_mod_cast L.positive
  let c := (m:ℝ)*L.frequency
  have ht' : 0<L.q*t/(m:ℝ) := div_pos (mul_pos L.q_pos ht) hm
  have h := L.optimal _ ht'
  change (1+L.C*(L.q*t/(m:ℝ))^2)*laplace L.p L.a (L.q*t/(m:ℝ))-1 ≤ 0 at h
  have hb := mul_le_mul_of_nonneg_left (sub_nonpos.mp h) (sq_nonneg c)
  have hcast : (L.scaledComplexLap (t:ℂ)).re =
      laplace L.p L.a (L.q*t/(m:ℝ)) := by
    rw [scaledComplexLap,complexLap_real,Complex.ofReal_re]
    unfold laplace
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    ring
  have he : t^2+c^2 = c^2*(1+L.C*(L.q*t/(m:ℝ))^2) := by
    have hc : c^2*L.C*L.q^2 = (m:ℝ)^2 := L.phase_sq_mul
    field_simp
    linear_combination -t^2*hc
  rw [hcast,he,mul_assoc]
  simpa only [mul_one] using hb

end MinimizingContactLayout

/-- Every pointwise limiting transform of actual minimizing layouts inherits
the sharp rate of decay of the contact error and the real optimality inequality. -/
theorem layout_phase_transform_bounds {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (L : ∀ n, MinimizingContactLayout (N n)) {c : ℝ} {F : ℂ → ℂ}
    (hc : Tendsto (fun n => (N n:ℝ)*(L n).frequency) atTop (𝓝 c))
    (hL : ∀ z, Tendsto (fun n => (L n).scaledComplexLap z) atTop (𝓝 (F z))) :
    (∀ z : ℂ, 0<z.re →
      ‖(z^2+(c:ℂ)^2)*F z-(c:ℂ)^2‖ ≤
        (1+2*c^2)*‖1+z‖^2*Real.exp (-4*z.re)) ∧
    (∀ t : ℝ, 0<t → (t^2+c^2)*(F t).re ≤ c^2) := by
  let phase (n : ℕ) := (N n:ℝ)*(L n).frequency
  have hc' : Tendsto (fun n => (phase n:ℂ)) atTop (𝓝 (c:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hc
  constructor
  · intro z hz
    have hlhs := ((((tendsto_const_nhds (x := z^2)).add (hc'.pow 2)).mul (hL z)).sub (hc'.pow 2)).norm
    have hfactor := probability_bulk_factor_tendsto (k := fun n => (L n).d) hN
      (Eventually.of_forall fun n => ⟨(L n).degree_lower,(L n).degree_upper⟩) z
    have hrhs := (((hc.pow 2).const_mul (2:ℝ)).const_add 1).mul_const (‖1+z‖^2) |>.mul hfactor
    apply le_of_tendsto_of_tendsto hlhs hrhs
    filter_upwards [(layout_degree_tendsto hN L).eventually (eventually_gt_atTop 0)]
      with n hn
    let T := L n
    have h := probability_bulk_bound T.p T.a T.weights_nonneg
      (fun i => zero_le_one.trans (T.sites_Icc i).1) T.weights_sum
      T.C_pos T.q_pos (show 0<(N n:ℝ) by exact_mod_cast T.positive) hn T.jets hz
    simpa only [T,phase,probabilityBulkError,MinimizingContactLayout.scaledComplexLap,
      MinimizingContactLayout.frequency,Complex.ofReal_natCast] using h
  · intro t ht
    have htend : Tendsto (fun n => ((L n).scaledComplexLap (t:ℂ)).re) atTop
        (𝓝 (F (t:ℂ)).re) := Complex.continuous_re.continuousAt.tendsto.comp (hL (t:ℂ))
    exact le_of_tendsto_of_tendsto
      (((tendsto_const_nhds (x := t^2)).add (hc.pow 2)).mul htend) (hc.pow 2)
      (Eventually.of_forall fun n => (L n).scaledComplexLap_optimal ht)

end ResetSpan
