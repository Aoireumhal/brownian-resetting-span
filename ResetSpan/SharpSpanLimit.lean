import ResetSpan.SpanContactsClassified
import ResetSpan.TwoClusterExclusion
import ResetSpan.SharpLowerAsymptotic
import ResetSpan.SharpConstructionUpper
import ResetSpan.BesselSeries

/-! The sharp Brownian resetting span limit in terms of the standard Bessel function. -/

noncomputable section
open Filter Set
open scoped Topology
namespace ResetSpan

/-- An actual minimizing layout has a limiting contact with half-order
either the number of reset sites or one less. -/
theorem minimalSpan_large_contact_layout {m : ℕ} (hm : 2≤m) :
    ∃ (L : ContactLimit m) (d : ℕ) (q : ℝ),
      m-1≤d ∧ d≤m ∧ (∀ i,0<L.p i) ∧ StrictMono L.a ∧ 0<q ∧
        (∀ j<2*d, iteratedDeriv j (contact L.p L.a L.C) q=0) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have hn : {B | feasible (m+1) B}.Nonempty := ⟨_,quadratic_construction m (by omega)⟩
  obtain ⟨L,l,H,hl,hp,ha,hjets,htop⟩ :=
    minimalSpan_saturated_partition_at_most_two (by omega) hn
  have hpos : 0<l := by
    by_contra! h
    have hz : l=0 := by omega
    subst l
    simpa using H.sum_b
  have chooseCluster : ∃ i, m ≤ H.b i ∧ H.b i ≤ m+1 := by
    by_cases hl2 : l=2
    · subst l
      have hfirst : H.b 0=1 := Newton.minimal_two_cluster_slow_simple L H hp ha hjets htop
      have htotal := H.sum_b
      rw [Fin.sum_univ_two,hfirst] at htotal
      exact ⟨1,by omega,by omega⟩
    · have hl1 : l=1 := by omega
      subst l
      have htotal : H.b 0=m+1 := by simpa only [Fin.sum_univ_one] using H.sum_b
      exact ⟨0,by omega,by omega⟩
  obtain ⟨i,hi,hhi⟩ := chooseCluster
  exact ⟨L,H.b i,H.c i,by omega,hhi,hp,ha,H.center_pos L.contacts_pos i,hjets i⟩

/-- Every sufficiently large minimal span supplies the signed Rayleigh
inequalities through all rows of the chosen large contact. -/
theorem minimalSpan_eventually_large_contact :
    ∀ᶠ m : ℕ in atTop, ∃ d : ℕ, ∃ u l : ℝ,
      m-1 ≤ d ∧ d ≤ m ∧ ContactRayleighBounds u l (l*minimalSpan m) d := by
  filter_upwards [eventually_ge_atTop 2] with m hm
  obtain ⟨L,d,q,hd,hd',hp,ha,hq,hjet⟩ := minimalSpan_large_contact_layout hm
  exact ⟨d,L.C*q^2,q,hd,hd',L.rayleigh_bounds_of_cluster hp ha.injective hq hd' hjet⟩

/-- The least physical span for m distinct globally optimal resetting rates,
divided by m squared, tends to the sharp Bessel constant. -/
theorem normalized_span_tendsto :
    Tendsto (fun m : ℕ => minimalSpan m/(m:ℝ)^2) atTop
      (𝓝 (16/HardEdge.firstBesselJ1Zero^2)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact normalized_span_eventually_lower_of_large_contact minimalSpan_eventually_large_contact ha
  · intro a ha
    have h := eventual_minimalSpan_upper_sharp
      (a-16/HardEdge.firstBesselJ1Zero^2) (sub_pos.mpr ha)
    exact h.mono fun m hm => by linarith only [hm]

/-- The spectral constant is the least strictly positive zero of the
order-one Bessel function in mathlib's complex-valued normalization. -/
theorem firstBesselJ1Zero_isLeast_mathlib :
    IsLeast {t : ℝ | 0<t ∧ Complex.besselJ 1 (t:ℂ)=0} HardEdge.firstBesselJ1Zero := by
  have he (t : ℝ) : Complex.besselJ 1 (t:ℂ) = (HardEdge.besselJ1 t:ℂ) := by
    simpa only [HardEdge.besselJ1,HardEdge.kernel,HardEdge.term] using besselJ_one_series t
  simpa only [he,Complex.ofReal_eq_zero] using HardEdge.firstBesselJ1Zero_isLeast

/-- The positive-zero infimum is attained at the Bessel constant. -/
theorem firstBesselJ1Zero_eq_infimum_mathlib :
    sInf {t : ℝ | 0<t ∧ Complex.besselJ 1 (t:ℂ)=0} = HardEdge.firstBesselJ1Zero :=
  firstBesselJ1Zero_isLeast_mathlib.csInf_eq

/-- The same limit with the coefficient given directly by mathlib's
order-one Bessel function. -/
theorem normalized_span_tendsto_mathlib :
    Tendsto (fun m : ℕ => minimalSpan m/(m:ℝ)^2) atTop
      (𝓝 (16 / (sInf {t : ℝ | 0<t ∧ Complex.besselJ 1 (t:ℂ)=0})^2)) := by
  rw [firstBesselJ1Zero_eq_infimum_mathlib]
  exact normalized_span_tendsto

end ResetSpan
