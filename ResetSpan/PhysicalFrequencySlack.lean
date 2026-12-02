import ResetSpan.SharpSpanLimit
import ResetSpan.SharpConstructionMass
import ResetSpan.SharpConstructionComparison

/-! The total probability forces a strict uniform margin from the first
sinc sign change for actual large Brownian contacts. -/

noncomputable section
open Filter Set Polynomial
open scoped Topology
namespace ResetSpan
open Newton

/-- The odd Taylor minorant cannot recover more than the total physical mass. -/
def ContactMassBound (u : ℝ) (k : ℕ) : Prop :=
  ∃ hu : 0<u, contactMoment hu (shiftedMassPoly k) ≤ 1

theorem contact_mass_bound {ι : Type*} [Fintype ι] (p a : ι → ℝ)
    (hp : ∀ i,0≤p i) (hs : ∑ i,p i=1) {C q : ℝ} (hC : 0<C) (hq : 0<q)
    {k : ℕ} (hk : 0<k) (h : ∀ j<2*k, iteratedDeriv j (contact p a C) q=0) :
    ContactMassBound (C*q^2) k := by
  refine ⟨by positivity,?_⟩
  have hodd : Odd (2*k-1) := ⟨k-1,by omega⟩
  have hdeg : (shiftedMassPoly k).natDegree < 2*k := by
    unfold shiftedMassPoly
    apply natDegree_mul_le.trans_lt
    rw [natDegree_C,zero_add]
    exact (shiftedExp_degree ..).trans_lt (by omega)
  rw [contact_moments p a hC hq h _ hdeg,← hs]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ (p i*Real.exp (-(q*a i)))*Real.exp (q*a i) :=
      mul_le_mul_of_nonneg_left (shiftedExp_minorant _ hodd _ _) (by positivity [hp i])
    _ = p i := by
      rw [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

private theorem frequency_tendsto_zero {ι : Type*} {F : Filter ι} {d : ι → ℕ} {u : ι → ℝ}
    {c : ℝ} (hd : Tendsto d F atTop)
    (hv : Tendsto (fun i => (d i:ℝ)*contactFrequency (u i)) F (𝓝 c)) :
    Tendsto (fun i => contactFrequency (u i)) F (𝓝 0) := by
  have hcast : Tendsto (fun i => (d i:ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hd
  have hh := hv.mul (tendsto_inv_atTop_zero.comp hcast)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with i hi
  have hd' : (d i:ℝ)≠0 := by exact_mod_cast hi.ne'
  change (d i:ℝ)*contactFrequency (u i)*(d i:ℝ)⁻¹=contactFrequency (u i)
  field_simp

/-- The sharp spectral first-phase bound plus mass normalization moves every
phase accumulation point below the sign-change threshold. -/
theorem physical_contact_phase_le_two_pi_ninth {ι : Type*} {F : Filter ι} [NeBot F]
    {d : ι → ℕ} {u l b : ι → ℝ} {c : ℝ}
    (hd : Tendsto d F atTop)
    (hr : ∀ᶠ i in F, ContactRayleighBounds (u i) (l i) (b i) (d i))
    (hM : ∀ᶠ i in F, ContactMassBound (u i) (d i))
    (hv : Tendsto (fun i => (d i:ℝ)*contactFrequency (u i)) F (𝓝 c)) :
    c ≤ 2*Real.pi/9 := by
  have hcap := contact_phase_le_quarter_pi hd hr hv
  have hν := frequency_tendsto_zero hd hv
  have hu1 : ∀ᶠ i in F, 1≤u i := by
    filter_upwards [hν.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),hM] with i hvi hm
    obtain ⟨hu,_⟩ := hm
    have hsqrt := (inv_le_one₀ (Real.sqrt_pos.2 hu)).mp (show (Real.sqrt (u i))⁻¹≤1 from hvi.le)
    nlinarith only [Real.sq_sqrt hu.le,hsqrt,sq_nonneg (Real.sqrt (u i)-1)]
  let U (i : ι) := max 1 (u i)
  have hU (i : ι) : 1≤U i := le_max_left _ _
  have hvU : Tendsto (fun i => (d i:ℝ)*(1/Real.sqrt (U i))) F (𝓝 c) := by
    apply hv.congr'
    filter_upwards [hu1] with i hi
    simp only [U,max_eq_right hi,contactFrequency,one_div]
  have ht := shifted_mass_tendsto hU hd hvU
  have hbound : ∀ᶠ i in F, levelMoment (U i) (hU i) (shiftedMassPoly (d i)) ≤ 1 := by
    filter_upwards [hu1,hM] with i hi hm
    obtain ⟨hu,hb⟩ := hm
    have he : U i=u i := max_eq_right hi
    rw [levelMoment_eq_sinc,he,one_div,← contactFrequency,← contactMoment_eq_sinc hu]
    exact hb
  have hle := le_of_tendsto ht hbound
  by_contra! hbad
  have hn : Real.cos ((9/4)*c) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
    (by linarith only [hbad]) (by linarith only [hcap,Real.pi_pos])
  linarith only [hle,hn]

/-- Regardless of the sequence of physical layouts, eventually every large
contact has phase at most 18/25. -/
theorem eventually_physical_contact_frequency_slack {d : ℕ → ℕ} {u l b : ℕ → ℝ}
    (hd : Tendsto d atTop atTop)
    (hr : ∀ᶠ m in atTop, ContactRayleighBounds (u m) (l m) (b m) (d m))
    (hM : ∀ᶠ m in atTop, ContactMassBound (u m) (d m)) :
    ∀ᶠ m in atTop, (d m:ℝ)*contactFrequency (u m) ≤ 18/25 := by
  by_contra hneg
  have hbad : ∃ᶠ m in atTop, 18/25 < (d m:ℝ)*contactFrequency (u m) := by
    simpa only [not_le] using not_eventually.mp hneg
  obtain ⟨ψ,hψ,hbadψ⟩ := extraction_of_frequently_atTop hbad
  let f (m : ℕ) := (d m:ℝ)*contactFrequency (u m)
  have hbdd : ∀ᶠ m in atTop, f m ∈ Icc 0 Real.pi := by
    filter_upwards [hr,hd.eventually (eventually_ge_atTop (2:ℕ))] with m hm hdm
    obtain ⟨hu,hl,hR⟩ := hm
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (contactFrequency_pos hu).le,
      (contactFrequency_bound_of_rayleigh hu hl hdm
        (fun P hp hP => ⟨(hR P hp hP).1,(hR P hp hP).2.1⟩)).le⟩
  have hψtop := hψ.tendsto_atTop
  obtain ⟨c,_,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq' (x:=f ∘ ψ) (hψtop.eventually hbdd).frequently
  let γ := ψ ∘ φ
  have hγ : Tendsto γ atTop atTop := hψtop.comp hφ.tendsto_atTop
  have hlow : 18/25 ≤ c :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun m => (hbadψ (φ m)).le)
  have hcap := physical_contact_phase_le_two_pi_ninth
    (d:=d ∘ γ) (u:=u ∘ γ) (l:=l ∘ γ) (b:=b ∘ γ) (hd.comp hγ) (hγ.eventually hr)
    (hγ.eventually hM) hlim
  linarith only [hlow,hcap,Real.pi_lt_d2]

/-- The degree threshold is uniform over all physically normalized
high contacts, with no choice of a particular minimizing sequence. -/
theorem uniform_physical_contact_frequency_slack :
    ∀ᶠ k : ℕ in atTop, ∀ u l b : ℝ,
      ContactRayleighBounds u l b k → ContactMassBound u k →
      (k:ℝ)*contactFrequency u ≤ 18/25 := by
  by_contra hneg
  have hbad : ∃ᶠ k : ℕ in atTop, ∃ u l b : ℝ,
      ContactRayleighBounds u l b k ∧ ContactMassBound u k ∧ 18/25 < (k:ℝ)*contactFrequency u := by
    have hb := not_eventually.mp hneg
    push_neg at hb
    exact hb
  obtain ⟨ψ,hψ,hbadψ⟩ := extraction_of_frequently_atTop hbad
  choose u l b hr hM hf using hbadψ
  obtain ⟨m,hm⟩ := (eventually_physical_contact_frequency_slack hψ.tendsto_atTop
    (Eventually.of_forall hr) (Eventually.of_forall hM)).exists
  exact (not_lt_of_ge hm) (hf m)

/-- A large cluster of an actual minimum-span limit has a uniformly
positive margin in the signed weight before the spectral edge. -/
theorem minimalSpan_eventually_large_contact_with_frequency_slack :
    ∀ᶠ m : ℕ in atTop, ∃ (L : ContactLimit m) (d : ℕ) (q : ℝ),
      m-1≤d ∧ d≤m ∧ (∀ i,0<L.p i) ∧ StrictMono L.a ∧ 0<q ∧
      (∀ j<2*d, iteratedDeriv j (contact L.p L.a L.C) q=0) ∧
      (d:ℝ)*contactFrequency (L.C*q^2) ≤ 18/25 := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp uniform_physical_contact_frequency_slack
  filter_upwards [eventually_ge_atTop (max 2 (K+1))] with m hm
  have h2 := (le_max_left 2 (K+1)).trans hm
  obtain ⟨L,d,q,hd,hd',hp,ha,hq,hjet⟩ := minimalSpan_large_contact_layout h2
  have hKd : K≤d := by have := (le_max_right 2 (K+1)).trans hm; omega
  have hdpos : 0<d := by omega
  have hr := L.rayleigh_bounds_of_cluster hp ha.injective hq hd' hjet
  have hM := contact_mass_bound L.p L.a (fun i => (hp i).le) L.weights_sum L.C_pos hq hdpos hjet
  exact ⟨L,d,q,hd,hd',hp,ha,hq,hjet,hK d hKd _ _ _ hr hM⟩

end ResetSpan
