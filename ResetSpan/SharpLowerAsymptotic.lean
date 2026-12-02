import ResetSpan.HardEdgePhysical
import ResetSpan.SincConcentration
import ResetSpan.LaguerreLargestZero
import ResetSpan.CenterBound
import ResetSpan.SpanContactsCompact

/-! Transfer of the Laguerre edge estimates to normalized spans with a large contact. -/

noncomputable section
open Polynomial Filter Set
open scoped Topology

namespace ResetSpan

private theorem contact_soft_trial {u b ξ : ℝ} (hu : 0 < u) (hξ : 0 < ξ)
    {n e : ℕ} (he : 0 < e) (hen : e ≤ n) (hroot : (HardEdge.laguerrePolyOne e).IsRoot ξ)
    (hr : ∀ P : ℝ[X], P ≠ 0 → P.natDegree < n →
      0 < contactMoment hu (P^2) ∧
      contactMoment hu (X * P^2) / contactMoment hu (P^2) ≤ b) :
    let ν := contactFrequency u
    0 < Real.sinc (ν * ξ) + ν * Real.sqrt ξ ∧
      (0 < Real.sinc (ν * ξ) - ν * Real.sqrt ξ →
        ξ - Real.sqrt ξ / (Real.sinc (ν * ξ) - ν * Real.sqrt ξ) ≤ b) := by
  obtain ⟨P, hp, hdeg, _, hvar, _⟩ := HardEdge.laguerrePolyOne_mean_variance he hroot
  have hr' := hr P hp (by omega)
  let ν := contactFrequency u
  let G := Quadrature.gammaMoment 1 (P^2)
  let S := Quadrature.sincMoment ν (P^2)
  let T := Quadrature.sincMoment ν (X * P^2)
  let c := Real.sinc (ν * ξ)
  let t := Real.sqrt ξ
  have hν : 0 ≤ ν := (contactFrequency_pos hu).le
  have hG : 0 < G := Quadrature.gamma_square_pos 1 P hp
  have hosc := Quadrature.sinc_concentration hν hξ P hvar
  change |S - c*G| ≤ ν*t*G ∧ |T-ξ*S| ≤ t*G at hosc
  have hS : 0 < S := by
    have h := hr'.1
    rw [contactMoment_eq_sinc hu] at h
    exact pos_of_mul_pos_right h (inv_nonneg.mpr hu.le)
  have hT : T ≤ b*S := by
    have h := (div_le_iff₀ hr'.1).mp hr'.2
    rw [contactMoment_eq_sinc hu, contactMoment_eq_sinc hu, mul_left_comm b] at h
    exact le_of_mul_le_mul_left h (inv_pos.mpr hu)
  change 0 < c + ν*t ∧ (0 < c - ν*t → ξ - t/(c-ν*t) ≤ b)
  constructor
  · apply pos_of_mul_pos_left _ hG.le
    linarith [(abs_le.mp hosc.1).2]
  · intro hpos
    have hd : (c-ν*t)*G ≤ S := by linarith [(abs_le.mp hosc.1).1]
    have hcent : ξ*S - t*G ≤ b*S := by linarith [(abs_le.mp hosc.2).1]
    have h1 : ξ - t*G / S ≤ b := by
      apply le_of_mul_le_mul_right _ hS
      rw [sub_mul, div_mul_cancel₀ _ hS.ne']
      exact hcent
    have h2 : t*G/S ≤ t/(c-ν*t) := by
      apply (div_le_div_iff₀ hS hpos).mpr
      dsimp [t] at *
      nlinarith only [mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg ξ)]
    linarith

/-- The two-sided Rayleigh bounds at a positive physical contact. -/
def ContactRayleighBounds (u l b : ℝ) (n : ℕ) : Prop :=
  ∃ hu : 0 < u, 0 < l ∧
    ∀ P : ℝ[X], P ≠ 0 → P.natDegree < n →
      0 < contactMoment hu (P^2) ∧
      l ≤ contactMoment hu (X * P^2) / contactMoment hu (P^2) ∧
      contactMoment hu (X * P^2) / contactMoment hu (P^2) ≤ b

private theorem largestLaguerreZero_pos {e : ℕ} (he : 0 < e) :
    0 < HardEdge.largestLaguerreZero e := by
  obtain ⟨s, _, hs, hr⟩ := HardEdge.exists_roots_laguerrePolyOne e
  exact hs _ ((hr _).2 (HardEdge.largestLaguerreZero_isGreatest e he).1)

private theorem contact_soft_cutoff {ι : Type*} {F : Filter ι} [NeBot F]
    {d : ι → ℕ} {u l b : ι → ℝ} {c ρ : ℝ}
    (hd : Tendsto d F atTop) (hr : ∀ᶠ m in F, ContactRayleighBounds (u m) (l m) (b m) (d m))
    (hν : Tendsto (fun m => (d m : ℝ)*contactFrequency (u m)) F (𝓝 c))
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    0 ≤ Real.sinc (4*ρ*c) ∧
      (0 < Real.sinc (4*ρ*c) → ∀ a < 4*ρ, ∀ᶠ m in F, a < b m / (d m : ℝ)) := by
  let e (m : ι) : ℕ := ⌊ρ * (d m : ℝ)⌋₊
  let ξ (m : ι) := HardEdge.largestLaguerreZero (e m)
  let ν (m : ι) := contactFrequency (u m)
  let s (m : ι) := Real.sinc (ν m * ξ m)
  let err (m : ι) := ν m * Real.sqrt (ξ m)
  have hdcast : Tendsto (fun m => (d m : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hd
  have he : Tendsto e F atTop := (tendsto_nat_floor_mul_atTop ρ hρ).comp hd
  have he1 : ∀ᶠ m in F, 1 ≤ e m := he.eventually (eventually_ge_atTop 1)
  have hd1 : ∀ᶠ m in F, 1 ≤ d m := hd.eventually (eventually_ge_atTop 1)
  have he' (m : ι) : e m ≤ d m :=
    (Nat.floor_le (mul_nonneg hρ.le (Nat.cast_nonneg _))).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ') |> Nat.cast_le.mp
  have htest : ∀ᶠ m in F, 0 < s m + err m ∧
      (0 < s m - err m → ξ m - Real.sqrt (ξ m)/(s m - err m) ≤ b m) := by
    filter_upwards [hr, he1] with m hm hem
    obtain ⟨hu, _, hR⟩ := hm
    have hpos : 0 < e m := hem
    exact contact_soft_trial hu (largestLaguerreZero_pos hpos) hpos (he' m)
      (HardEdge.largestLaguerreZero_isGreatest _ hpos).1 (fun P hp hP =>
        ⟨(hR P hp hP).1, (hR P hp hP).2.2⟩)
  have hξd : Tendsto (fun m => ξ m / (d m : ℝ)) F (𝓝 (4*ρ)) := by
    have ht : Tendsto (fun m => ξ m / (e m : ℝ)) F (𝓝 4) :=
      HardEdge.tendsto_largestLaguerreZero_div.comp he
    have hratio : Tendsto (fun m => (e m : ℝ) / (d m : ℝ)) F (𝓝 ρ) :=
      (tendsto_nat_floor_mul_div_atTop hρ.le).comp hdcast
    apply (ht.mul hratio).congr'
    filter_upwards [he1] with m hm
    have hne : (e m : ℝ) ≠ 0 := by exact_mod_cast (show e m ≠ 0 by omega)
    change (ξ m / (e m : ℝ)) * ((e m : ℝ)/(d m : ℝ)) = ξ m/(d m : ℝ)
    field_simp
  have hsin : Tendsto s F (𝓝 (Real.sinc (4*ρ*c))) := by
    apply (Real.continuous_sinc.tendsto _).comp
    have ht := hξd.mul hν
    apply ht.congr'
    filter_upwards [hd1] with m hm
    have hne : (d m : ℝ) ≠ 0 := by exact_mod_cast (show d m ≠ 0 by omega)
    change (ξ m / (d m : ℝ)) * ((d m : ℝ)*ν m) = ν m * ξ m
    field_simp
  have hrootd : Tendsto (fun m => Real.sqrt (ξ m) / (d m : ℝ)) F (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp hdcast
    have hin : Tendsto (fun m => (ξ m / (d m : ℝ))/(d m : ℝ)) F (𝓝 0) := by
      simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using hξd.mul hinv
    have hsqrt := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hin
    rw [Real.sqrt_zero] at hsqrt
    apply hsqrt.congr'
    filter_upwards [he1] with m hm
    have hξ : 0 ≤ ξ m := (largestLaguerreZero_pos (show 0 < e m from hm)).le
    rw [Function.comp_apply, div_div, ← pow_two, Real.sqrt_div hξ, Real.sqrt_sq (Nat.cast_nonneg _)]
  have herr : Tendsto err F (𝓝 0) := by
    have ht := hν.mul hrootd
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [hd1] with m hm
    have hne : (d m : ℝ) ≠ 0 := by exact_mod_cast (show d m ≠ 0 by omega)
    change ((d m : ℝ) * ν m)*(Real.sqrt (ξ m)/(d m : ℝ)) = ν m * Real.sqrt (ξ m)
    field_simp
  constructor
  · have hsum := hsin.add herr
    rw [add_zero] at hsum
    exact ge_of_tendsto hsum (htest.mono fun _ hm => hm.1.le)
  · intro hs a ha
    have hden := hsin.sub herr
    rw [sub_zero] at hden
    have hquot := hrootd.div hden hs.ne'
    rw [zero_div] at hquot
    have hfinal := hξd.sub hquot
    rw [sub_zero] at hfinal
    filter_upwards [hfinal.eventually (lt_mem_nhds ha), htest,
      hden.eventually (lt_mem_nhds hs), hd1]
      with m hmf hmt hmd hmn
    have hdp : 0 < (d m : ℝ) := by exact_mod_cast (show 0 < d m from hmn)
    have hp : 0 < s m - err m := hmd
    have hineq := div_le_div_of_nonneg_right (hmt.2 hp) hdp.le
    change a < ξ m / (d m : ℝ) -
      (Real.sqrt (ξ m)/(d m : ℝ))/(s m - err m) at hmf
    apply lt_of_lt_of_le hmf
    simpa only [sub_div, div_div, mul_comm (d m : ℝ)] using hineq

private theorem sinc_neg_between_pi {x : ℝ} (h₁ : Real.pi < x) (h₂ : x < 2*Real.pi) :
    Real.sinc x < 0 := by
  have hx : 0 < x := Real.pi_pos.trans h₁
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < x-Real.pi by linarith)
    (show x-Real.pi < Real.pi by linarith)
  rw [Real.sinc_of_ne_zero hx.ne']
  apply div_neg_of_neg_of_pos _ hx
  rw [show x = (x-Real.pi)+Real.pi by ring, Real.sin_add_pi]
  exact neg_neg_of_pos hs

theorem contact_phase_le_quarter_pi {ι : Type*} {F : Filter ι} [NeBot F]
    {d : ι → ℕ} {u l b : ι → ℝ} {c : ℝ}
    (hd : Tendsto d F atTop) (hr : ∀ᶠ m in F, ContactRayleighBounds (u m) (l m) (b m) (d m))
    (hν : Tendsto (fun m => (d m : ℝ)*contactFrequency (u m)) F (𝓝 c)) :
    c ≤ Real.pi/4 := by
  by_contra! hc
  have hc4 : Real.pi < 4*c := by linarith
  have h4p : 0 < 4*c := Real.pi_pos.trans hc4
  obtain ⟨x, hx, hx'⟩ := exists_between (lt_min hc4 (show Real.pi < 2*Real.pi by linarith [Real.pi_pos]))
  let ρ := x/(4*c)
  have hp : 0 < ρ := div_pos (Real.pi_pos.trans hx) h4p
  have hρ : ρ < 1 := (div_lt_one h4p).2 (hx'.trans_le (min_le_left _ _))
  have he : 4*ρ*c = x := by
    dsimp [ρ]
    have hc' : c ≠ 0 := by linarith
    field_simp
  have hsig := (contact_soft_cutoff hd hr hν hp hρ.le).1
  rw [he] at hsig
  exact (not_lt_of_ge hsig) (sinc_neg_between_pi hx (hx'.trans_le (min_le_right _ _)))

/-- A sequence of contacts of increasing degree forces the largest rescaled site
to have lower asymptotic coefficient at least four per contact degree. -/
theorem contact_softEdge_eventually_ratio_gt {d : ℕ → ℕ} {u l b : ℕ → ℝ}
    (hd : Tendsto d atTop atTop)
    (hr : ∀ᶠ m in atTop, ContactRayleighBounds (u m) (l m) (b m) (d m))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, 4-ε < b m / (d m : ℝ) := by
  by_contra hneg
  have hbad : ∃ᶠ m in atTop, b m / (d m : ℝ) ≤ 4-ε := by
    simpa only [not_lt] using not_eventually.mp hneg
  obtain ⟨ψ, hψ, hbadψ⟩ := extraction_of_frequently_atTop hbad
  let frequency (m : ℕ) := (d m : ℝ)*contactFrequency (u m)
  have hbdd : ∀ᶠ m in atTop, frequency m ∈ Set.Icc 0 Real.pi := by
    filter_upwards [hr, hd.eventually (eventually_ge_atTop (2:ℕ))] with m hm hdm
    obtain ⟨hu, hl, hR⟩ := hm
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (contactFrequency_pos hu).le,
      (contactFrequency_bound_of_rayleigh hu hl hdm fun P hp hP =>
        ⟨(hR P hp hP).1, (hR P hp hP).2.1⟩).le⟩
  have hψtop := hψ.tendsto_atTop
  obtain ⟨c, hc, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq'
    (x := frequency ∘ ψ) ((hψtop.eventually hbdd).frequently)
  let γ := ψ ∘ φ
  have hg : Tendsto γ atTop atTop := hψtop.comp hφ.tendsto_atTop
  have hdt : Tendsto (d ∘ γ) atTop atTop := hd.comp hg
  have hrt := hg.eventually hr
  change Tendsto (fun m => ((d ∘ γ) m : ℝ)*contactFrequency ((u ∘ γ) m)) atTop (𝓝 c) at hlim
  have hcp := contact_phase_le_quarter_pi (d := d ∘ γ) (u := u ∘ γ)
    (l := l ∘ γ) (b := b ∘ γ) hdt hrt hlim
  obtain ⟨ρ, hρ, hρ'⟩ := exists_between (max_lt (show (0:ℝ)<1 by norm_num)
    (show (4-ε)/4 < 1 by linarith))
  have hρpos : 0 < ρ := (le_max_left _ _).trans_lt hρ
  have hρε : 4-ε < 4*ρ := by linarith [(le_max_right (0:ℝ) ((4-ε)/4)).trans_lt hρ]
  have hsinc : 0 < Real.sinc (4*ρ*c) := by
    apply Real.sinc_pos
    rw [abs_of_nonneg (by have := hc.1; positivity)]
    have haux := mul_le_mul_of_nonneg_left hcp (show 0 ≤ 4*ρ by positivity)
    have haux' := mul_lt_mul_of_pos_right hρ' Real.pi_pos
    linarith only [haux, haux']
  have htool := contact_soft_cutoff (d := d ∘ γ) (u := u ∘ γ) (l := l ∘ γ) (b := b ∘ γ)
    hdt hrt hlim hρpos hρ'.le
  obtain ⟨m, hm⟩ := (htool.2 hsinc (4-ε) hρε).exists
  exact (not_lt_of_ge (hbadψ (φ m))) hm

private theorem normalized_degree_ratio {d : ℕ → ℕ}
    (hd : ∀ᶠ m in atTop, m - 1 ≤ d m ∧ d m ≤ m) :
    Tendsto (fun m => (d m : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl : Tendsto (fun m : ℕ => 1-(m : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, sub_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).sub hinv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [hd, eventually_ge_atTop (1:ℕ)] with m hm hm'
    have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm')
    apply (le_div_iff₀ hp).2
    rw [sub_mul, one_mul, inv_mul_cancel₀ hp.ne']
    have ht : (m : ℝ) ≤ (d m : ℝ)+1 := by exact_mod_cast (show m ≤ d m+1 by omega)
    linarith
  · filter_upwards [hd, eventually_gt_atTop (0:ℕ)] with m hm hm'
    exact (div_le_one (by exact_mod_cast hm')).2 (by exact_mod_cast hm.2)

private theorem sharp_lower_of_contact_sequences {d : ℕ → ℕ} {u l B : ℕ → ℝ}
    (hd : ∀ᶠ m in atTop, m - 1 ≤ d m ∧ d m ≤ m)
    (hr : ∀ᶠ m in atTop, ContactRayleighBounds (u m) (l m) (l m * B m) (d m))
    {a : ℝ} (ha : a < 16 / HardEdge.firstBesselJ1Zero^2) :
    ∀ᶠ m in atTop, a < B m / (m : ℝ)^2 := by
  have hdt : Tendsto d atTop atTop := tendsto_atTop.2 fun n => by
    filter_upwards [hd, eventually_ge_atTop (n+1)] with m hm hm'
    omega
  have hehard (ε : ℝ) (hε : 0 < ε) :=
    contact_hardEdge_eventually_mul_le hdt
      (hr.mono fun m hm => by
        obtain ⟨hu, hl, hR⟩ := hm
        exact ⟨hu, hl, fun P hp hdeg => ⟨(hR P hp hdeg).1, (hR P hp hdeg).2.1⟩⟩)
      ε hε
  have hesoft (ε : ℝ) (hε : 0 < ε) := contact_softEdge_eventually_ratio_gt hdt hr ε hε
  let C := HardEdge.firstBesselJ1Zero^2/4
  have hC : 0 < C := by
    change 0 < HardEdge.firstBesselJ1Zero^2/4
    rw [HardEdge.firstBesselJ1Zero_sq_div_four]
    exact HardEdge.firstKernelZero_spec.1
  have heq : 4 / C = 16 / HardEdge.firstBesselJ1Zero^2 := by dsimp [C]; ring
  have ha' : a < 4 / C := by rwa [heq]
  let A := max 0 a
  have hA0 : 0 ≤ A := le_max_left _ _
  have hA : A < 4 / C := max_lt (by positivity) ha'
  let δ := (4 - A*C)/(2*(1+A))
  have hδ : 0 < δ :=
    div_pos (sub_pos.2 ((lt_div_iff₀ hC).mp hA)) (by positivity)
  have hCδ : 0 < C+δ := add_pos hC hδ
  let R := (4-δ)/(C+δ)
  have hR : A < R := by
    have hmul : δ*(2*(1+A)) = 4-A*C := by
      dsimp [δ]
      exact div_mul_cancel₀ _ (by positivity)
    have hA4 := (lt_div_iff₀ hC).mp hA
    apply (lt_div_iff₀ hCδ).2
    nlinarith only [hmul, hA4]
  have hR0 : 0 < R := hA0.trans_lt hR
  have hδ4 : 0 < 4-δ := by
    have := (lt_div_iff₀ hCδ).mp hR0
    simpa only [zero_mul] using this
  have hconv : Tendsto (fun m => R*((d m : ℝ)/(m : ℝ))^2) atTop (𝓝 R) := by
    simpa only [one_pow, mul_one] using ((normalized_degree_ratio hd).pow 2).const_mul R
  have hal : a < R := (le_max_right _ _).trans_lt hR
  filter_upwards [hehard δ hδ, hesoft δ hδ, hr, hconv.eventually (lt_mem_nhds hal),
    hdt.eventually (eventually_gt_atTop (0:ℕ)), eventually_gt_atTop (0:ℕ)]
    with m hh hs hm hc hdm hn
  have hdm' : 0 < (d m : ℝ) := by exact_mod_cast hdm
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hn
  obtain ⟨_, hl, _⟩ := hm
  have hB : 0 < B m := by
    have h := hδ4.trans hs
    have h' := (lt_div_iff₀ hdm').mp h
    rw [zero_mul] at h'
    exact pos_of_mul_pos_right h' hl.le
  have hsharp : R < B m/(d m : ℝ)^2 := by
    apply (div_lt_iff₀ hCδ).2
    calc
      4-δ < l m*B m/(d m : ℝ) := hs
      _ = (B m/(d m : ℝ)^2)*((d m : ℝ)*l m) := by field_simp
      _ ≤ (B m/(d m : ℝ)^2)*(C+δ) :=
        mul_le_mul_of_nonneg_left hh.le (by positivity)
  apply hc.trans
  calc
    R*((d m : ℝ)/(m : ℝ))^2 <
        (B m/(d m : ℝ)^2)*((d m : ℝ)/(m : ℝ))^2 := by
      exact mul_lt_mul_of_pos_right hsharp (sq_pos_of_pos (div_pos hdm' hm'))
    _ = B m/(m : ℝ)^2 := by field_simp

/-- If minimizing layouts eventually have a contact of multiplicity m or m−1,
their normalized span has lower asymptotic coefficient at least the Bessel constant. -/
theorem normalized_span_eventually_lower_of_large_contact
    (h : ∀ᶠ m : ℕ in atTop, ∃ d : ℕ, ∃ u l : ℝ,
      m-1 ≤ d ∧ d ≤ m ∧ ContactRayleighBounds u l (l * minimalSpan m) d)
    {a : ℝ} (ha : a < 16 / HardEdge.firstBesselJ1Zero^2) :
    ∀ᶠ m : ℕ in atTop, a < minimalSpan m/(m : ℝ)^2 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hs (m : ℕ) : ∃ d : ℕ, ∃ u l : ℝ,
      N ≤ m → m-1 ≤ d ∧ d ≤ m ∧ ContactRayleighBounds u l (l * minimalSpan m) d := by
    by_cases hm : N ≤ m
    · obtain ⟨d, u, l, hd⟩ := hN m hm
      exact ⟨d, u, l, fun _ => hd⟩
    · exact ⟨0, 0, 0, fun h' => False.elim (hm h')⟩
  choose d u l hs using hs
  apply sharp_lower_of_contact_sequences (d := d) (u := u) (l := l) (B := minimalSpan) _ _ ha
  · filter_upwards [eventually_ge_atTop N] with m hm
    exact ⟨(hs m hm).1, (hs m hm).2.1⟩
  · filter_upwards [eventually_ge_atTop N] with m hm
    exact (hs m hm).2.2

/-- The exact lower limit follows once the large-contact classification is available. -/
theorem normalized_span_liminf_of_large_contact
    (h : ∀ᶠ m : ℕ in atTop, ∃ d : ℕ, ∃ u l : ℝ,
      m-1 ≤ d ∧ d ≤ m ∧ ContactRayleighBounds u l (l * minimalSpan m) d) :
    16 / HardEdge.firstBesselJ1Zero^2 ≤
      liminf (fun m : ℕ => minimalSpan m/(m : ℝ)^2) atTop := by
  have hpos := HardEdge.firstBesselJ1Zero_isLeast.1.1
  have hl := normalized_span_eventually_lower_of_large_contact h
    (a := 0) (by positivity : 0 < 16 / HardEdge.firstBesselJ1Zero^2)
  have hu : ∀ᶠ m : ℕ in atTop, minimalSpan m/(m : ℝ)^2 ≤ 200000 := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hn : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < (m : ℝ)))).2
    apply le_trans (center_span_bounds m hm).2
    nlinarith only [hn]
  apply (le_liminf_iff' (isCoboundedUnder_ge_of_eventually_le atTop hu)
    (show atTop.IsBoundedUnder (· ≥ ·) (fun m : ℕ => minimalSpan m/(m : ℝ)^2) from
      ⟨0, hl.mono fun _ hm => hm.le⟩)).2
  intro a ha
  exact (normalized_span_eventually_lower_of_large_contact h ha).mono fun _ hm => hm.le

/-- A cluster of double contacts in a limiting layout supplies the Rayleigh
bounds used in the asymptotic transfer. -/
theorem ContactLimit.rayleigh_bounds_of_cluster {m d : ℕ} (L : ContactLimit m)
    (hp : ∀ i, 0 < L.p i) (ha : Function.Injective L.a) {q : ℝ} (hq : 0 < q) (hd : d ≤ m)
    (hjet : ∀ j < 2*d, iteratedDeriv j (contact L.p L.a L.C) q = 0) :
    ContactRayleighBounds (L.C*q^2) q (q*minimalSpan m) d := by
  refine ⟨by positivity [L.C_pos], hq, ?_⟩
  intro P hP hdeg
  have hd' : d ≤ Fintype.card (Fin m) := by simpa using hd
  simpa only [mul_one] using contact_rayleigh_bounds L.p L.a hp ha L.C_pos hq hd' hjet
    (fun i => (L.sites_Icc i).1) (fun i => (L.sites_Icc i).2) P hP hdeg

end ResetSpan
