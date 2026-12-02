import ResetSpan.SlowSplitJets
import ResetSpan.TwoClusterPathData

noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace ResetSpan.Newton
namespace TwoClusterPath

variable {m : ℕ} {p a : Fin (m+1) → ℝ} {b : Fin 2 → ℕ} {c : Fin 2 → ℝ} {C : ℝ}

/-- The local physical contact profile in the coordinates of the moving center. -/
def profile (W : TwoClusterPath p a b c C) (i : Fin 2) (t x : ℝ) : ℝ :=
  contact (W.mass t) (W.site t) C (W.center t i+x)

theorem profile_zero (W : TwoClusterPath p a b c C) (i : Fin 2) :
    W.profile i 0 = fun x => contact p a C (c i+x) := by
  funext x
  simp [profile,W.mass0,W.site0,W.center0]

theorem profile_leading_at_base (W : TwoClusterPath p a b c C) (i : Fin 2) (n : ℕ) :
    iteratedDeriv n (W.profile i 0) 0 = iteratedDeriv n (contact p a C) (c i) := by
  rw [W.profile_zero,iteratedDeriv_comp_const_add]
  simp

private theorem profile_factor (W : TwoClusterPath p a b c C)
    (ha : ∀ j, 0<a j) (i : Fin 2) (r : ℕ) (hr : 0<r)
    (hspacing : ∀ t : ℝ, twoClusterSpacing i t=t^r) :
    ∃ I : Set ℝ, IsOpen I ∧ (0:ℝ)∈I ∧
      ∃ H : ℝ→ℝ→ℝ, ContDiffOn ℝ ∞ H.uncurry (I×ˢuniv) ∧
        ∀ t∈I, ∀ x, W.profile i t x=(∏ j : Fin (b i),(x-t^r*centeredOffset j)^2)*H t x := by
  have hsite : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, 0<W.site t j := by
    apply eventually_all.mpr
    intro j
    have h : ContinuousAt (fun t => W.site t j) 0 :=
      (continuous_apply j).continuousAt.comp W.site_smooth.continuousAt
    exact h.tendsto.eventually (Ioi_mem_nhds (by simpa [W.site0] using ha j))
  have he : ∀ᶠ t in 𝓝 (0:ℝ),
      ContDiffAt ℝ ⊤ W.mass t ∧ ContDiffAt ℝ ⊤ W.site t ∧
        ContDiffAt ℝ ⊤ W.center t ∧ (∀ j, 0<W.site t j) ∧
        ∀ j : Fin (b i),
          let q := W.center t i + twoClusterSpacing i t*centeredOffset j
          contact (W.mass t) (W.site t) C q = 0 ∧
            jet (W.mass t) (W.site t) C 1 q = 0 := by
    filter_upwards [W.mass_smooth.eventually (by simp),W.site_smooth.eventually (by simp),
      W.center_smooth.eventually (by simp),hsite,W.double_roots] with t hM hA hC hP hR
    exact ⟨hM,hA,hC,hP,hR i⟩
  obtain ⟨ε,hε,hclose⟩ := Metric.eventually_nhds_iff.mp he
  let I := Metric.ball (0:ℝ) ε
  have hI : IsOpen I := Metric.isOpen_ball
  have hI0 : (0:ℝ)∈I := Metric.mem_ball_self hε
  have hSmooth : ContDiffOn ℝ ∞ (W.profile i).uncurry (I×ˢuniv) := by
    rintro ⟨t,x⟩ ht
    obtain ⟨hM,hA,hC,_,_⟩ := hclose (y:=t) ht.1
    have hM' : ContDiffAt ℝ ∞ (fun z : ℝ×ℝ => W.mass z.1) (t,x) :=
      (hM.of_le le_top).comp (t,x) contDiffAt_fst
    have hA' : ContDiffAt ℝ ∞ (fun z : ℝ×ℝ => W.site z.1) (t,x) :=
      (hA.of_le le_top).comp (t,x) contDiffAt_fst
    have hC' : ContDiffAt ℝ ∞ (fun z : ℝ×ℝ => W.center z.1) (t,x) :=
      (hC.of_le le_top).comp (t,x) contDiffAt_fst
    apply ContDiffAt.contDiffWithinAt
    change ContDiffAt ℝ ∞ (fun z : ℝ×ℝ =>
      contact (W.mass z.1) (W.site z.1) C (W.center z.1 i+z.2)) (t,x)
    unfold contact laplace
    fun_prop
  refine ⟨I,hI,hI0,extract_centered_split_factor hr hI hI0 (W.profile i) hSmooth ?_⟩
  intro t ht _ j
  obtain ⟨_,_,_,hPos,hR⟩ := hclose (y:=t) ht
  have hh := hR j
  dsimp only at hh
  rw [hspacing] at hh
  let y := t^r*centeredOffset j
  have hl := (contact_deriv (W.mass t) (W.site t) hPos C (W.center t i+y)).comp y
    ((hasDerivAt_id y).const_add (W.center t i))
  change HasDerivAt (W.profile i t) (jet (W.mass t) (W.site t) C 1 (W.center t i+y)*1) y at hl
  refine ⟨hh.1,?_⟩
  rw [hl.deriv,mul_one,hh.2]

/-- The slow second variation first appears in its last retained row,
and is strictly positive there. Cubic splitting gives zero in every fast row. -/
theorem contact_second_rows (W : TwoClusterPath p a b c C)
    (ha : ∀ j,0<a j) (hb : 2≤b 0) (hfast : 0<b 1)
    (hneg : iteratedDeriv (2*b 0) (contact p a C) (c 0)<0) :
    (∀ j<2*b 0-2,
      iteratedDeriv j (fun x => iteratedDeriv 2 (fun t => W.profile 0 t x) 0) 0=0) ∧
    (0 < iteratedDeriv (2*b 0-2) (fun x => iteratedDeriv 2 (fun t => W.profile 0 t x) 0) 0) ∧
    (∀ j≤2*b 1-2,
      iteratedDeriv j (fun x => iteratedDeriv 2 (fun t => W.profile 1 t x) 0) 0=0) := by
  obtain ⟨I,hI,hI0,H,hH,hfactor⟩ :=
    W.profile_factor ha 0 1 (by decide) (by simp [twoClusterSpacing])
  have hfactor' : ∀ t∈I, ∀ x,
      W.profile 0 t x=(∏ j : Fin (b 0),(x-t*centeredOffset j)^2)*H t x := by
    simpa only [pow_one] using hfactor
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rw [centered_slow_temporal_second hb hj.le hI hI0 _ _ hH hfactor',ite_eq_right hj.ne]
  · apply centered_slow_temporal_second_pos hb hI hI0 _ _ hH hfactor'
    rwa [W.profile_leading_at_base]
  · obtain ⟨J,hJ,hJ0,G,hG,hh⟩ :=
      W.profile_factor ha 1 3 (by decide) (by simp [twoClusterSpacing])
    intro j hj
    exact centered_fast_temporal_second_zero (by omega : j<2*b 1) hJ hJ0 _ _ hG hh

#print axioms contact_second_rows

end TwoClusterPath
end ResetSpan.Newton
