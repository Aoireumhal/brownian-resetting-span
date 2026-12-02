import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Complex Metric Set
namespace ResetSpan

private theorem unitFactor (t : ℝ) (z : ℂ) (hz : ‖z‖=1) :
    ‖1+(t:ℂ)*z‖ = ‖z+(t:ℂ)‖ := by
  have he : z.re*z.re + z.im*z.im = 1 := by
    simpa [← Complex.sq_norm,hz] using (Complex.normSq_apply z).symm
  have hpow : ‖1+(t:ℂ)*z‖^2 = ‖z+(t:ℂ)‖^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [congrArg (fun y : ℝ => t^2*y) he]
  nlinarith [norm_nonneg (1+(t:ℂ)*z),norm_nonneg (z+(t:ℂ))]

/-- A finite Blaschke bound at the center. Only real roots -t in (-1,0) are needed. -/
theorem diskProduct :
    ∀ (xs : List ℝ), xs.Nodup → (∀ t ∈ xs, 0 < t ∧ t < 1) →
    ∀ (f : ℂ → ℂ) (M : ℝ), Differentiable ℂ f →
    (∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ M) → (∀ t ∈ xs, f (-(t:ℂ)) = 0) →
    ‖f 0‖ ≤ M * xs.prod
  | [],_,_,f,M,hf,hbound,_ => by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := f) 0
      (c := 0) (R := 1) zero_lt_one hf.diffContOnCl
      (fun z hz => hbound z (by simpa [Metric.mem_sphere,dist_zero_right] using hz))
    simpa using h
  | t::xs,hn,hr,f,M,hf,hbound,hroot => by
    have ht := hr t (by simp)
    have ht0 := hroot t (by simp)
    let g := fun z : ℂ => (1+(t:ℂ)*z)*dslope f (-(t:ℂ)) z
    have dl : Differentiable ℂ (fun z : ℂ => 1+(t:ℂ)*z) := by fun_prop
    have dg : Differentiable ℂ g := fun z =>
      (dl z).mul
        ((hf.analyticAt z).dslope (-(t:ℂ))).differentiableAt
    have hformula (z : ℂ) (hnz : z ≠ -(t:ℂ)) :
        g z = (1+(t:ℂ)*z) * (f z/(z+(t:ℂ))) := by
      simp [g,dslope_of_ne f hnz,slope_def_field,ht0]
    have hn' := List.nodup_cons.mp hn
    have hg (z : ℂ) (hz : ‖z‖=1) : ‖g z‖ ≤ M := by
      have hne : z ≠ -(t:ℂ) := by
        rintro rfl
        simp [abs_of_pos ht.1] at hz
        linarith [ht.2]
      have hden : z+(t:ℂ) ≠ 0 := by intro he; apply hne; linear_combination he
      rw [hformula z hne,norm_mul,norm_div,unitFactor t z hz]
      calc ‖z+(t:ℂ)‖ * (‖f z‖ / ‖z+(t:ℂ)‖) = ‖f z‖ := by field_simp
           _ ≤ M := hbound z hz
    have hgzero (u : ℝ) (hu : u ∈ xs) : g (-(u:ℂ)) = 0 := by
      have hut : u ≠ t := by rintro rfl; exact hn'.1 hu
      have hne : -(u:ℂ) ≠ -(t:ℂ) := by exact fun he => hut (Complex.ofReal_injective (neg_injective he))
      simp [hformula _ hne,hroot u (List.mem_cons_of_mem _ hu)]
    have h := diskProduct xs hn'.2 (fun u hu => hr u (List.mem_cons_of_mem _ hu)) g M dg hg hgzero
    have hne : (0:ℂ) ≠ -(t:ℂ) := by simpa using ht.1.ne'
    rw [hformula 0 hne] at h
    simp [norm_div,abs_of_pos ht.1] at h
    rw [div_le_iff₀ ht.1] at h
    simpa [List.prod_cons,mul_comm,mul_left_comm,mul_assoc] using h
end ResetSpan
