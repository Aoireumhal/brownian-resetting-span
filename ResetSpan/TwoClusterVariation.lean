import ResetSpan.TwoClusterPathData
import ResetSpan.ContactSecondVariation
import ResetSpan.ContactOrientation
import ResetSpan.AtomIdent

/-! From mixed derivatives at the two centers to the sign of the outermost site's acceleration. -/

noncomputable section
open Filter Finset
open scoped Topology
namespace ResetSpan.Newton
namespace TwoClusterPath

variable {m : ℕ} {p a : Fin (m+1) → ℝ} {b : Fin 2 → ℕ} {c : Fin 2 → ℝ} {C : ℝ}

private theorem stationary_of_even {f : ℝ → ℝ} (hf : ContDiffAt ℝ ⊤ f 0)
    (he : (fun x => f (-x)) =ᶠ[𝓝 0] f) :
    StationaryJet f (f 0) (iteratedDeriv 2 f 0) := by
  refine ⟨hf.of_le (by simp),rfl,?_,rfl⟩
  have h := (hf.differentiableAt (by simp)).hasDerivAt
  have hneg := h.comp_of_eq 0 ((hasDerivAt_id (0:ℝ)).neg) (by simp)
  have h' := hneg.deriv
  change deriv (fun x => f (-x)) 0 = deriv f 0 * (-1) at h'
  rw [he.deriv_eq] at h'
  linarith

def massAccel (W : TwoClusterPath p a b c C) (j : Fin (m+1)) :=
  iteratedDeriv 2 (fun t => W.mass t j) 0

def siteAccel (W : TwoClusterPath p a b c C) (j : Fin (m+1)) :=
  iteratedDeriv 2 (fun t => W.site t j) 0

def centerAccel (W : TwoClusterPath p a b c C) (i : Fin 2) :=
  iteratedDeriv 2 (fun t => W.center t i) 0

private theorem mass_stationary (W : TwoClusterPath p a b c C) (j : Fin (m+1)) :
    StationaryJet (fun t => W.mass t j) (p j) (W.massAccel j) := by
  have h := stationary_of_even ((contDiff_apply ℝ _ j).contDiffAt.comp 0 W.mass_smooth)
    (W.locally_even.mono (fun t h => congrFun h.1 j))
  change StationaryJet (fun t => W.mass t j) (W.mass 0 j) (W.massAccel j) at h
  rw [W.mass0] at h
  exact h

private theorem site_stationary (W : TwoClusterPath p a b c C) (j : Fin (m+1)) :
    StationaryJet (fun t => W.site t j) (a j) (W.siteAccel j) := by
  have h := stationary_of_even ((contDiff_apply ℝ _ j).contDiffAt.comp 0 W.site_smooth)
    (W.locally_even.mono (fun t h => congrFun h.2.1 j))
  change StationaryJet (fun t => W.site t j) (W.site 0 j) (W.siteAccel j) at h
  rw [W.site0] at h
  exact h

private theorem center_stationary (W : TwoClusterPath p a b c C) (i : Fin 2) :
    StationaryJet (fun t => W.center t i) (c i) (W.centerAccel i) := by
  have h := stationary_of_even ((contDiff_apply ℝ _ i).contDiffAt.comp 0 W.center_smooth)
    (W.locally_even.mono (fun t h => congrFun h.2.2 i))
  change StationaryJet (fun t => W.center t i) (W.center 0 i) (W.centerAccel i) at h
  rw [W.center0] at h
  exact h

private theorem first_site_fixed (W : TwoClusterPath p a b c C) : W.siteAccel 0=0 := by
  unfold siteAccel
  rw [funext W.fixed]
  exact (StationaryJet.const _).accel

private theorem sum_mass_accel (W : TwoClusterPath p a b c C) : ∑ j,W.massAccel j=0 := by
  have h := (StationaryJet.sum W.mass_stationary).accel
  have he : (fun t => ∑ j,W.mass t j) =ᶠ[𝓝 0] (fun _ => (1:ℝ)) := W.normalized
  rw [he.iteratedDeriv_eq,(StationaryJet.const 1).accel] at h
  exact h.symm

private theorem centered_acceleration (W : TwoClusterPath p a b c C) (i : Fin 2)
    (ha : ∀ j,0<a j) (x : ℝ) :
    iteratedDeriv 2 (fun t => contact (W.mass t) (W.site t) C (W.center t i+x)) 0 =
    (1+C*(c i+x)^2)*laplaceVariation p a W.massAccel W.siteAccel (c i+x) +
      W.centerAccel i * deriv (contact p a C) (c i+x) := by
  simpa only [add_zero] using stationary_contact_second C W.mass_stationary W.site_stationary
    ((W.center_stationary i).add (StationaryJet.const x)) ha

private theorem product_jet {f g : ℝ → ℝ} {q : ℝ} {n : ℕ}
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    (h : ∀ j<n,iteratedDeriv j g q=0) :
    iteratedDeriv n (f*g) q=f q*iteratedDeriv n g q := by
  rw [iteratedDeriv_mul (hf.of_le (by simp)).contDiffAt (hg.of_le (by simp)).contDiffAt,
      sum_eq_single 0]
  · simp
  · intro j hj hj0
    rw [h (n-j) (by have := mem_range.mp hj; omega),mul_zero]
  · simp

private theorem centered_row (W : TwoClusterPath p a b c C) (i : Fin 2)
    (ha : ∀ j,0<a j) (hjet : ∀ j<2*b i, iteratedDeriv j (contact p a C) (c i)=0)
    (n : ℕ) (hn : n+1<2*b i)
    (h : ∀ j<n,iteratedDeriv j (laplaceVariation p a W.massAccel W.siteAccel) (c i)=0) :
    iteratedDeriv n (fun x => iteratedDeriv 2
      (fun t => contact (W.mass t) (W.site t) C (W.center t i+x)) 0) 0 =
      (1+C*(c i)^2)*iteratedDeriv n (laplaceVariation p a W.massAccel W.siteAccel) (c i) := by
  let f := contact p a C
  let H := laplaceVariation p a W.massAccel W.siteAccel
  let D := fun q : ℝ => 1+C*q^2
  have hf : ContDiff ℝ ⊤ f := by unfold f contact laplace; fun_prop
  have hH : ContDiff ℝ ⊤ H := by unfold H laplaceVariation; fun_prop
  have hD : ContDiff ℝ ⊤ D := by unfold D; fun_prop
  let F := D*H + (fun q => W.centerAccel i*deriv f q)
  have hF : (fun x => iteratedDeriv 2 (fun t => contact (W.mass t) (W.site t) C (W.center t i+x)) 0)
      = fun x => F (c i+x) := funext (W.centered_acceleration i ha)
  rw [hF,iteratedDeriv_comp_const_add]
  simp only [add_zero]
  change iteratedDeriv n (D*H + (fun q => W.centerAccel i*deriv f q)) (c i) = _
  have hs : ContDiff ℝ n (fun q => W.centerAccel i*deriv f q) :=
    contDiff_const.mul ((hf.of_le (by simp) : ContDiff ℝ (↑n + 1) f).deriv')
  have hDH : ContDiffAt ℝ n (D*H) (c i) := ((hD.mul hH).of_le (by simp)).contDiffAt
  rw [iteratedDeriv_add hDH hs.contDiffAt,
    product_jet hD hH h,iteratedDeriv_const_mul_field,← iteratedDeriv_succ',hjet _ hn,mul_zero,add_zero]

/-- Vanishing and orientation of the actual affine variation follow from the
retained mixed jets; the center motion drops out at these orders. -/
theorem variation_rows (W : TwoClusterPath p a b c C) (i : Fin 2)
    (ha : ∀ j,0<a j) (hjet : ∀ j<2*b i, iteratedDeriv j (contact p a C) (c i)=0)
    (hC : 0<C) (N : ℕ) (hN : N+1<2*b i)
    (hz : ∀ n<N, iteratedDeriv n (fun x => iteratedDeriv 2
      (fun t => contact (W.mass t) (W.site t) C (W.center t i+x)) 0) 0=0) :
    (∀ n<N, iteratedDeriv n (laplaceVariation p a W.massAccel W.siteAccel) (c i)=0) ∧
    iteratedDeriv N (fun x => iteratedDeriv 2
      (fun t => contact (W.mass t) (W.site t) C (W.center t i+x)) 0) 0 =
      (1+C*(c i)^2)*iteratedDeriv N (laplaceVariation p a W.massAccel W.siteAccel) (c i) := by
  have h : ∀ n<N,iteratedDeriv n (laplaceVariation p a W.massAccel W.siteAccel) (c i)=0 := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have he := W.centered_row i ha hjet n (by omega) (fun j hj => ih j hj (by omega))
      rw [hz n hn,eq_comm] at he
      exact (mul_eq_zero.mp he).resolve_left (by positivity)
  exact ⟨h,W.centered_row i ha hjet N hN h⟩

/-- If splitting the slow cluster leaves a positive last retained row, the
outermost site has strictly negative acceleration. -/
theorem outer_accel_negative (W : TwoClusterPath p a b c C)
    (hp : ∀ j,0<p j) (ha : StrictMono a) (ha0 : 0<a 0)
    (hcs : 0<c 0) (hcf : c 0<c 1) (hC : 0<C)
    (hslow : 2≤b 0) (hfast : 0<b 1) (hcount : b 0+b 1=m+1)
    (hjets : ∀ i j, j<2*b i → iteratedDeriv j (contact p a C) (c i)=0)
    (hsz : ∀ n<2*b 0-2,iteratedDeriv n (fun x => iteratedDeriv 2
      (fun t => contact (W.mass t) (W.site t) C (W.center t 0+x)) 0) 0=0)
    (hsp : 0 < iteratedDeriv (2*b 0-2) (fun x => iteratedDeriv 2
      (fun t => contact (W.mass t) (W.site t) C (W.center t 0+x)) 0) 0)
    (hfz : ∀ n≤2*b 1-2,iteratedDeriv n (fun x => iteratedDeriv 2
      (fun t => contact (W.mass t) (W.site t) C (W.center t 1+x)) 0) 0=0) :
    W.siteAccel (Fin.last m)<0 := by
  classical
  let S := (univ : Finset (Fin (m+1))).image a
  let D := S.erase (a 0)
  let w := Quadrature.atomCoeff a W.massAccel
  let v := Quadrature.atomCoeff a (fun j => -(p j)*W.siteAccel j)
  let H := laplaceVariation p a W.massAccel W.siteAccel
  have heq : H = affineExponential S w v := by
    funext x
    dsimp only [H,laplaceVariation,affineExponential]
    simp only [add_mul,sum_add_distrib,mul_assoc]
    dsimp only [w,v]
    rw [Quadrature.atomCoeff_sum,Quadrature.atomCoeff_sum,←sum_add_distrib]
    · apply sum_congr rfl; intro j _; ring
    all_goals intro j; exact mem_image_of_mem a (mem_univ _)
  have hapos (i : Fin (m+1)) : 0<a i := ha0.trans_le (ha.monotone (Fin.zero_le i))
  obtain ⟨ls,ps⟩ := W.variation_rows 0 hapos (hjets 0) hC (2*b 0-2) (by omega) hsz
  obtain ⟨lf,pf⟩ := W.variation_rows 1 hapos (hjets 1) hC (2*b 1-2) (by omega)
    (fun n hn => hfz n hn.le)
  rw [ps] at hsp
  have hstrict := pos_of_mul_pos_right hsp (by positivity)
  rw [hfz _ le_rfl] at pf
  have hfast0 := (mul_eq_zero.mp pf.symm).resolve_left (by positivity)
  let z := a (Fin.last m)
  have hin (j : Fin (m+1)) : a j∈S := mem_image_of_mem a (mem_univ _)
  have hne : a (Fin.last m) ≠ a 0 := fun hh => by
    have h := congrArg Fin.val (ha.injective hh)
    simp at h; omega
  have outside (x : ℝ) (hx : x∉D) : v x=0 := by
    by_cases hxa : x=a 0
    · subst x
      simp [v,Quadrature.atomCoeff_at _ _ ha.injective,W.first_site_fixed]
    · apply Quadrature.atomCoeff_zero
      rintro ⟨j,rfl⟩
      exact hx (mem_erase.mpr ⟨hxa,hin _⟩)
  have hcard : S.card=m+1 := by simp [S,card_image_of_injective _ ha.injective]
  have hdim : S.card+D.card=2*(b 0-2)+(2*b 1-2)+5 := by
    dsimp only [D]; rw [card_erase_of_mem (hin 0),hcard]; omega
  have h0 : affineExponential S w v 0=0 := by
    rw [← heq]
    simpa [H,laplaceVariation] using W.sum_mass_accel
  have hs' : ∀ j≤2*(b 0-2)+1,iteratedDeriv j (affineExponential S w v) (c 0)=0 := by
    rw [← heq]
    exact fun j hj => ls j (by omega)
  have hsp' : 0 < iteratedDeriv (2*(b 0-2)+2) (affineExponential S w v) (c 0) := by
    rw [←heq,show 2*(b 0-2)+2=2*b 0-2 by omega]
    exact hstrict
  have hf' : ∀ j≤2*b 1-2,iteratedDeriv j (affineExponential S w v) (c 1)=0 := by
    rw [← heq]
    intro j hj
    rcases lt_or_eq_of_le hj with h | rfl
    · exact lf _ h
    · exact hfast0
  have hv := two_cluster_outer_orientation S D w v (a:=z) (hin _) (by
    intro x hx; obtain ⟨j,_,rfl⟩ := mem_image.mp hx; exact ha.monotone (Fin.le_last _))
    (mem_erase.mpr ⟨hne,hin _⟩) outside hcs hcf (b 0-2) (2*b 1-2) hdim h0 hs' hsp' hf'
  change 0<Quadrature.atomCoeff a _ (a (Fin.last m)) at hv
  rw [Quadrature.atomCoeff_at _ _ ha.injective] at hv
  exact neg_of_mul_neg_right (by simpa only [neg_mul,neg_pos] using hv) (hp _).le

end TwoClusterPath
end ResetSpan.Newton
