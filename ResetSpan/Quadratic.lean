import ResetSpan.Disk
import ResetSpan.Target
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange

noncomputable section
namespace ResetSpan
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A bound on the sum of the positive square-root rates sharing a single global optimum. -/
theorem sum_rates_le (p a : ι → ℝ) (hp : ∀ i, 0 < p i) {l C : ℝ}
    (hl : 0 < l) (hal : ∀ i, l ≤ a i) (hc : 0 ≤ C)
    (hreal : ∀ t, 0 ≤ t → (1+C*t^2)*laplace p a t ≤ 1)
    {m : ℕ} (x : Fin m → ℝ) (hord : StrictMono x) (hx : ∀ i, 0 < x i)
    (hpair : ∀ i, contact p a C (x i) = 0 ∧ jet p a C 1 (x i) = 0) :
    l*(∑ i,x i) ≤ 6*Real.log 16 := by
  let S := 6/l
  have hS : 0 < S := div_pos (by norm_num) hl
  have hlS : l*S=6 := by dsimp [S]; field_simp
  let t := fun i : Fin m => 1-x i/S
  have ht (i) : 0 < t i ∧ t i < 1 := by
    have h := stationary_location p a hp hl hal hc (hx i) (hpair i).2
    have hlt : x i < S := (lt_of_mul_lt_mul_left (by linarith : l*x i < l*S) hl.le)
    exact ⟨sub_pos.mpr ((div_lt_one hS).mpr hlt),sub_lt_self _ (div_pos (hx _) hS)⟩
  have hnod : (List.ofFn t).Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j hij
    apply hord.injective
    dsimp [t] at hij
    exact (div_left_inj₀ hS.ne').mp (by linarith)
  have hzero (i) : diskError p a C S (-(t i:ℂ))=0 := by
    have harg : (S:ℂ)*(1+ -(t i:ℂ))=(x i:ℂ) := by
      norm_cast
      dsimp [t]
      field_simp
      <;> ring
    unfold diskError
    rw [harg,complexLap_real]
    have h := (hpair i).1
    unfold contact at h
    have he : (1+C*x i^2)*laplace p a (x i)=1 := by linarith
    have he' : (1+(C:ℂ)*(x i:ℂ)^2)*(laplace p a (x i):ℂ)=1 := by exact_mod_cast he
    rw [he',sub_self,mul_zero]
  have hd := diskProduct (List.ofFn t) hnod (fun v hv => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact ht i) (diskError p a C S) 8 (disk_differentiable p a C S)
    (disk_norm p a (fun i => (hp i).le) hc hS hreal)
    (fun v hv => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv; exact hzero i)
  have hcenter := disk_at_center p a (fun i => (hp i).le) hc hS hal hlS hreal
  rw [List.prod_ofFn] at hd
  have hprod : ∏ i, t i ≤ Real.exp (-(∑ i,x i)/S) := by
    rw [neg_div,Finset.sum_div,← Finset.sum_neg_distrib,Real.exp_sum]
    apply Finset.prod_le_prod₀ (fun i _ => (ht i).1.le)
    intro i _
    dsimp [t]
    linarith [Real.add_one_le_exp (-(x i/S))]
  have he : Real.exp ((∑ i,x i)/S) ≤ 16 := by
    rw [neg_div,Real.exp_neg] at hprod
    have hh : (1:ℝ)/16 ≤ (Real.exp ((∑ i,x i)/S))⁻¹ := by linarith
    have hh' := (le_div_iff₀ (Real.exp_pos ((∑ i,x i)/S))).mp (show (1:ℝ)/16 ≤ 1 / Real.exp ((∑ i,x i)/S) by simpa using hh)
    linarith
  have hf := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<16)).mpr he
  have hg := mul_le_mul_of_nonneg_left ((div_le_iff₀ hS).mp hf) hl.le
  nlinarith only [hg, congrArg (fun v : ℝ => v*Real.log 16) hlS]

/-- Rolle's theorem applied just to the prefix ending at a specified minimizer. -/
theorem prefix_rate_ge (p a : ι → ℝ) (hp : ∀ i, 0 < p i) (ha : ∀ i, 0 < a i)
    {B C : ℝ} (hab : ∀ i, a i ≤ B) (hc : 0 ≤ C) (h0 : contact p a C 0 = 0)
    {m : ℕ} (x : Fin m → ℝ) (hord : StrictMono x) (hx : ∀ i, 0 < x i)
    (hpair : ∀ i, contact p a C (x i)=0 ∧ jet p a C 1 (x i)=0) (j : Fin m) :
    ((j.val:ℝ)+1)/2 ≤ B*x j := by
  by_contra! hsmall
  let n := j.val
  let e : Fin (n+1) → Fin m := fun i => i.castLE (Nat.succ_le_of_lt j.isLt)
  have hb : 0 < B := (ha (Classical.arbitrary ι)).trans_le (hab _)
  let u : ℝ := ((n:ℝ)+1)/(2*B)
  have hu (i : Fin (n+1)) : x (e i) < u := by
    have hle : e i ≤ j := by change i.val ≤ j.val; have := i.isLt; dsimp [n] at this; omega
    apply (lt_div_iff₀ (by positivity : 0<2*B)).mpr
    dsimp [n]
    nlinarith [mul_le_mul_of_nonneg_left (hord.monotone hle) hb.le]
  have hroots := doubleRolle (contact_deriv p a ha C) (n+1) h0
    (sortedChain (fun i => x (e i)) (fun _ _ ih => hord (show e _ < e _ from ih))
      (fun i => hx (e i)) hu (fun i => hpair (e i)))
  have hc' : Chain (fun z => jet p a C 1 z = 0) 0 u ((2*n+1)+1) := by
    convert hroots using 1 <;> omega
  obtain ⟨z,hz,hzu,hzero⟩ := iterateRolle _ (jet_deriv p a C) (2*n+1) 1 hc'
  have hz' : jet p a C (2*(n+1)) z = 0 := by
    rwa [show 2*(n+1) = 1+(2*n+1) by omega]
  have hzB := (lt_div_iff₀ (by positivity : 0<2*B)).mp hzu
  have hsqr : Real.sqrt (2*(n+1):ℕ) ≤ 3*((n:ℝ)+1)/2 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · push_cast
      nlinarith [sq_nonneg (n:ℝ)]
  have hg : Real.sqrt (2*(n+1):ℕ) ≤ (2*(n+1):ℕ)-B*z := by
    push_cast at hsqr ⊢
    linarith
  exact (highJet_pos p a hp ha hab hc hz.le (n+1) hg).ne' hz'

private theorem sum_one_to (m : ℕ) :
    (∑ i : Fin m, ((i.val:ℝ)+1)) = (m:ℝ)*(m+1)/2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
    ring

theorem quadratic_span_of_minimizers (p a : ι → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i,p i=1)
    {l B : ℝ} (hl : 0 < l) (hal : ∀ i, l ≤ a i) (hab : ∀ i, a i ≤ B)
    {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (ho : StrictMono x) (hx : ∀ i, 0 < x i)
    (hmin : ∀ i y, 0 < y → meanTime p a (x i) ≤ meanTime p a y) :
    (m:ℝ)*(m+1)/(24*Real.log 16) ≤ B/l := by
  let j : Fin m := ⟨0,hm⟩
  let C := meanTime p a (x j)
  have ha := fun i => hl.trans_le (hal i)
  have hc : 0 < C := div_pos (sub_pos.mpr (laplace_lt_one p a hp ha hs (hx j)))
    (mul_pos (sq_pos_of_pos (hx j)) (laplace_pos p a hp _))
  have hpair (i) := zero_pair_of_minimum p a hp ha (hmin j) (hx i)
    (le_antisymm (hmin j _ (hx i)) (hmin i _ (hx j)))
  have h0 : contact p a C 0 = 0 := by simp [contact,laplace,hs]
  have hreal (q : ℝ) (hq : 0 ≤ q) : (1+C*q^2)*laplace p a q ≤ 1 := by
    rcases hq.eq_or_lt with h | h
    · subst q; simp [laplace,hs]
    · have ht := (level_nonpos_iff h (laplace_pos p a hp _)).mpr (hmin j _ h)
      exact sub_nonpos.mp ht
  have ht := sum_rates_le p a hp hl hal hc.le hreal x ho hx hpair
  have hz := Finset.sum_le_sum (s := Finset.univ) (fun i _ => prefix_rate_ge p a hp ha hab hc.le h0 x ho hx hpair i)
  rw [← Finset.sum_div,sum_one_to,← Finset.mul_sum] at hz
  have hb := (ha (Classical.arbitrary ι)).trans_le (hab _)
  have logpos : 0 < Real.log 16 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hz hl.le,mul_le_mul_of_nonneg_left ht hb.le]

theorem quadratic_feasible_lower {m : ℕ} (hm : 0 < m) {B : ℝ} (h : feasible m B) :
    (m:ℝ)*(m+1)/(24*Real.log 16) ≤ B := by
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨p,a,r,_,hab,hp,hs,ho,hr,hopt⟩ := h
  have ht := quadratic_span_of_minimizers p a hp hs zero_lt_one (fun i => (hab i).1) (fun i => (hab i).2)
    hm (fun i => Real.sqrt (r i)) (fun i j hij => Real.sqrt_lt_sqrt (hr i).le (ho hij))
    (fun i => Real.sqrt_pos.mpr (hr i)) (fun i y hy => by
      simpa only [timeAtRate,Real.sqrt_sq hy.le] using hopt i (y^2) (sq_pos_of_pos hy))
  simpa using ht

theorem quadratic_infimum_lower {m : ℕ} (hm : 0 < m) (hn : {B | feasible m B}.Nonempty) :
    (m:ℝ)*(m+1)/(24*Real.log 16) ≤ minimalSpan m :=
  le_csInf hn fun _ h => quadratic_feasible_lower hm h
end ResetSpan
