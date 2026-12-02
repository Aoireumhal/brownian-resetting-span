import ResetSpan.Main

/-! A stronger explicit constant for the Brownian resetting span. -/
noncomputable section
namespace ResetSpan
variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
private theorem disk_center_four_fifths (p a : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    {C S l : ℝ} (hc : 0 ≤ C) (hS : 0 < S) (hal : ∀ i, l ≤ a i) (hlS : l*S=6)
    (hreal : ∀ t, 0 ≤ t → (1+C*t^2)*laplace p a t ≤ 1) :
    (4/5 : ℝ) < ‖diskError p a C S 0‖ := by
  have hlap : laplace p a S ≤ Real.exp (-3)*laplace p a (S/2) := by
    simp only [laplace,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [show Real.exp (-3)*(p i*Real.exp (-a i*(S/2))) =
       p i * Real.exp (-3+ -a i*(S/2)) by rw [Real.exp_add]; ring]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (hal i) hS.le]
  have fourth : 4*Real.exp (-3) < 1/5 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    have lower : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have cubes := pow_lt_pow_left₀ lower (by norm_num : (0:ℝ) ≤ 2.718) (by decide : 3 ≠ 0)
    norm_num at cubes
    linarith only [cubes]
  have hnon : 0 ≤ laplace p a (S/2) := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le
  have hprod : (1+C*S^2)*laplace p a S ≤ 4*Real.exp (-3) := by
    calc
      _ ≤ (1+C*S^2)*(Real.exp (-3)*laplace p a (S/2)) :=
        mul_le_mul_of_nonneg_left hlap (by positivity)
      _ ≤ (4*(1+C*(S/2)^2))*(Real.exp (-3)*laplace p a (S/2)) := by
        apply mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg (Real.exp_pos _).le hnon)
      _ = (4*Real.exp (-3))*((1+C*(S/2)^2)*laplace p a (S/2)) := by ring
      _ ≤ (4*Real.exp (-3))*1 := mul_le_mul_of_nonneg_left (hreal _ (by linarith)) (by positivity)
      _ = _ := mul_one _
  have hd : diskError p a C S 0 = ((1-(1+C*S^2)*laplace p a S : ℝ):ℂ) := by
    simp [diskError,complexLap_real]
  rw [hd,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith only [hprod,fourth])]
  linarith only [hprod,fourth]

omit [Nonempty ι] in
private theorem center_disk_double_at (p a : ι → ℝ) (ha : ∀i,0<a i) {C S y : ℝ}
    (contactZero : contact p a C (S*(1+y))=0)
    (stationary : jet p a C 1 (S*(1+y))=0) :
    diskError p a C S (y:ℂ)=0 ∧ deriv (diskError p a C S) (y:ℂ)=0 := by
  let r := fun z : ℝ => (1+z)^2 * (-contact p a C (S*(1+z)))
  have realEq (z : ℝ) : diskError p a C S (z:ℂ)=(r z:ℂ) := by
    dsimp [diskError,r,contact]
    push_cast
    rw [←Complex.ofReal_one,←Complex.ofReal_add,←Complex.ofReal_mul,complexLap_real]
    push_cast
    ring
  constructor
  · rw [realEq];simp [r,contactZero]
  · have inner : HasDerivAt (fun z : ℝ => S*(1+z)) S y := by
      simpa using (((hasDerivAt_id y).const_add 1).const_mul S)
    have contactD := ((contact_deriv p a ha C _).comp y inner).neg
    have fac : DifferentiableAt ℝ (fun z : ℝ=>(1+z)^2) y := by fun_prop
    have realD : HasDerivAt r 0 y := by
      have innerD : HasDerivAt (fun z : ℝ => -contact p a C (S*(1+z))) 0 y := by
        simpa only [Function.comp_def,Pi.neg_def,stationary,zero_mul,neg_zero] using contactD
      have prod := fac.hasDerivAt.mul innerD
      change HasDerivAt r
        (deriv (fun z : ℝ => (1+z)^2) y * (-contact p a C (S*(1+y))) + (1+y)^2*0) y at prod
      simpa only [contactZero,neg_zero,mul_zero,add_zero] using prod
    have complexD := ((disk_differentiable p a C S (y:ℂ)).hasDerivAt).comp_ofReal
    have d0 := realD.ofReal_comp
    have identical : (fun z : ℝ => diskError p a C S (z:ℂ))=(fun z : ℝ=>(r z:ℂ)) := funext realEq
    rw [identical] at complexD
    simpa only [Complex.ofReal_zero] using complexD.unique d0

/-- Two Blaschke factors per optimum and the strengthened disk-center estimate. -/
private theorem sum_rates_log_ten (p a : ι → ℝ) (hp : ∀i,0<p i) {l C : ℝ}
    (hl : 0<l) (hal : ∀i,l≤a i) (hc : 0≤C)
    (hreal : ∀t,0≤t → (1+C*t^2)*laplace p a t≤1)
    {m : ℕ} (x : Fin m → ℝ) (ho : StrictMono x) (hx : ∀i,0<x i)
    (pairs : ∀i,contact p a C (x i)=0 ∧ jet p a C 1 (x i)=0) :
    l*(∑i,x i)≤3*Real.log 10 := by
  let S := 6/l
  have sp : 0<S := div_pos (by norm_num) hl
  have ls : l*S=6 := by dsimp [S];field_simp
  let t := fun i : Fin m => 1-x i/S
  have bounds (i) : 0<t i ∧ t i<1 := by
    have pos := stationary_location p a hp hl hal hc (hx i) (pairs i).2
    have before : x i<S := lt_of_mul_lt_mul_left (by linarith only [pos,ls] : l*x i<l*S) hl.le
    exact ⟨sub_pos.mpr ((div_lt_one sp).mpr before),sub_lt_self _ (div_pos (hx _) sp)⟩
  have nd : (List.ofFn t).Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j eq
    apply ho.injective
    dsimp [t] at eq
    exact (div_left_inj₀ sp.ne').mp (by linarith)
  have root (i : Fin m) : diskError p a C S (-(t i:ℂ))=0 ∧ deriv (diskError p a C S) (-(t i:ℂ))=0 := by
    have arg : S*(1+ -t i)=x i := by dsimp [t]; field_simp; ring
    have h := center_disk_double_at p a (fun j=>hl.trans_le (hal j)) (C:=C) (S:=S) (y:= -t i)
      (by rw [arg];exact (pairs i).1) (by rw [arg];exact (pairs i).2)
    simpa only [Complex.ofReal_neg] using h
  have disk := double_disk_product (List.ofFn t) nd (fun z hz=>by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz;exact bounds i)
    (diskError p a C S) 8 (disk_differentiable p a C S)
    (disk_norm p a (fun i=>(hp i).le) hc sp hreal)
    (fun z hz=>by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz;exact root i)
  rw [List.prod_ofFn] at disk
  have center := disk_center_four_fifths p a (fun i=>(hp i).le) hc sp hal ls hreal
  have prod : ∏i,t i≤Real.exp (-(∑i,x i)/S) := by
    rw [neg_div,Finset.sum_div,←Finset.sum_neg_distrib,Real.exp_sum]
    apply Finset.prod_le_prod₀ (fun i _=>(bounds i).1.le)
    intro i _
    dsimp [t]
    linarith only [Real.add_one_le_exp (-(x i/S))]
  have positive : 0≤∏i,t i := Finset.prod_nonneg (fun i _=>(bounds i).1.le)
  have squareBound := pow_le_pow_left₀ positive prod 2
  simp only [pow_two,←Real.exp_add] at squareBound
  have ex : 1/10≤Real.exp (-(2*(∑i,x i)/S)) := by
    rw [show -(2*(∑i,x i)/S)=(-(∑i,x i)/S)+(-(∑i,x i)/S) by ring]
    linarith only [center,disk,squareBound]
  rw [Real.exp_neg,←one_div] at ex
  have cap : Real.exp (2*(∑i,x i)/S)≤10 := by
    have h := (le_div_iff₀ (Real.exp_pos _)).mp ex
    linarith only [h]
  have log := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<10)).mpr cap
  have res := mul_le_mul_of_nonneg_left ((div_le_iff₀ sp).mp log) hl.le
  nlinarith only [res,congrArg (fun z : ℝ=>z*Real.log 10) ls]

/-- The aggregated sharp derivative thresholds and double-zero disk
budget force a quadratic lower bound for the spatial span. -/
private theorem span_of_minimizers_log_ten (p a : ι → ℝ) (hp : ∀ i, 0<p i) (hs : ∑ i,p i=1)
    {l B : ℝ} (hl : 0<l) (hal : ∀ i,l≤a i) (hab : ∀ i,a i≤B)
    {m : ℕ} (hm : 0<m) (x : Fin m → ℝ) (ho : StrictMono x) (hx : ∀ i,0<x i)
    (hmin : ∀ i y,0<y → meanTime p a (x i)≤meanTime p a y) :
    ((m:ℝ)*(m+1)-(m:ℝ)*Real.sqrt (m+1))/(3*Real.log 10)≤B/l := by
  let j : Fin m := ⟨0,hm⟩
  let C := meanTime p a (x j)
  have ha (i : ι) : 0<a i := hl.trans_le (hal i)
  have hc : 0<C := div_pos (sub_pos.mpr (laplace_lt_one p a hp ha hs (hx j)))
    (mul_pos (sq_pos_of_pos (hx j)) (laplace_pos p a hp _))
  have hpair (i) := zero_pair_of_minimum p a hp ha (hmin j) (hx i)
    (le_antisymm (hmin j _ (hx i)) (hmin i _ (hx j)))
  have h0 : contact p a C 0=0 := by simp [contact,laplace,hs]
  have hreal (q : ℝ) (hq : 0≤q) : (1+C*q^2)*laplace p a q≤1 := by
    rcases hq.eq_or_lt with h|h
    · subst q
      simp [laplace,hs]
    · exact sub_nonpos.mp ((level_nonpos_iff h (laplace_pos p a hp _)).mpr (hmin j _ h))
  have rate := sum_rates_log_ten p a hp hl hal hc.le hreal x ho hx hpair
  have prefixBound := summed_sharp_prefix p a hp ha hab hc.le h0 x ho hx hpair
  have hb := (ha (Classical.arbitrary ι)).trans_le (hab _)
  have logpos : 0<Real.log 10 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left prefixBound hl.le,mul_le_mul_of_nonneg_left rate hb.le]

private theorem feasible_lower_log_ten {m : ℕ} (hm : 0<m) {B : ℝ} (h : feasible m B) :
    ((m:ℝ)*(m+1)-(m:ℝ)*Real.sqrt (m+1))/(3*Real.log 10)≤B := by
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨p,a,r,_,hab,hp,hs,ho,hr,hopt⟩ := h
  have lower := span_of_minimizers_log_ten p a hp hs zero_lt_one
    (fun i => (hab i).1) (fun i => (hab i).2)
    hm (fun i => Real.sqrt (r i)) (fun i j hij => Real.sqrt_lt_sqrt (hr i).le (ho hij))
    (fun i => Real.sqrt_pos.mpr (hr i)) (fun i y hy => by
      simpa only [timeAtRate,Real.sqrt_sq hy.le] using hopt i (y^2) (sq_pos_of_pos hy))
  simpa using lower

private theorem infimum_lower_log_ten {m : ℕ} (hm : 0<m) (hn : {B | feasible m B}.Nonempty) :
    ((m:ℝ)*(m+1)-(m:ℝ)*Real.sqrt (m+1))/(3*Real.log 10)≤minimalSpan m :=
  le_csInf hn fun _ h => feasible_lower_log_ten hm h


/-- The stronger disk-center estimate yields the log-ten lower bound
for the least spatial span realizing all m optimal positive rates. -/
theorem minimalSpan_center_lower (m : ℕ) (hm : 2 ≤ m) :
    ((m:ℝ)*(m+1)-(m:ℝ)*Real.sqrt (m+1))/(3*Real.log 10) ≤ minimalSpan m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact infimum_lower_log_ten (by omega : 0 < k+1)
    ⟨_, quadratic_construction k (by omega)⟩

/-- Explicit two-sided span bounds using the improved lower coefficient. -/
theorem center_span_bounds (m : ℕ) (hm : 2 ≤ m) :
    ((m:ℝ)*(m+1)-(m:ℝ)*Real.sqrt (m+1))/(3*Real.log 10) ≤ minimalSpan m ∧
    minimalSpan m ≤ 200000*((m:ℝ)-1)^2 :=
  ⟨minimalSpan_center_lower m hm, (sharp_order_bounds m hm).2⟩

end ResetSpan
