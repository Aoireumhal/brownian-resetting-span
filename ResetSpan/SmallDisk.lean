import ResetSpan.CenterBound

open Complex

/-! A stronger explicit constant for the Brownian resetting span. -/
noncomputable section
namespace ResetSpan
variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
private theorem disk_center_nine_twentieths (p a : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    {C S l : ℝ} (hc : 0 ≤ C) (hS : 0 < S) (hal : ∀ i, l ≤ a i) (hlS : l*S=4)
    (hreal : ∀ t, 0 ≤ t → (1+C*t^2)*laplace p a t ≤ 1) :
    (9/20 : ℝ) < ‖diskError p a C S 0‖ := by
  have hlap : laplace p a S ≤ Real.exp (-2)*laplace p a (S/2) := by
    simp only [laplace,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [show Real.exp (-2)*(p i*Real.exp (-a i*(S/2))) =
       p i * Real.exp (-2+ -a i*(S/2)) by rw [Real.exp_add]; ring]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (hal i) hS.le]
  have fourth : 4*Real.exp (-2) < 11/20 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    have lower : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hsq : (2.718 : ℝ)^2 < (Real.exp 1)^2 := by gcongr
    have two : Real.exp 2 = (Real.exp 1)^2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [two]
    linarith only [hsq]
  have hnon : 0 ≤ laplace p a (S/2) := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le
  have hprod : (1+C*S^2)*laplace p a S ≤ 4*Real.exp (-2) := by
    calc
      _ ≤ (1+C*S^2)*(Real.exp (-2)*laplace p a (S/2)) :=
        mul_le_mul_of_nonneg_left hlap (by positivity)
      _ ≤ (4*(1+C*(S/2)^2))*(Real.exp (-2)*laplace p a (S/2)) := by
        apply mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg (Real.exp_pos _).le hnon)
      _ = (4*Real.exp (-2))*((1+C*(S/2)^2)*laplace p a (S/2)) := by ring
      _ ≤ (4*Real.exp (-2))*1 := mul_le_mul_of_nonneg_left (hreal _ (by linarith)) (by positivity)
      _ = _ := mul_one _
  have hd : diskError p a C S 0 = ((1-(1+C*S^2)*laplace p a S : ℝ):ℂ) := by
    simp [diskError,complexLap_real]
  rw [hd,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith only [hprod,fourth])]
  linarith only [hprod,fourth]

omit [Nonempty ι] in
private theorem small_disk_norm (p a : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    {C S l : ℝ} (hc : 0 ≤ C) (hS : 0 < S)
    (hal : ∀ i,l≤a i) (ls : l*S=4)
    (hreal : ∀ t, 0 ≤ t → (1+C*t^2)*laplace p a t ≤ 1) (w : ℂ) (hw : ‖w‖=1) :
    ‖diskError p a C S w‖ ≤ 11/2 := by
  let x : ℂ := 1+w
  let z : ℂ := (S:ℂ)*x
  have ns : ‖x‖^2 = 2*x.re := by
    have hgeometry : w.re*w.re+w.im*w.im=1 := by
      simpa [← Complex.sq_norm,hw] using (Complex.normSq_apply w).symm
    simp [x,Complex.sq_norm,Complex.normSq_apply]
    linarith
  have hxr : 0 ≤ x.re := by nlinarith [sq_nonneg ‖x‖]
  have nx : ‖x‖ ≤ 2 := calc
    ‖1+w‖ ≤ ‖(1:ℂ)‖+‖w‖ := norm_add_le _ _
    _ = 2 := by simp [hw]; norm_num
  have ns4 : ‖x‖^2 ≤ 4 := by nlinarith [norm_nonneg x,sq_nonneg (2-‖x‖)]
  have zr : z.re = S*x.re := by simp [z,Complex.mul_re]
  have zn : ‖z‖ = S*‖x‖ := by simp [z,abs_of_pos hS]
  have hcompare : ‖x‖^2*(1+C*‖z‖^2) ≤ 4*(1+C*z.re^2) := by
    rw [zr,zn]
    nlinarith only [ns4, congrArg (fun t : ℝ => C * S^2 * t^2) ns]
  have hpos : 0 ≤ laplace p a z.re := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le
  have hfactor : ‖1+(C:ℂ)*z^2‖ ≤ 1+C*‖z‖^2 := by
    calc ‖1+(C:ℂ)*z^2‖ ≤ ‖(1:ℂ)‖+‖(C:ℂ)*z^2‖ := norm_add_le _ _
         _ = _ := by rw [Complex.norm_mul]; simp [norm_pow, abs_of_nonneg hc]
  have main : ‖diskError p a C S w‖ ≤ ‖x‖^2 + (‖x‖^2*(1+C*‖z‖^2))*laplace p a z.re := by
    change ‖x^2*(1-(1+(C:ℂ)*z^2)*complexLap p a z)‖ ≤ _
    rw [norm_mul,norm_pow]
    calc
      _ ≤ ‖x‖^2 * (1+‖1+(C:ℂ)*z^2‖*‖complexLap p a z‖) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        have h := norm_sub_le (1:ℂ) ((1+(C:ℂ)*z^2)*complexLap p a z)
        rw [norm_one, norm_mul] at h
        exact h
      _ ≤ ‖x‖^2 * (1+(1+C*‖z‖^2)*laplace p a z.re) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (le_refl 1)
          (mul_le_mul hfactor (complexLap_norm p a hp z) (norm_nonneg _) (by positivity))) (sq_nonneg _)
      _ = _ := by ring
  set t : ℝ := ‖x‖^2 with ht
  have hzre : z.re = S*t/2 := by rw [zr,ns]; ring
  have hzpos : 0 ≤ z.re := by rw [zr]; positivity
  by_cases small : t ≤ 1
  · linarith only [main,small,mul_le_mul_of_nonneg_right hcompare hpos,hreal z.re hzpos]
  have t1 : 1 ≤ t := le_of_lt (lt_of_not_ge small)
  have t0 : 0 ≤ t := zero_le_one.trans t1
  have hf : laplace p a z.re ≤ Real.exp (-2*(t-1))*laplace p a (S/2) := by
    simp only [laplace,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [show Real.exp (-2*(t-1))*(p i*Real.exp (-a i*(S/2))) =
       p i * Real.exp (-2*(t-1) + -a i*(S/2)) by rw [Real.exp_add]; ring]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    apply Real.exp_le_exp.mpr
    rw [hzre]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hal i) hS.le)
      (sub_nonneg.mpr t1)
    nlinarith only [h,congrArg (fun z : ℝ => z*(t-1)) ls]
  have hg : t*(1+C*‖z‖^2) ≤ 4*t^2*(1+C*(S/2)^2) := by
    rw [zn]
    simp only [mul_pow,← ht]
    nlinarith only [mul_nonneg t0 (sub_nonneg.mpr t1),t0]
  have ep : 0 ≤ Real.exp (-2*(t-1)) := (Real.exp_pos _).le
  have lap0 : 0 ≤ laplace p a (S/2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le
  have bound : ‖diskError p a C S w‖ ≤ t+4*t^2*Real.exp (-2*(t-1)) := by
    refine main.trans (add_le_add_right ?_ _)
    calc
      _ ≤ (4*t^2*(1+C*(S/2)^2))*(Real.exp (-2*(t-1))*laplace p a (S/2)) :=
        mul_le_mul hg hf hpos (by positivity)
      _ = (4*t^2*Real.exp (-2*(t-1)))*((1+C*(S/2)^2)*laplace p a (S/2)) := by ring
      _ ≤ (4*t^2*Real.exp (-2*(t-1)))*1 :=
        mul_le_mul_of_nonneg_left (hreal _ (by positivity)) (by positivity)
      _ = _ := mul_one _
  have decreasing (v : ℝ) (hv : 1 ≤ v) (hvt : v ≤ t) :
      t^2*Real.exp (-2*(t-1)) ≤ v^2*Real.exp (-2*(v-1)) := by
    have htv : t ≤ v*Real.exp (t-v) := by
      calc t ≤ v*(1+(t-v)) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hvt)]
           _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp (t-v)) (by linarith)
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t0 htv 2) ep
    refine hb.trans_eq ?_
    rw [mul_pow,← Real.exp_nat_mul]
    push_cast
    rw [mul_assoc,← Real.exp_add]
    congr 2; ring
  have e1 : (27/10:ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have e2 : (729/100:ℝ) < Real.exp 2 := by
    have h := pow_lt_pow_left₀ e1 (by norm_num) (by decide : 2 ≠ 0)
    rw [← Real.exp_nat_mul] at h
    norm_num at h ⊢
    exact h
  have e4 : (53:ℝ) < Real.exp 4 := by
    have h := pow_lt_pow_left₀ e2 (by norm_num) (by decide : 2 ≠ 0)
    rw [← Real.exp_nat_mul] at h
    norm_num at h ⊢
    linarith only [h]
  rw [neg_mul, mul_assoc] at bound
  by_cases t15 : t ≤ 3/2
  · have h := decreasing 1 (by norm_num) t1
    norm_num at h
    linarith only [bound,t15,h]
  by_cases t2 : t ≤ 2
  · have h := decreasing (3/2) (by norm_num) (by linarith)
    norm_num at h
    have h' : Real.exp (-1) ≤ 10/27 := by
      rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
      linarith only [e1]
    linarith only [bound,t2,h,h']
  by_cases t3 : t ≤ 3
  · have h := decreasing 2 (by norm_num) (by linarith)
    norm_num at h
    have h' : Real.exp (-2) ≤ 100/729 := by
      rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
      linarith only [e2]
    linarith only [bound,t3,h,h']
  · have h := decreasing 3 (by norm_num) (by linarith)
    norm_num at h
    have h' : Real.exp (-4) ≤ 1/53 := by
      rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
      linarith only [e4]
    linarith only [bound,ns4,h,h']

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

/-- A product inequality for the full ordered set of doubly attained contacts. -/
theorem small_disk_contact_product (p a : ι → ℝ) (hp : ∀i,0<p i) {l C : ℝ}
    (hl : 0<l) (hal : ∀i,l≤a i) (hc : 0≤C)
    (hreal : ∀t,0≤t → (1+C*t^2)*laplace p a t≤1)
    {m : ℕ} (x : Fin m → ℝ) (ho : StrictMono x) (hx : ∀i,0<x i)
    (pairs : ∀i,contact p a C (x i)=0 ∧ jet p a C 1 (x i)=0) :
    (9/110:ℝ) ≤ (∏ i, (1-l*x i/4))^2 := by
  let S := 4/l
  have sp : 0<S := div_pos (by norm_num) hl
  have ls : l*S=4 := by dsimp [S];field_simp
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
    (diskError p a C S) (11/2) (disk_differentiable p a C S)
    (small_disk_norm p a (fun i=>(hp i).le) hc sp hal ls hreal)
    (fun z hz=>by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz;exact root i)
  rw [List.prod_ofFn] at disk
  have center := disk_center_nine_twentieths p a (fun i=>(hp i).le) hc sp hal ls hreal
  have tt (i : Fin m) : t i=1-l*x i/4 := by
    dsimp [t,S]
    rw [div_div_eq_mul_div, mul_comm (x i) l]
  simp_rw [tt] at disk
  linarith only [center,disk]

/-- Dimensionless sum bound for all optimal square-root rates. -/
theorem sum_rates_small_disk (p a : ι → ℝ) (hp : ∀i,0<p i) {l C : ℝ}
    (hl : 0<l) (hal : ∀i,l≤a i) (hc : 0≤C)
    (hreal : ∀t,0≤t → (1+C*t^2)*laplace p a t≤1)
    {m : ℕ} (x : Fin m → ℝ) (ho : StrictMono x) (hx : ∀i,0<x i)
    (pairs : ∀i,contact p a C (x i)=0 ∧ jet p a C 1 (x i)=0) :
    l*(∑i,x i)≤2*Real.log (110/9) := by
  let S := 4/l
  have sp : 0<S := div_pos (by norm_num) hl
  have ls : l*S=4 := by dsimp [S];field_simp
  let t := fun i : Fin m => 1-x i/S
  have bounds (i) : 0<t i ∧ t i<1 := by
    have pos := stationary_location p a hp hl hal hc (hx i) (pairs i).2
    have before : x i<S := lt_of_mul_lt_mul_left (by linarith only [pos,ls] : l*x i<l*S) hl.le
    exact ⟨sub_pos.mpr ((div_lt_one sp).mpr before),sub_lt_self _ (div_pos (hx _) sp)⟩
  have disk : (9/110:ℝ) ≤ (∏ i,t i)^2 := by
    simp only [t,S,div_div_eq_mul_div,mul_comm (x _) l]
    exact small_disk_contact_product p a hp hl hal hc hreal x ho hx pairs
  have prod : ∏i,t i≤Real.exp (-(∑i,x i)/S) := by
    rw [neg_div,Finset.sum_div,←Finset.sum_neg_distrib,Real.exp_sum]
    apply Finset.prod_le_prod₀ (fun i _=>(bounds i).1.le)
    intro i _
    dsimp [t]
    linarith only [Real.add_one_le_exp (-(x i/S))]
  have positive : 0≤∏i,t i := Finset.prod_nonneg (fun i _=>(bounds i).1.le)
  have squareBound := pow_le_pow_left₀ positive prod 2
  simp only [pow_two,←Real.exp_add] at squareBound
  have ex : 9/110≤Real.exp (-(2*(∑i,x i)/S)) := by
    rw [show -(2*(∑i,x i)/S)=(-(∑i,x i)/S)+(-(∑i,x i)/S) by ring]
    nlinarith only [disk,squareBound]
  rw [Real.exp_neg,←one_div] at ex
  have cap : Real.exp (2*(∑i,x i)/S)≤110/9 := by
    have h := (le_div_iff₀ (Real.exp_pos _)).mp ex
    linarith only [h]
  have log := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<110/9)).mpr cap
  have res := mul_le_mul_of_nonneg_left ((div_le_iff₀ sp).mp log) hl.le
  nlinarith only [res,congrArg (fun z : ℝ=>z*Real.log (110/9)) ls]

/-- The total deviation from the evenly spaced rate grid follows from the
individual derivative thresholds and the joint contact bound. -/
theorem small_disk_rate_grid_deviation (p a : ι → ℝ) (hp : ∀ i, 0<p i) (hs : ∑ i,p i=1)
    {l B : ℝ} (hl : 0<l) (hal : ∀ i,l≤a i) (hab : ∀ i,a i≤B)
    {m : ℕ} (hm : 0<m) (x : Fin m → ℝ) (ho : StrictMono x) (hx : ∀ i,0<x i)
    (hmin : ∀ i y,0<y → meanTime p a (x i)≤meanTime p a y) :
    ∑ i, |B*x i-2*((i.val:ℝ)+1)| ≤
      (B/l)*(2*Real.log (110/9))-(m:ℝ)*(m+1)+2*(m:ℝ)*Real.sqrt (m+1) := by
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
  have rate := sum_rates_small_disk p a hp hl hal hc.le hreal x ho hx hpair
  let g (i : Fin m) := (2:ℝ)*((i.val:ℝ)+1)
  have grid_sum (n : ℕ) : (∑ i : Fin n, (2:ℝ)*((i.val:ℝ)+1))=(n:ℝ)*(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
      ring
  have grid_eq : ∑ i, g i = (m:ℝ)*(m+1) := grid_sum m
  have cs := Real.sum_sqrt_mul_sqrt_le (s:=Finset.univ)
    (f:=fun _ : Fin m => (1:ℝ)) (g:=g) (fun _=>by norm_num) (fun _=>by dsimp [g]; positivity)
  simp only [Real.sqrt_one,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,grid_eq,Real.sqrt_mul (Nat.cast_nonneg m)] at cs
  rw [←mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg m)] at cs
  have term (i : Fin m) : |B*x i-g i| ≤ B*x i-g i+2*Real.sqrt (g i) := by
    have pref := prefix_rate_sharp p a hp ha hab hc.le h0 x ho hx hpair i
    have lo : g i - Real.sqrt (g i) ≤ B*x i := pref
    have rt := Real.sqrt_nonneg (g i)
    rw [abs_le]
    constructor <;> linarith only [lo,rt]
  have summ := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>term i)
  have sx : ∑ i, B*x i = B*∑ i,x i := (Finset.mul_sum ..).symm
  have sr : ∑ i, 2*Real.sqrt (g i) = 2*∑ i,Real.sqrt (g i) := (Finset.mul_sum ..).symm
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,grid_eq,sx,sr] at summ
  have hb : 0<B := (ha (Classical.arbitrary ι)).trans_le (hab _)
  have bound := mul_le_mul_of_nonneg_left (le_div_iff₀ hl |>.mpr (by
    simpa only [mul_comm l] using rate)) hb.le
  have adapt : B*(2*Real.log (110/9)/l) = (B/l)*(2*Real.log (110/9)) := by ring
  rw [adapt] at bound
  exact summ.trans (by linarith only [bound,cs])

/-- The aggregated sharp derivative thresholds and double-zero disk
budget force a quadratic lower bound for the spatial span. -/
private theorem span_of_minimizers_small_disk (p a : ι → ℝ) (hp : ∀ i, 0<p i) (hs : ∑ i,p i=1)
    {l B : ℝ} (hl : 0<l) (hal : ∀ i,l≤a i) (hab : ∀ i,a i≤B)
    {m : ℕ} (hm : 0<m) (x : Fin m → ℝ) (ho : StrictMono x) (hx : ∀ i,0<x i)
    (hmin : ∀ i y,0<y → meanTime p a (x i)≤meanTime p a y) :
    ((m:ℝ)*(m+1)-(m:ℝ)*Real.sqrt (m+1))/(2*Real.log (110/9))≤B/l := by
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
  have rate := sum_rates_small_disk p a hp hl hal hc.le hreal x ho hx hpair
  have prefixBound := summed_sharp_prefix p a hp ha hab hc.le h0 x ho hx hpair
  have hb := (ha (Classical.arbitrary ι)).trans_le (hab _)
  have logpos : 0<Real.log (110/9) := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left prefixBound hl.le,mul_le_mul_of_nonneg_left rate hb.le]

private theorem feasible_lower_small_disk {m : ℕ} (hm : 0<m) {B : ℝ} (h : feasible m B) :
    ((m:ℝ)*(m+1)-(m:ℝ)*Real.sqrt (m+1))/(2*Real.log (110/9))≤B := by
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨p,a,r,_,hab,hp,hs,ho,hr,hopt⟩ := h
  have lower := span_of_minimizers_small_disk p a hp hs zero_lt_one
    (fun i => (hab i).1) (fun i => (hab i).2)
    hm (fun i => Real.sqrt (r i)) (fun i j hij => Real.sqrt_lt_sqrt (hr i).le (ho hij))
    (fun i => Real.sqrt_pos.mpr (hr i)) (fun i y hy => by
      simpa only [timeAtRate,Real.sqrt_sq hy.le] using hopt i (y^2) (sq_pos_of_pos hy))
  simpa using lower

private theorem infimum_lower_small_disk {m : ℕ} (hm : 0<m) (hn : {B | feasible m B}.Nonempty) :
    ((m:ℝ)*(m+1)-(m:ℝ)*Real.sqrt (m+1))/(2*Real.log (110/9))≤minimalSpan m :=
  le_csInf hn fun _ h => feasible_lower_small_disk hm h


/-- The stronger disk-center estimate yields the small-disk lower bound
for the least spatial span realizing all m optimal positive rates. -/
theorem minimalSpan_small_disk_lower (m : ℕ) (hm : 2 ≤ m) :
    ((m:ℝ)*(m+1)-(m:ℝ)*Real.sqrt (m+1))/(2*Real.log (110/9)) ≤ minimalSpan m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact infimum_lower_small_disk (by omega : 0 < k+1)
    ⟨_, quadratic_construction k (by omega)⟩

/-- Explicit two-sided span bounds using the improved lower coefficient. -/
theorem small_disk_span_bounds (m : ℕ) (hm : 2 ≤ m) :
    ((m:ℝ)*(m+1)-(m:ℝ)*Real.sqrt (m+1))/(2*Real.log (110/9)) ≤ minimalSpan m ∧
    minimalSpan m ≤ 200000*((m:ℝ)-1)^2 :=
  ⟨minimalSpan_small_disk_lower m hm, (sharp_order_bounds m hm).2⟩

open Filter

theorem small_disk_normalized_span_lower_of_threshold (m : ℕ) (hm : 2 ≤ m)
    (ε : ℝ) (he : 0 < ε) (ht : 2 / ε ^ 2 ≤ (m : ℝ)) :
    (1 - ε) / (2 * Real.log (110/9)) ≤ minimalSpan m / (m : ℝ) ^ 2 := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have mp : 0 < (m : ℝ) := by linarith
  have h2 : (2 : ℝ) ≤ (m : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos he)).mp ht
  have prod := mul_le_mul_of_nonneg_right h2 mp.le
  have sqbound : (m : ℝ) + 1 ≤ (ε * (m : ℝ)) ^ 2 := by nlinarith only [prod, hm']
  have root : Real.sqrt ((m : ℝ) + 1) ≤ ε * (m : ℝ) :=
    (Real.sqrt_le_iff).2 ⟨mul_nonneg he.le mp.le, sqbound⟩
  have den : 0 < 2 * Real.log (110/9) := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  apply (le_div_iff₀ (sq_pos_of_pos mp)).2
  apply le_trans _ (minimalSpan_small_disk_lower m hm)
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right den]
  nlinarith only [mul_le_mul_of_nonneg_left root mp.le, mp.le]

/-- D_m / m² eventually exceeds any relative lower approximation to 1/(2 log (110/9)). -/
theorem small_disk_normalized_span_eventually_lower (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (1 - ε) / (2 * Real.log (110/9)) ≤ minimalSpan m / (m : ℝ) ^ 2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / ε ^ 2)
  filter_upwards [eventually_ge_atTop (max 2 N)] with m hm
  have hn : N ≤ m := (Nat.le_max_right _ _).trans hm
  exact small_disk_normalized_span_lower_of_threshold m ((Nat.le_max_left _ _).trans hm) ε he
    (hN.le.trans (by exact_mod_cast hn))

/-- The explicit asymptotic lower coefficient, without assuming convergence of the ratio. -/
theorem small_disk_normalized_span_liminf :
    1 / (2 * Real.log (110/9)) ≤ liminf (fun m : ℕ => minimalSpan m / (m : ℝ) ^ 2) atTop := by
  have den : 0 < 2 * Real.log (110/9) := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have upper : ∀ᶠ m : ℕ in atTop, minimalSpan m / (m : ℝ) ^ 2 ≤ 200000 := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < (m : ℝ)))).2
    apply le_trans (small_disk_span_bounds m hm).2
    nlinarith only [hm']
  have lower := small_disk_normalized_span_eventually_lower 1 (by norm_num)
  apply (le_liminf_iff' (isCoboundedUnder_ge_of_eventually_le atTop upper)
    (show atTop.IsBoundedUnder (· ≥ ·) (fun m : ℕ => minimalSpan m / (m : ℝ)^2) from ⟨_,lower⟩)).2
  intro y hy
  have pos : 0 < 1 - y * (2 * Real.log (110/9)) := sub_pos.mpr ((lt_div_iff₀ den).mp hy)
  have h := small_disk_normalized_span_eventually_lower _ pos
  simpa only [sub_sub_cancel, mul_div_cancel_right₀ _ den.ne'] using h


end ResetSpan

namespace ResetSpan


/-- The tightened construction and the improved complex-analytic obstruction
bound the normalized spatial span on both sides. -/
theorem deep_span_bounds (m : ℕ) (hm : 2 ≤ m) :
    ((m:ℝ)*(m+1)-(m:ℝ)*Real.sqrt (m+1))/(2*Real.log (110/9)) ≤ minimalSpan m ∧
    minimalSpan m ≤ (18250/59)*((m:ℝ)-1)^2 :=
  ⟨minimalSpan_small_disk_lower m hm, tightened_minimalSpan_upper m hm⟩

end ResetSpan
