import ResetSpan.FastFamily
import ResetSpan.Normalize
import ResetSpan.SharpConstructionSpectral

noncomputable section
open Set Polynomial Filter
open scoped Topology
namespace ResetSpan.Newton
open ResetSpan.Quadrature

/-- The allowed ordered Gaussian rules, with strict spatial bounds. -/
def sharpNodes (m : ℕ) (l u : ℝ) : Set (NodeParams m) :=
  {z | StrictMono z.2 ∧ ∀ i, 0 < z.1 i ∧ l < z.2 i ∧ z.2 i < u}

theorem sharpNodes_open (m : ℕ) (l u : ℝ) : IsOpen (sharpNodes m l u) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have ord : ∀ᶠ v : NodeParams m in 𝓝 z, ∀ i j : Fin m, i < j → v.2 i < v.2 j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i < j
    · have hh : ∀ᶠ v : NodeParams m in 𝓝 z,v.2 i<v.2 j :=
        (isOpen_lt (f := fun v : NodeParams m => v.2 i)
          (g := fun v => v.2 j) (by fun_prop) (by fun_prop)).mem_nhds (hz.1 h)
      exact hh.mono (fun _ hx _ => hx)
    · exact Eventually.of_forall (fun _ hi => (h hi).elim)
  have bounds : ∀ᶠ v : NodeParams m in 𝓝 z, ∀ i, 0 < v.1 i ∧ l < v.2 i ∧ v.2 i < u := by
    apply eventually_all.mpr
    intro i
    have h1 : ∀ᶠ v : NodeParams m in 𝓝 z,0<v.1 i :=
      (isOpen_lt continuous_const (g := fun v : NodeParams m => v.1 i) (by fun_prop)).mem_nhds
        (hz.2 i).1
    have h2 : ∀ᶠ v : NodeParams m in 𝓝 z,l<v.2 i :=
      (isOpen_lt continuous_const (g := fun v : NodeParams m => v.2 i) (by fun_prop)).mem_nhds
        (hz.2 i).2.1
    have h3 : ∀ᶠ v : NodeParams m in 𝓝 z,v.2 i<u :=
      (isOpen_lt (f := fun v : NodeParams m => v.2 i) (by fun_prop) continuous_const).mem_nhds
        (hz.2 i).2.2
    exact h1.and (h2.and h3)
  exact (ord.and bounds).mono fun _ h => ⟨fun _ _ hij => h.1 _ _ hij,h.2⟩

private def sharpResidual (m : ℕ) (t : (ℝ × ℝ) × NodeParams m) : V (2*m) :=
  residual m 1 ((t.1.1,0,t.1.2),t.2)

private theorem sharpResidual_smooth (m : ℕ) : ContDiff ℝ ⊤ (sharpResidual m) := by
  unfold sharpResidual
  exact (residual_smooth m 1).comp (by fun_prop)

private theorem sharpResidual_invertible {m : ℕ} (hm : 0 < m) (C : ℝ)
    (z : NodeParams m) (hC : 0 < C) (hz : Function.Injective z.2)
    (hw : ∀ i, z.1 i ≠ 0) :
    (fderiv ℝ (sharpResidual m) ((0,C),z) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) (NodeParams m)).IsInvertible := by
  let emb : (ℝ × ℝ) × NodeParams m →L[ℝ] Parameters × NodeParams m :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))).prodMap
      (ContinuousLinearMap.id ℝ (NodeParams m)))
  have heq : sharpResidual m = residual m 1 ∘ emb := rfl
  have he : emb ((0,C),z) = ((0,0,C),z) := rfl
  have he' : emb ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (NodeParams m) =
      ContinuousLinearMap.inr ℝ Parameters (NodeParams m) := by
    ext v <;> simp [emb]
  have hd := ((residual_smooth m 1).differentiable (by decide) (emb ((0,C),z))).hasFDerivAt
  have hD := hd.comp ((0,C),z) emb.hasFDerivAt
  rw [heq, hD.fderiv,ContinuousLinearMap.comp_assoc,he',he]
  exact reference_invertible hm 1 0 C z hC hz hw

private theorem sharp_profile {m : ℕ} (z : NodeParams m) (q : ℝ) :
    profile z 0 1 q = laplace (fastWeights z) z.2 q := by
  simp [profile,atomicEval,laplace]

private theorem sharp_pairs {m : ℕ} (δ C : ℝ) (z : NodeParams m)
    (hz : ∀ i, 0 < z.2 i) (h : sharpResidual m ((δ,C),z)=0) (i : Fin m) :
    let q := 1+(i.val:ℝ)*δ
    contact (fastWeights z) z.2 C q = 0 ∧ jet (fastWeights z) z.2 C 1 q = 0 := by
  dsimp
  let q := 1+(i.val:ℝ)*δ
  obtain ⟨he,hd⟩ := contact_equations i.isLt δ 0 C 1 z h
  change (((1:ℝ)^2)⁻¹+C*q^2) * profile z 0 1 q = 1 at he
  change (((1:ℝ)^2)⁻¹+C*q^2) * profileSlope z 0 1 q + 2*C*q*profile z 0 1 q = 0 at hd
  have hp := profile_deriv z 0 1 q
  have heq : (fun s => (1+C*s^2)*profile z 0 1 s-1) =
      contact (fastWeights z) z.2 C := by
    funext s
    rw [sharp_profile,contact]
  have hh := (((((hasDerivAt_id q).pow 2).const_mul C).const_add 1).mul hp).sub_const 1
  have hderiv : HasDerivAt (contact (fastWeights z) z.2 C) 0 q := by
    rw [← heq]
    convert hh using 1
    · rfl
    · change 0 = C * ((2:ℝ) * q ^ (2 - 1 : ℕ) * 1) * profile z 0 1 q +
        (1 + C*q^2)*profileSlope z 0 1 q
      norm_num at hd ⊢
      linarith only [hd]
  refine ⟨?_,hderiv.unique (contact_deriv _ _ hz C q) |>.symm⟩
  rw [← heq]
  norm_num at he
  linarith

private theorem sharp_rate_properties {m : ℕ} {δ : ℝ} (hδ : 0<δ) :
    StrictMono (fun i : Fin m => 1+(i.val:ℝ)*δ) ∧
      (∀ i : Fin m, 0 < 1+(i.val:ℝ)*δ) := by
  exact ⟨fun i j hij => add_lt_add_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast hij : (i.val:ℝ)<j.val) hδ) _,
    fun i => by positivity⟩

private theorem sharp_unique {m : ℕ} (hm : 0<m) {l u δ C : ℝ}
    (hδ : 0<δ) (hC : 0<C) {z z' : NodeParams m}
    (hz : z ∈ sharpNodes m l u) (hz' : z' ∈ sharpNodes m l u)
    (hr : sharpResidual m ((δ,C),z)=0) (hr' : sharpResidual m ((δ,C),z')=0) :
    z=z' := by
  let x (i : Fin m) := 1+(i.val:ℝ)*δ
  obtain ⟨ho,hx⟩ := sharp_rate_properties (m:=m) hδ
  have eq (i : Fin m) : profile z 0 1 (x i)=profile z' 0 1 (x i) ∧
      profileSlope z 0 1 (x i)=profileSlope z' 0 1 (x i) := by
    obtain ⟨a,d⟩ := contact_equations i.isLt δ 0 C 1 z hr
    obtain ⟨a',d'⟩ := contact_equations i.isLt δ 0 C 1 z' hr'
    let D := ((1:ℝ)^2)⁻¹+C*(x i)^2
    have non : D≠0 := by dsimp [D]; positivity
    change D*profile z 0 1 (x i)=1 at a
    change D*profile z' 0 1 (x i)=1 at a'
    have e := mul_left_cancel₀ non (a.trans a'.symm)
    refine ⟨e,mul_left_cancel₀ non ?_⟩
    change D*profileSlope z 0 1 (x i)+2*C*(x i)*profile z 0 1 (x i)=0 at d
    change D*profileSlope z' 0 1 (x i)+2*C*(x i)*profile z' 0 1 (x i)=0 at d'
    rw [e] at d
    linarith
  have ids := identify_jets hm z.2 (fastWeights z) z'.2 (fastWeights z') 1 (0:ℝ) (0:ℝ)
    x ho hx (fun i => by simpa [profile] using (eq i).1)
      (fun i => by simpa [profileSlope] using (eq i).2) (Or.inl rfl)
  have feq (a : ℝ) : atomCoeff z.2 (fastWeights z) a=atomCoeff z'.2 (fastWeights z') a := by
    simpa [sub_eq_zero] using ids a
  have wn (v : NodeParams m) (hv : v ∈ sharpNodes m l u) (i : Fin m) :
      fastWeights v i≠0 := mul_ne_zero (hv.2 i).1.ne' (Real.exp_ne_zero _)
  obtain ⟨ye,we⟩ := ordered_ext z.2 (fastWeights z) z'.2 (fastWeights z') hz.1 hz'.1
    (wn _ hz) (wn _ hz') feq
  refine Prod.ext ?_ ye
  funext i
  have e := congrFun we i
  change z.1 i*Real.exp (z.2 i)=z'.1 i*Real.exp (z'.2 i) at e
  rw [ye] at e
  exact mul_right_cancel₀ (Real.exp_ne_zero _) e


/-- The signed sine moment functional for the rational target at center one. -/
def levelMoment (C : ℝ) (hC : 1 ≤ C) : ℝ[X] →ₗ[ℝ] ℝ :=
  moment hC (one_div_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le hC))) 0 1

/-- Uniform Gaussian bounds and strict endpoint mass inequalities persist under splitting.
The endpoint with larger level C has mass below one. -/
theorem feasible_of_gaussian_interval {m : ℕ} (hm : 0 < m) {l u A B : ℝ}
    (hl : 0 < l) (hA : 1 ≤ A) (hAB : A ≤ B)
    (rules : ∀ C (hC : C ∈ Icc A B), ∃ z ∈ sharpNodes m l u,
      (∀ i : Fin (2*m), levelMoment C (hA.trans hC.1) (X^(i:ℕ)) =
          ∑ j,z.1 j*(z.2 j)^(i:ℕ)) ∧
      (C = A → 1 < fastMass 1 z) ∧ (C = B → fastMass 1 z < 1)) :
    feasible m (u/l) := by
  let T := (ℝ × ℝ) × NodeParams m
  let c : T → ℝ := fun t => t.1.2
  let mass : T → ℝ := fun t => fastMass 1 t.2
  let U : Set T := Prod.snd ⁻¹' sharpNodes m l u ∩
    ((c ⁻¹' {A}ᶜ) ∪ (mass ⁻¹' Ioi 1)) ∩
    ((c ⁻¹' {B}ᶜ) ∪ (mass ⁻¹' Iio 1))
  have hmass : Continuous (fastMass (k:=m) 1) := by unfold fastMass; fun_prop
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hMt : Continuous mass := hmass.comp continuous_snd
  have hU : IsOpen U :=
    (((sharpNodes_open m l u).preimage continuous_snd).inter
      ((isClosed_singleton.isOpen_compl.preimage hc).union (isOpen_Ioi.preimage hMt))).inter
      ((isClosed_singleton.isOpen_compl.preimage hc).union (isOpen_Iio.preimage hMt))
  obtain ⟨ε,hε,solutions⟩ := compact_implicit_sections (Icc A B) isCompact_Icc
    (sharpResidual m) U hU (D := 1) zero_lt_one (fun C hC => by
      obtain ⟨z,hz,hex,hneg,hpos⟩ := rules C hC
      have hC1 : 1≤C := hA.trans hC.1
      have hCp : 0<C := zero_lt_one.trans_le hC1
      have ht : 0<1/Real.sqrt C := by positivity
      have he : C*(1/Real.sqrt C)^2=((1:ℝ)^2)⁻¹ := by
        rw [div_pow,Real.sq_sqrt hCp.le]
        field_simp
      have hmem : ((0,C),z) ∈ U := by
        refine ⟨⟨hz,?_⟩,?_⟩
        · by_cases h : C = A
          · exact Or.inr (hneg h)
          · exact Or.inl h
        · by_cases h : C = B
          · exact Or.inr (hpos h)
          · exact Or.inl h
      exact ⟨z,hmem,reference_zero 1 0 C _ z hC1 ht he hex,
        ((sharpResidual_smooth m).of_le le_top).contDiffAt,
        sharpResidual_invertible hm C z hCp hz.1.injective (fun i => (hz.2 i).1.ne')⟩)
    (fun δ hδ _ C hC z z' hz hz' hr hr' =>
      sharp_unique hm hδ (zero_lt_one.trans_le (hA.trans hC.1)) hz.1.1 hz'.1.1 hr hr')
  have hδ : 0<ε/2 := by positivity
  obtain ⟨f,hf,hs⟩ := solutions (ε/2) hδ (by linarith)
  have hMf : ContinuousOn (fun C => fastMass 1 (f C)) (Icc A B) := hmass.comp_continuousOn hf
  have hL := (hs A ⟨le_rfl,hAB⟩).1.1.2
  have hR := (hs B ⟨hAB,le_rfl⟩).1.2
  have hL' : 1 < fastMass 1 (f A) := hL.resolve_left (fun h => h rfl)
  have hR' : fastMass 1 (f B) < 1 := hR.resolve_left (fun h => h rfl)
  obtain ⟨C,hC,hNorm⟩ := intermediate_value_Icc' hAB hMf ⟨hR'.le,hL'.le⟩
  obtain ⟨hU',hr⟩ := hs C hC
  have hz : f C ∈ sharpNodes m l u := hU'.1.1
  have ha (i : Fin m) : 0 < (f C).2 i := hl.trans (hz.2 i).2.1
  obtain ⟨hx,hxpos⟩ := sharp_rate_properties (m:=m) hδ
  have hb (i : Fin m) : 1 ≤ l⁻¹*(f C).2 i ∧ l⁻¹*(f C).2 i ≤ u/l := by
    rw [inv_mul_eq_div]
    exact ⟨(one_le_div hl).mpr (hz.2 i).2.1.le,div_le_div_of_nonneg_right (hz.2 i).2.2.le hl.le⟩
  exact feasible_of_contact_family hm (fastWeights (f C)) (f C).2 _
    (inv_pos.mpr hl) (by simpa [fastMass,fastWeights] using hNorm)
    (fun i => mul_pos (hz.2 i).1 (Real.exp_pos _)) hz.1 hb hx hxpos
    (sharp_pairs (ε/2) C (f C) ha hr)


theorem levelMoment_one (C : ℝ) (hC : 1 ≤ C) : levelMoment C hC 1 = 1/(1+C) := by
  have hP : 0<C := zero_lt_one.trans_le hC
  let τ := 1/Real.sqrt C
  have ht : 0<τ := one_div_pos.mpr (Real.sqrt_pos.mpr hP)
  have h := target_at_one hC ht 0 1 0
  simp only [iteratedDeriv_zero,pow_zero,one_mul] at h
  have hτ : C*τ^2=1 := by
    dsimp [τ]
    rw [div_pow,Real.sq_sqrt hP.le]
    field_simp
  rw [← show moment hC ht 0 1 1 = levelMoment C hC 1 from rfl, ← h]
  simp only [fastTarget,one_pow,zero_mul,sub_zero]
  rw [mul_add,mul_one,hτ,add_comm]

/-- The Gaussian nodes inherit strict support bounds from the quadratic forms. -/
theorem sharp_node_bounds {m : ℕ} (hm : 0 < m) (M : ℝ[X] →ₗ[ℝ] ℝ)
    {l u : ℝ} (s : Finset ℝ) (w : ℝ → ℝ) (hs : s.card=m)
    (hw : ∀ x∈s,0<w x)
    (hex : ∀ f : ℝ[X], f.natDegree<2*m → M f=∑ x∈s,w x*f.eval x)
    (rq : ∀ f : ℝ[X], f ≠ 0 → f.natDegree<m →
      l*M (f^2) < M (X*f^2) ∧ M (X*f^2) < u*M (f^2)) :
    ∀ x ∈ s, l < x ∧ x < u := by
  classical
  intro z hz
  let Q := Lagrange.basis s id z
  have hi : InjOn (id : ℝ → ℝ) s := Function.injective_id.injOn
  have hd : Q.natDegree=m-1 := by
    simpa [Q,hs] using Lagrange.natDegree_basis hi hz
  have hv : Q.eval z=1 := Lagrange.eval_basis_self hi hz
  have hv' (x : ℝ) (hx : x∈s) (hne : x≠z) : Q.eval x=0 :=
    Lagrange.eval_basis_of_ne hne.symm hx
  have hD : (Q^2).natDegree<2*m := by rw [natDegree_pow,hd]; omega
  have hD' : (X*Q^2).natDegree<2*m := by
    apply natDegree_mul_le.trans_lt
    rw [natDegree_X,natDegree_pow,hd]
    omega
  have hS : M (Q^2)=w z := by
    rw [hex _ hD,Finset.sum_eq_single_of_mem z hz]
    · simp [hv]
    · intro x hx hne
      simp [hv' x hx hne]
  have hS' : M (X*Q^2)=w z*z := by
    rw [hex _ hD',Finset.sum_eq_single_of_mem z hz]
    · simp [hv]
    · intro x hx hne
      simp [hv' x hx hne]
  obtain ⟨ha,hb⟩ := rq Q (Lagrange.basis_ne_zero hi hz) (by omega)
  rw [hS,hS',mul_comm (w z) z] at ha hb
  exact ⟨lt_of_mul_lt_mul_right ha (hw z hz).le,lt_of_mul_lt_mul_right hb (hw z hz).le⟩

/-- A finite list of moment inequalities suffices to produce a physical law
with the prescribed support span. The lower endpoint mass is certified by
a polynomial minorant, and the upper endpoint mass by the support bound. -/
theorem feasible_of_truncated_sine_moments {m : ℕ} (hm : 0 < m) {l u A B : ℝ}
    (hl : 0<l) (hA : 1≤A) (hAB : A≤B)
    (pos : ∀ C (hC : C ∈ Icc A B), ∀ f : ℝ[X], f≠0 → f.natDegree<m →
      0 < levelMoment C (hA.trans hC.1) (f^2))
    (rq : ∀ C (hC : C ∈ Icc A B), let M := levelMoment C (hA.trans hC.1)
      ∀ f : ℝ[X], f≠0 → f.natDegree<m →
        l*M (f^2) < M (X*f^2) ∧ M (X*f^2) < u*M (f^2))
    (P : ℝ[X]) (hP : P.natDegree<2*m) (minor : ∀ x ∈ Ioo l u,P.eval x≤Real.exp x)
    (leftMass : 1<levelMoment A hA P) (rightMass : Real.exp u<1+B) :
    feasible m (u/l) := by
  classical
  apply feasible_of_gaussian_interval hm hl hA hAB
  intro C hC
  let M := levelMoment C (hA.trans hC.1)
  obtain ⟨s,w,hs,hw,hex⟩ := gaussian_of_rayleigh hm M (pos C hC) (rq C hC)
  have bounds (x : ℝ) (hx : x∈s) := (hw x hx).1
  let y := s.orderEmbOfFin hs
  let z : NodeParams m := (fun i => w (y i),y)
  have sum_y (f : ℝ → ℝ) : (∑ i,f (y i))=∑ x∈s,f x := by
    calc
      _ = ∑ x∈Finset.univ.image y,f x := (Finset.sum_image y.injective.injOn).symm
      _ = _ := by rw [s.image_orderEmbOfFin_univ hs]
  have hz : z ∈ sharpNodes m l u := ⟨y.strictMono,fun i => by
    have hi' := s.orderEmbOfFin_mem hs i
    exact ⟨(hw _ hi').2,(bounds _ hi').1,(bounds _ hi').2⟩⟩
  have mass_eq : fastMass 1 z = ∑ x∈s,w x*Real.exp x := by
    simpa [fastMass,z] using sum_y (fun x => w x*Real.exp x)
  refine ⟨z,hz,?_,?_,?_⟩
  · intro i
    rw [hex _ (by simp)]
    change _ = ∑ j,w (y j)*(y j)^(i:ℕ)
    simpa using (sum_y (fun a => w a*a^(i:ℕ))).symm
  · intro hCA
    subst C
    have hL : 1 < M P := leftMass
    rw [hex P hP] at hL
    rw [mass_eq]
    exact hL.trans_le (Finset.sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_left (minor x (bounds x hx)) (hw x hx).2.le)
  · intro hCB
    subst C
    rw [mass_eq]
    have hsMass : ∑ x∈s,w x = 1/(1+B) := by
      simpa [M,levelMoment_one] using (hex 1 (by simp; omega)).symm
    calc
      _ ≤ ∑ x∈s,w x*Real.exp u := Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (bounds x hx).2.le) (hw x hx).2.le
      _ = Real.exp u / (1+B) := by rw [← Finset.sum_mul,hsMass]; ring
      _ < 1 := (div_lt_one (by linarith)).mpr rightMass

end ResetSpan.Newton
