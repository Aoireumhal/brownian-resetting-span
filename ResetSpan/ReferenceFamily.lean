import ResetSpan.NewtonResidual
noncomputable section
open Set Filter Polynomial
open scoped Topology
namespace ResetSpan.Newton
open ResetSpan.Quadrature

def referenceScale (k : ℕ) : ℝ := 500*(k:ℝ)
def fastMass {k : ℕ} (b : ℝ) (z : NodeParams k) :=
  (∑ i, z.1 i*Real.exp (z.2 i))/b^2

def admissibleNodes (k : ℕ) (b : ℝ) : Set (NodeParams k) :=
  {z | StrictMono z.2 ∧ (∀ i,0<z.1 i ∧ 118/(73*(k:ℝ))<z.2 i ∧ z.2 i<b) ∧ fastMass b z<0.01}

theorem admissible_open (k : ℕ) (b : ℝ) : IsOpen (admissibleNodes k b) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have ord : ∀ᶠ v : NodeParams k in 𝓝 z, ∀ i j : Fin k,i<j → v.2 i<v.2 j := by
    apply eventually_all.mpr; intro i; apply eventually_all.mpr; intro j
    by_cases h : i<j
    · have hh : ∀ᶠ v : NodeParams k in 𝓝 z,v.2 i<v.2 j :=
        (isOpen_lt (f := fun v : NodeParams k => v.2 i) (g := fun v => v.2 j) (by fun_prop) (by fun_prop)).mem_nhds (hz.1 h)
      exact hh.mono (fun _ hx _ => hx)
    · exact Eventually.of_forall (fun _ hi => (h hi).elim)
  have bounds : ∀ᶠ v : NodeParams k in 𝓝 z,∀ i,0<v.1 i ∧ 118/(73*(k:ℝ))<v.2 i ∧ v.2 i<b := by
    apply eventually_all.mpr; intro i
    have h1 : ∀ᶠ v : NodeParams k in 𝓝 z,0<v.1 i :=
      (isOpen_lt continuous_const (g := fun v : NodeParams k => v.1 i) (by fun_prop)).mem_nhds (hz.2.1 i).1
    have h2 : ∀ᶠ v : NodeParams k in 𝓝 z,118/(73*(k:ℝ))<v.2 i :=
      (isOpen_lt continuous_const (g := fun v : NodeParams k => v.2 i) (by fun_prop)).mem_nhds (hz.2.1 i).2.1
    have h3 : ∀ᶠ v : NodeParams k in 𝓝 z,v.2 i<b :=
      (isOpen_lt (f := fun v : NodeParams k => v.2 i) (by fun_prop) continuous_const).mem_nhds (hz.2.1 i).2.2
    exact h1.and (h2.and h3)
  have cm : Continuous (fastMass (k := k) b) := by unfold fastMass; fun_prop
  have hm := cm.continuousAt.tendsto.eventually (Iio_mem_nhds hz.2.2)
  filter_upwards [ord,bounds,hm] with v ho hb hh
  exact ⟨fun _ _ h => ho _ _ h,hb,hh⟩

theorem has_reference {k : ℕ} (hk : 0<k) {p C : ℝ} (hp : p∈Icc 0.99 1) (hc : C∈Icc 1.4 1.6) :
    ∃ z∈admissibleNodes k (referenceScale k), residual k (referenceScale k) ((0,p,C),z)=0 ∧
      (fderiv ℝ (residual k (referenceScale k)) ((0,p,C),z) ∘L ContinuousLinearMap.inr ℝ Parameters (NodeParams k)).IsInvertible := by
  classical
  let b := referenceScale k
  let L := 80*(k:ℝ)
  let τ := 1/(b*Real.sqrt C)
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  have hkp : (0:ℝ)<k := by positivity
  have hp0 : 0≤p := by linarith [hp.1]
  have hc1 : 1≤C := by linarith [hc.1]
  have hCp : 0<C := by linarith
  have hb : 0<b := by dsimp [b,referenceScale]; positivity
  have ht : 0<τ := by dsimp [τ]; positivity
  have hL : L<b := by dsimp [L,b,referenceScale]; linarith
  have hsqrt : 1≤Real.sqrt C := by
    simpa using Real.sqrt_le_sqrt hc1
  have hl : τ*L≤4/25 := by
    dsimp [τ]
    rw [one_div,inv_mul_eq_div,div_le_div_iff₀ (mul_pos hb (Real.sqrt_pos.mpr hCp)) (by norm_num)]
    have hh := mul_le_mul_of_nonneg_left hsqrt hb.le
    dsimp [b,referenceScale,L] at *
    nlinarith
  have hτ : C*τ^2=(b^2)⁻¹ := by
    dsimp [τ]
    rw [div_pow,mul_pow,Real.sq_sqrt hCp.le,one_pow]
    field_simp [hb.ne',hCp.ne']
  obtain ⟨s,w,card,nodes,cap,exactness⟩ := physical_gauss hk hc.1 hc.2 ht hp0 hp.2 (le_refl L) hL.le hl
  let y := s.orderEmbOfFin card
  let z : NodeParams k := (fun i => w (y i),y)
  have get (i : Fin k) := nodes (y i) (s.orderEmbOfFin_mem card i)
  have sum_y (f : ℝ → ℝ) : (∑ i,f (y i))=∑ a∈s,f a := by
    calc
      _ = ∑ a∈Finset.univ.image y,f a := (Finset.sum_image y.injective.injOn).symm
      _ = _ := by rw [s.image_orderEmbOfFin_univ card]
  have ok : z∈admissibleNodes k b := by
    refine ⟨y.strictMono,fun i => ⟨(get i).2.2,?_,(get i).2.1.trans hL⟩,?_⟩
    · exact (by rw [div_lt_div_iff_of_pos_right (by positivity : 0<73*(k:ℝ))]; norm_num :
         118/(73*(k:ℝ)) < 119/(73*(k:ℝ))).trans_le (get i).1
    · unfold fastMass
      change (∑ i,w (y i)*Real.exp (y i))/b^2<0.01
      rw [sum_y (fun a => w a*Real.exp a),div_lt_iff₀ (sq_pos_of_pos hb)]
      apply cap.trans_lt
      dsimp [L,b,referenceScale]
      nlinarith [sq_pos_of_pos hkp]
  have m (i : Fin (2*k)) : moment hc1 ht p b (X^(i:ℕ))= ∑ j, z.1 j*(z.2 j)^(i:ℕ) := by
    rw [exactness _ (by simpa using i.isLt)]
    change _=∑ j,w (y j)*(y j)^(i:ℕ)
    rw [sum_y (fun a => w a*a^(i:ℕ))]
    simp
  exact ⟨z,ok,reference_zero b p C τ z hc1 ht hτ m,reference_invertible hk b p C z hCp ok.1.injective (fun i => (ok.2.1 i).1.ne')⟩
end ResetSpan.Newton
