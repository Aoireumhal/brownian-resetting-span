import ResetSpan.Moment
noncomputable section
open Set MeasureTheory Polynomial
namespace ResetSpan.Quadrature

def refInt (L : ℝ) (p : ℝ[X]) := ∫ x in Ioo 0 L, gammaDensity 1 p x
def absRef (L : ℝ) (p : ℝ[X]) := ∫ x in Ioo 0 L, |gammaDensity 1 p x|

private theorem ref_cont (p : ℝ[X]) : Continuous (gammaDensity 1 p) := by
  unfold gammaDensity
  fun_prop

private theorem ref_int (L : ℝ) (p : ℝ[X]) : IntegrableOn (gammaDensity 1 p) (Ioo 0 L) :=
  (gamma_integrable 1 p).mono_set Ioo_subset_Ioi_self

private theorem norm_ref (k : ℕ) (p : ℝ[X]) {L : ℝ} (hL : (k:ℝ)+1<L) :
    sampleNorm k p ≤ absRef L p := by
  have hsub : Icc (1:ℝ) ((k:ℝ)+1) ⊆ Ioo 0 L := fun x hx => ⟨zero_lt_one.trans_le hx.1,hx.2.trans_lt hL⟩
  have hi := (ref_int L p).norm
  have hh := setIntegral_mono_set hi (Filter.Eventually.of_forall fun x => norm_nonneg _) (Filter.Eventually.of_forall hsub)
  have he : sampleNorm k p=∫ x in Icc 1 ((k:ℝ)+1), ‖gammaDensity 1 p x‖ := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    simp only [gammaDensity,pow_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by linarith [hx.1] : 0≤x),abs_of_pos (Real.exp_pos _)]
    ring
  rw [he]; exact hh

private theorem ref_abs_eq {L : ℝ} (p : ℝ[X]) (h : ∀ x∈Ioo 0 L,0≤p.eval x) :
    absRef L p=refInt L p := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  exact abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hx.1.le _)) (h _ hx))

private theorem ref_strict {L : ℝ} (hL : 0<L) (p : ℝ[X]) (hn : p≠0) (h : ∀ x∈Ioo 0 L,0≤p.eval x) :
    0<refInt L p := by
  have hnon : ∀ᵐ x ∂volume.restrict (Ioo 0 L),0≤gammaDensity 1 p x := by
    filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioo] with x hx
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hx.1.le _)) (h _ hx)
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnon (ref_int L p)).mpr
  apply ((ref_cont p).isOpen_support.inter isOpen_Ioo).measure_pos volume
  obtain ⟨z,hz,hnz⟩ := (Ioo_infinite hL).exists_notMem_finset p.roots.toFinset
  have he : p.eval z ≠0 := fun hzero => hnz (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr hzero))
  refine ⟨z,?_,hz⟩
  exact (mul_pos (mul_pos (Real.exp_pos _) (pow_pos hz.1 _)) (lt_of_le_of_ne (h z hz) (Ne.symm he))).ne'

set_option maxHeartbeats 1000000 in
/-- Specialization to the physical signed sine moments, including the distant atom. -/
theorem physical_gauss {k : ℕ} (hk : 0<k) {C τ p₀ b L : ℝ}
    (hc : 1.4≤C) (hc' : C≤1.6) (ht : 0<τ) (hp₀ : 0≤p₀) (hp₁ : p₀≤1)
    (hL : 80*(k:ℝ)≤L) (hb : L≤b) (hτL : τ*L≤4/25) :
    ∃ (s : Finset ℝ) (w : ℝ → ℝ), s.card=k ∧
      (∀ z∈s, 119/(73*(k:ℝ))≤z ∧ z<L ∧ 0<w z) ∧ (∑ z∈s,w z*Real.exp z)≤0.73*L^2/2 ∧
      ∀ f : ℝ[X], f.natDegree<2*k → moment (by linarith : 1≤C) ht p₀ b f=∑ z∈s,w z*f.eval z := by
  classical
  have hc1 : 1≤C := by linarith
  let M := moment hc1 ht p₀ b
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  have hLpos : 0<L := by linarith
  have hnL : (k:ℝ)+1<L := by linarith
  have hbounds (x : ℝ) (hx : x∈Ioo 0 L) := wave_comparison hc hc' ht hx.1.le ((mul_le_mul_of_nonneg_left hx.2.le ht.le).trans hτL)
  have hI (f : ℝ[X]) : IntegrableOn (waveDensity C τ f) (Ioo 0 L) :=
    (wave_integrable hc1 ht f).mono_set Ioo_subset_Ioi_self
  have he (f : ℝ[X]) (hd : f.natDegree<2*k) :
      |M f-(∫ x in Ioo 0 L,waveDensity C τ f x)| ≤ 0.001*absRef L f :=
    (moment_error hc1 ht hp₀ hp₁ hk hL hb f hd.le).trans
      (mul_le_mul_of_nonneg_left (norm_ref k f hnL) (by norm_num))
  have cmp (f : ℝ[X]) (hd : f.natDegree<2*k) (hf : ∀ x∈Ioo 0 L,0≤f.eval x) :
      0.599*refInt L f≤M f ∧ M f≤0.721*refInt L f := by
    have hE := he f hd
    rw [ref_abs_eq f hf,abs_le] at hE
    have hl := setIntegral_mono_on ((ref_int L f).const_mul 0.6) (hI f) measurableSet_Ioo (fun x hx => by
      change 0.6*(Real.exp (-x)*x^1*f.eval x) ≤ Real.exp (-x)*wave C τ x*f.eval x
      nlinarith only [mul_le_mul_of_nonneg_right (hbounds x hx).1 (mul_nonneg (Real.exp_pos (-x)).le (hf x hx))])
    have hu := setIntegral_mono_on (hI f) ((ref_int L f).const_mul 0.72) measurableSet_Ioo (fun x hx => by
      change Real.exp (-x)*wave C τ x*f.eval x≤0.72*(Real.exp (-x)*x^1*f.eval x)
      nlinarith only [mul_le_mul_of_nonneg_right (hbounds x hx).2 (mul_nonneg (Real.exp_pos (-x)).le (hf x hx))])
    rw [integral_const_mul] at hl hu
    unfold refInt at hE ⊢
    constructor <;> linarith
  apply controlled_gauss M hk L
  · intro f hn hd hf
    exact (mul_pos (by norm_num) (ref_strict hLpos f hn hf)).trans_le (cmp f hd hf).1
  · intro f hd hf
    have hnon (x : ℝ) (hx : x∈Ioo 0 L) := hf x hx.1
    have hcmp := cmp f hd hnon
    have ht' := estimate_tail hk f hd.le hL (gammaDensity 1 f) ((gamma_integrable 1 f).mono_set (Ioi_subset_Ioi hLpos.le)) (fun x hx => by
      simp [gammaDensity,abs_mul,abs_of_pos (hLpos.trans hx),abs_of_pos (Real.exp_pos _)])
    have hG : gammaMoment 1 f=refInt L f+(∫ x in Ioi L, gammaDensity 1 f x) := split_half (gamma_integrable 1 f) hLpos.le
    have htailpos : 0≤∫ x in Ioi L, gammaDensity 1 f x := by
      apply setIntegral_nonneg measurableSet_Ioi
      intro x hx
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (hLpos.trans hx).le _)) (hf x (hLpos.trans hx))
    have hpos : 0≤refInt L f := by
      apply setIntegral_nonneg measurableSet_Ioo; intro x hx
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hx.1.le _)) (hnon x hx)
    have hbud := tail_budget (by linarith : 80≤L) hb
    have htiny : (∫ x in Ioi L,4*Real.exp (-(1/2)*x))≤0.001 := by
      linarith [mul_nonneg (sq_nonneg b) (Real.exp_pos (-(3/4)*b)).le]
    have hN := norm_ref k f hnL
    rw [ref_abs_eq f hnon] at hN
    have hNpos : 0≤sampleNorm k f := by
      apply setIntegral_nonneg measurableSet_Icc; intro x hx
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith [hx.1])) (Real.exp_pos _).le
    rw [abs_of_nonneg htailpos] at ht'
    have ht1 := ht'.trans (mul_le_mul_of_nonneg_right htiny hNpos)
    constructor <;> linarith
  · intro f hd hf
    have herr := (abs_le.mp (he f hd)).2
    have hcap : IntegrableOn (fun x : ℝ => 0.73*x) (Ioo 0 L) :=
      (continuous_const.mul continuous_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hh := setIntegral_mono_on ((hI f).add ((ref_int L f).norm.const_mul 0.001))
      hcap measurableSet_Ioo (fun x hx => by
        change waveDensity C τ f x + 0.001*‖gammaDensity 1 f x‖ ≤ 0.73*x
        have hwe := hbounds x hx
        have hex := Real.exp_add (-x) x
        rw [neg_add_cancel,Real.exp_zero] at hex
        have heval := mul_le_mul_of_nonneg_left (hf x hx.1) (mul_nonneg (Real.exp_pos (-x)).le hx.1.le)
        simp only [waveDensity,gammaDensity,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),pow_one,abs_of_pos hx.1]
        rcases le_or_gt 0 (f.eval x) with hpos|hneg
        · rw [abs_of_nonneg hpos]
          nlinarith only [hx.1.le,heval,congrArg (fun u : ℝ => u*x) hex,
            mul_le_mul_of_nonneg_right hwe.2 (mul_nonneg (Real.exp_pos (-x)).le hpos),
            mul_nonneg (mul_nonneg (Real.exp_pos (-x)).le hx.1.le) hpos]
        · rw [abs_of_neg hneg]
          nlinarith only [hx.1.le,mul_le_mul_of_nonpos_right hwe.1 (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-x)).le hneg.le),
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos (-x)).le hx.1.le) hneg.le])
    change (∫ x in Ioo 0 L, waveDensity C τ f x + 0.001*‖gammaDensity 1 f x‖) ≤ (∫ x in Ioo 0 L, 0.73*x) at hh
    rw [integral_add (hI f) ((ref_int L f).norm.const_mul 0.001),integral_const_mul,integral_const_mul,← integral_Ioc_eq_integral_Ioo (f := fun x : ℝ => x),
      ← intervalIntegral.integral_of_le hLpos.le,integral_id] at hh
    unfold absRef at herr
    simp only [Real.norm_eq_abs,zero_pow (by decide : 2≠0),sub_zero] at hh
    linarith
end ResetSpan.Quadrature
