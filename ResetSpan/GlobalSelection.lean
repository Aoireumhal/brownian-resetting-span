import ResetSpan.FastFamily
import ResetSpan.Slow
noncomputable section
open Set
namespace ResetSpan.Newton
open ResetSpan.Quadrature

def fastContribution {k : ℕ} (b : ℝ) (z : NodeParams k) (q : ℝ) :=
  (∑ i, fastWeights z i*Real.exp (-(z.2 i)*(q/b)))/b^2

def score {k : ℕ} (b : ℝ) (z : NodeParams k) (p C q : ℝ) :=
  (1+C*q^2)*profile z p b (q/b)/b^2-1

theorem score_formula {k : ℕ} {b : ℝ} (hb : 0<b) (z : NodeParams k) (p C q : ℝ) :
    score b z p C q = (1+C*q^2)*(p*Real.exp (-q)+fastContribution b z q)-1 := by
  have he : -b*(q/b) = -q := by field_simp
  simp only [score,profile,atomicEval,he,fastContribution]
  field_simp
  <;> ring

theorem fastContribution_bounds {k : ℕ} {b : ℝ} {z : NodeParams k} (hz : z∈admissibleNodes k b)
    (hb : 0<b) {q : ℝ} (hq : 0≤q) :
    0≤fastContribution b z q ∧ fastContribution b z q≤fastMass b z := by
  have hy (i : Fin k) : 0≤z.2 i := (by positivity : 0≤1/(2*(k:ℝ))).trans (hz.2.1 i).2.1.le
  have hw (i : Fin k) : 0≤fastWeights z i := mul_nonneg (hz.2.1 i).1.le (Real.exp_pos _).le
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le) (sq_nonneg _)
  · apply div_le_div_of_nonneg_right _ (sq_nonneg b)
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_of_le_one_right (hw i) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hy i)) (div_nonneg hq hb.le)))

set_option maxHeartbeats 2000000 in
theorem selected_family {k : ℕ} (hk : 0<k) :
    ∃ (δ p C : ℝ) (z : NodeParams k),
      0<δ ∧ p∈Icc 0.995 1 ∧ C∈Icc 1.4 1.6 ∧ z∈admissibleNodes k (referenceScale k) ∧
      residual k (referenceScale k) ((δ,p,C),z)=0 ∧ p+fastMass (referenceScale k) z=1 ∧
      (∀ q∈Icc 1 3,score (referenceScale k) z p C q≤0) ∧
      ∃ q∈Ioo 1 3, score (referenceScale k) z p C q=0 := by
  let b := referenceScale k
  have hb : 0<b := by dsimp [b,referenceScale]; positivity
  obtain ⟨δ,hδ,f,hf,hsol⟩ := fast_family hk
  let M (x : ℝ × ℝ) := x.1+fastMass b (f x)-1
  let F (x : (ℝ × ℝ) × ℝ) := score b (f x.1) x.1.1 x.1.2 x.2
  have hmassfun : Continuous (fastMass (k := k) b) := by unfold fastMass; fun_prop
  have hm : ContinuousOn M rectangle := (continuous_fst.continuousOn.add (hmassfun.comp_continuousOn hf)).sub continuousOn_const
  have hcscore : Continuous (fun x : NodeParams k × (ℝ × ℝ) × ℝ => score b x.1 x.2.1.1 x.2.1.2 x.2.2) := by
    unfold score profile atomicEval fastWeights; fun_prop
  let K : Set ((ℝ × ℝ) × ℝ) := rectangle ×ˢ Icc 1 3
  have proj : ContinuousOn (fun x : (ℝ × ℝ) × ℝ => x.1) K := continuous_fst.continuousOn
  have into : MapsTo (fun x : (ℝ × ℝ) × ℝ => x.1) K rectangle := fun _ h => h.1
  have partialF : ContinuousOn (fun x : (ℝ × ℝ) × ℝ => f x.1) K := hf.comp proj into
  have both : ContinuousOn (fun x : (ℝ × ℝ) × ℝ => (f x.1,x)) K :=
    partialF.prodMk (continuous_id.continuousOn : ContinuousOn id K)
  have cf : ContinuousOn F K := hcscore.comp_continuousOn (f := fun x : (ℝ × ℝ) × ℝ => (f x.1,x)) both
  obtain ⟨H,hH,peaks⟩ := continuous_attained_peak rectangle (Icc 1 3) isCompact_Icc (by exact ⟨1,by constructor <;> norm_num⟩) F cf
  have positive_mass (x : ℝ × ℝ) (hx : x∈rectangle) : 0≤fastMass b (f x) := by
    unfold fastMass
    apply div_nonneg _ (sq_nonneg _)
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg ((hsol x hx).1.2.1 i).1.le (Real.exp_pos _).le
  have ms (C : ℝ) (hC : C∈Icc 1.4 1.6) : M (0.995,C)≤0 ∧ 0≤M (1,C) := by
    have lo : (0.995,C)∈rectangle := ⟨by constructor <;> norm_num,hC⟩
    have hi : (1,C)∈rectangle := ⟨by constructor <;> norm_num,hC⟩
    have hcap := (hsol _ lo).1.2.2
    have hnon := positive_mass _ hi
    dsimp [M]; constructor <;> linarith
  have uniq (C : ℝ) (hC : C∈Icc 1.4 1.6) (p : ℝ) (hp : p∈Icc 0.995 1) (p' : ℝ)
      (hp' : p'∈Icc 0.995 1) (m : M (p,C)=0) (m' : M (p',C)=0) : p=p' := by
    have a := hsol (p,C) ⟨hp,hC⟩
    have u := hsol (p',C) ⟨hp',hC⟩
    apply (residue_unique hk hb hδ (by linarith [hC.1] : 0<C) a.1 u.1 a.2 u.2 ?_).1
    right; dsimp [M] at m m'; linarith
  have low (p : ℝ) (hp : p∈Icc 0.995 1) (_ : M (p,1.4)=0) : H (p,1.4)≤0 := by
    have h : (p,1.4)∈rectangle := ⟨hp,by constructor <;> norm_num⟩
    obtain ⟨q,hq,peak,_⟩ := peaks (p,1.4) h
    have ok := (hsol _ h).1
    have hh := (fastContribution_bounds ok hb (by linarith [hq.1] : 0≤q)).2.trans ok.2.2.le
    have lt := slow_lower_face hp.2 hh hq.1 hq.2
    rw [← peak]; dsimp [F]; rw [score_formula hb]; linarith
  have high (p : ℝ) (hp : p∈Icc 0.995 1) (_ : M (p,1.6)=0) : 0≤H (p,1.6) := by
    have h : (p,1.6)∈rectangle := ⟨hp,by constructor <;> norm_num⟩
    obtain ⟨_,_,_,peak⟩ := peaks (p,1.6) h
    have hh := (fastContribution_bounds (hsol _ h).1 hb (by norm_num : 0≤(3/2:ℝ))).1
    have lt := slow_upper_face hp.1 hh
    apply le_trans _ (peak (3/2) (by constructor <;> norm_num))
    dsimp [F]; rw [score_formula hb]; linarith
  obtain ⟨p,hp,C,hC,m,h⟩ := simultaneous_mass_peak (by norm_num) (by norm_num) M H hm hH ms uniq low high
  have ok := (hsol (p,C) ⟨hp,hC⟩).1
  obtain ⟨q,hq,he,upper⟩ := peaks (p,C) ⟨hp,hC⟩
  rw [h] at he upper
  refine ⟨δ,p,C,f (p,C),hδ,hp,hC,ok,(hsol _ ⟨hp,hC⟩).2,sub_eq_zero.mp m,upper,q,?_,he⟩
  have ends (r : ℝ) (hr : 0≤r) := slow_endpoints (by linarith [hp.1] : 0≤p) hp.2
    (by linarith [hC.1] : 0≤C) hC.2 (fastContribution_bounds ok hb hr).1
    ((fastContribution_bounds ok hb hr).2.trans ok.2.2.le)
  change score b (f (p,C)) p C q=0 at he
  rw [score_formula hb] at he
  constructor
  · apply lt_of_le_of_ne hq.1
    rintro rfl
    have hl := (ends 1 (by norm_num)).1
    norm_num at he
    linarith
  · apply lt_of_le_of_ne hq.2
    rintro rfl
    have hr := (ends 3 (by norm_num)).2
    linarith
end ResetSpan.Newton
