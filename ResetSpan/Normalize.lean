import ResetSpan.Quadratic
import ResetSpan.Saturation
noncomputable section
open Set
namespace ResetSpan

theorem mean_scaled {ι : Type*} [Fintype ι] (p a : ι → ℝ) {d : ℝ} (hd : 0<d) (q : ℝ) :
    meanTime p (fun i => d*a i) q = d^2*meanTime p a (d*q) := by
  have hl : laplace p (fun i => d*a i) q=laplace p a (d*q) := by
    unfold laplace; apply Finset.sum_congr rfl; intro i _
    rw [show -(d*a i)*q = -(a i)*(d*q) by ring]
  rw [meanTime,meanTime,hl,mul_pow]
  by_cases hz : q=0
  · simp [hz]
  by_cases hF : laplace p a (d*q)=0
  · simp [hF]
  field_simp [hd.ne',hz,hF]

/-- Scale the whole support into [1,B] and pass from square-root rates to rates. -/
theorem feasible_of_contact_family {m : ℕ} (hm : 0<m) (p a x : Fin m → ℝ) {d B C : ℝ}
    (hd : 0<d) (hs : ∑ i,p i=1) (hp : ∀ i,0<p i) (ha : StrictMono a)
    (hb : ∀ i,1≤d*a i ∧ d*a i≤B) (ho : StrictMono x) (hx : ∀ i,0<x i)
    (hcontact : ∀ i,contact p a C (x i)=0 ∧ jet p a C 1 (x i)=0) : feasible m B := by
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hap (i) : 0<a i := pos_of_mul_pos_right (zero_lt_one.trans_le (hb i).1) hd.le
  have hg : ∀ q,0<q → C≤meanTime p a q := by
    apply global_of_contacts p a hp hap hs C (fun i => x (Fin.cast (Fintype.card_fin m) i))
      (fun _ _ hij => ho hij) (fun i => hx _)
    exact fun i => hcontact _
  refine ⟨p,fun i => d*a i,fun i => (x i/d)^2,(fun _ _ hij => mul_lt_mul_of_pos_left (ha hij) hd),hb,hp,hs,?_,?_,?_⟩
  · intro i j hij
    exact pow_lt_pow_left₀ (div_lt_div_of_pos_right (ho hij) hd) (div_pos (hx i) hd).le (by decide)
  · intro i; exact sq_pos_of_pos (div_pos (hx i) hd)
  · intro i y hy
    simp only [timeAtRate,Real.sqrt_sq (div_pos (hx i) hd).le,mean_scaled p a hd]
    rw [mul_div_cancel₀ (x i) hd.ne']
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hh := (level_zero_iff (hx i) (laplace_pos p a hp _)).mp (hcontact i).1
    rw [← hh]
    exact hg _ (mul_pos hd (Real.sqrt_pos.mpr hy))

/-- Final asymptotic reduction. It suffices to construct one physical family
of size k+1 inside the explicit quadratic support interval for every k≥1. -/
theorem growth_of_construction (H : ∀ k : ℕ,0<k → feasible (k+1) (200000*(k:ℝ)^2)) : QuadraticGrowth := by
  have hl : 0<Real.log 16 := Real.log_pos (by norm_num)
  refine ⟨1/(24*Real.log 16),200000,by positivity,by positivity,2,?_⟩
  intro m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have hk : 0<k := by omega
  have hf := H k hk
  have hn : {B | feasible (k+1) B}.Nonempty := ⟨_,hf⟩
  have hr := quadratic_infimum_lower (by omega : 0<k+1) hn
  refine ⟨hn,?_,?_⟩
  · apply le_trans _ hr
    have hd : 0<24*Real.log 16 := by positivity
    rw [one_div,mul_comm (24*Real.log 16)⁻¹,← div_eq_mul_inv,div_le_div_iff_of_pos_right hd]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  · have hb : BddBelow {B | feasible (k+1) B} := ⟨_, fun _ h => quadratic_feasible_lower (by omega : 0<k+1) h⟩
    have h := csInf_le hb (show 200000*(k:ℝ)^2∈{B | feasible (k+1) B} from hf)
    apply h.trans
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
end ResetSpan
