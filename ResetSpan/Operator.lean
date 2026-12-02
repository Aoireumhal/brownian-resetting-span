import ResetSpan.Kernel
import ResetSpan.Model

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace ResetSpan
open Transform

def factor : List ℝ → ℝ → ℝ
  | [], _ => 1
  | b::bs, t => (b-t)*factor bs t

def density (bs : List ℝ) (a t : ℝ) := factor bs t * min t a

theorem density_nil (a : ℝ) : density [] a = (fun t => min t a) := by funext t; simp [density,factor]

theorem density_cons (bs : List ℝ) (b a : ℝ) : density (b::bs) a = (fun t => (b-t)*density bs a t) := by
  funext t; simp [density,factor,mul_assoc]

theorem admissibleDensity (bs : List ℝ) {a : ℝ} (ha : 0 < a) : Admissible (density bs a) := by
  induction bs with
  | nil => simpa only [density_nil] using minAdmissible a ha
  | cons b bs ih => simpa only [density_cons] using mulLinear ih b

def signedTerm (bs : List ℝ) (a C q : ℝ) :=
  lap (density bs a) q - C * factor bs a * kernel q a

def signed {ι : Type*} [Fintype ι] (p a : ι → ℝ) (bs : List ℝ) (C q : ℝ) :=
  ∑ i, p i * signedTerm bs (a i) C q

private theorem signedTerm_step (bs : List ℝ) (b a C q : ℝ) (ha : 0 < a) (hq : 0 < q) :
    HasDerivAt (signedTerm bs a C) (signedTerm (b::bs) a C q - b*signedTerm bs a C q) q := by
  have hw := admissibleDensity bs ha
  have he := (((hasDerivAt_id q).neg.mul_const a).exp).const_mul (C*factor bs a)
  have hd := (derivLap hw hq).sub he
  have ht := transfer hw b hq
  have hdens : density (b::bs) a = fun t => (b-t)*density bs a t := by
    funext t; simp [density,factor,mul_assoc]
  convert hd using 1
  · rfl
  · simp only [signedTerm,hdens,ht,factor,kernel,id_eq,Pi.neg_apply]
    ring

theorem signedStep {ι : Type*} [Fintype ι] (p a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (bs : List ℝ) (b C q : ℝ) (hq : 0 < q) :
    HasDerivAt (fun z => Real.exp (b*z)*signed p a bs C z)
      (Real.exp (b*q)*signed p a (b::bs) C q) q := by
  have hs := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (signedTerm_step bs b (a i) C q (ha i) hq).const_mul (p i))
  have he := ((hasDerivAt_id q).const_mul b).exp
  convert he.mul hs using 1
  · rfl
  · simp only [signed,Finset.mul_sum,Pi.mul_apply,id_eq,mul_one]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem signed_nil {ι : Type*} [Fintype ι] (p a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hs : ∑ i,p i = 1) (C q : ℝ) (hq : 0 < q) :
    signed p a [] C q = (1-laplace p a q)/q^2 - C*laplace p a q := by
  unfold signed laplace
  simp only [signedTerm,density_nil,factor,one_mul,mul_one,kernel]
  simp_rw [lap_min (ha _) hq]
  calc ∑ i, p i * ((1-Real.exp (-(a i)*q))/q^2 - C*Real.exp (-q*a i)) =
        ∑ i, (p i/q^2 - p i*Real.exp (-a i*q)/q^2 - C*(p i*Real.exp (-a i*q))) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [show -q*a i = -a i*q by ring]
          ring
       _ = _ := by
         rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.sum_div,← Finset.mul_sum,hs]
         ring

def doubled : List ℝ → List ℝ
  | [] => []
  | a::xs => a::a::doubled xs

theorem doubled_length (xs : List ℝ) : (doubled xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [doubled,ih]; omega

theorem doubled_factor_nonneg (xs : List ℝ) (t : ℝ) : 0 ≤ factor (doubled xs) t := by
  induction xs with
  | nil => simp [doubled,factor]
  | cons a xs ih =>
    simp only [doubled,factor,← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) ih

theorem doubled_factor_pos (xs : List ℝ) {t : ℝ} (ht : t ∉ xs) : 0 < factor (doubled xs) t := by
  induction xs with
  | nil => simp [doubled,factor]
  | cons a xs ih =>
    simp only [List.mem_cons,not_or] at ht
    simp only [doubled,factor,← mul_assoc]
    exact mul_pos (mul_self_pos.mpr (sub_ne_zero.mpr (Ne.symm ht.1))) (ih ht.2)

theorem doubled_factor_zero (xs : List ℝ) {a : ℝ} (h : a ∈ xs) : factor (doubled xs) a = 0 := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl|hb
    · simp [doubled,factor]
    · simp [doubled,factor,ih hb]

theorem signed_positive {ι : Type*} [Fintype ι] [Nonempty ι] (p a : ι → ℝ)
    (hp : ∀ i, 0 < p i) (ha : ∀ i, 0 < a i) (xs : List ℝ) (hcovers : ∀ i, a i ∈ xs)
    (C q : ℝ) (hq : 0 < q) : 0 < signed p a (doubled xs) C q := by
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  apply mul_pos (hp i)
  simp only [signedTerm,doubled_factor_zero xs (hcovers i),mul_zero,zero_mul,sub_zero]
  have had := admissibleDensity (doubled xs) (ha i)
  have nonneg : ∀ᵐ t ∂ volume.restrict (Ioi (0:ℝ)), 0 ≤ density (doubled xs) (a i) t * kernel q t := by
    filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with t ht
    exact mul_nonneg (mul_nonneg (doubled_factor_nonneg xs t) (le_min (show 0<t from ht).le (ha i).le)) (Real.exp_pos _).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae nonneg (had.int q hq)).mpr
  apply ((had.cont.mul (contKernel q)).isOpen_support.inter isOpen_Ioi).measure_pos volume
  obtain ⟨u,hu⟩ := exists_nat_gt (xs.map abs).sum
  have hsum : (0:ℝ) ≤ (xs.map abs).sum := List.sum_nonneg (fun x hx => by
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _)
  have hgt : (0:ℝ) < u := hsum.trans_lt hu
  have hnot : (u:ℝ) ∉ xs := by
    intro hh
    have hmem : |(u:ℝ)| ∈ xs.map abs := List.mem_map.mpr ⟨(u:ℝ),hh,rfl⟩
    have hle : |(u:ℝ)| ≤ (xs.map abs).sum := List.single_le_sum (l := xs.map abs)
      (fun x hx => by obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _) _ hmem
    rw [abs_of_pos hgt] at hle
    linarith
  refine ⟨u,?_,hgt⟩
  exact (mul_pos (mul_pos (doubled_factor_pos xs hnot) (lt_min hgt (ha i))) (Real.exp_pos _)).ne'

end ResetSpan
