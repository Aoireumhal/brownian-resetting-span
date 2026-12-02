import ResetSpan.SpanContactsJetRolle
import ResetSpan.Saturation

/-! No additional contact jet can occur after the Brownian contact order saturates. -/

noncomputable section
open scoped Topology
open Set Filter
namespace ResetSpan

variable {ι : Type*} [Fintype ι]

private theorem signed_deriv (p a : ι → ℝ) (ha : ∀ i, 0<a i)
    (ls : List ℝ) (b C q : ℝ) (hq : 0<q) :
    HasDerivAt (signed p a ls C) (signed p a (b::ls) C q - b*signed p a ls C q) q := by
  have hE (x : ℝ) : Real.exp (-b*x)*Real.exp (b*x)=1 := by
    rw [← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
  have hh := (((hasDerivAt_id q).const_mul (-b)).exp).mul (signedStep p a ha ls b C q hq)
  convert hh using 1
  · funext x
    simp only [Pi.mul_apply,id_eq,← mul_assoc,hE,one_mul]
  · simp only [id_eq,mul_one]
    rw [show Real.exp (-b*q)*(-b)*(Real.exp (b*q)*signed p a ls C q) +
      Real.exp (-b*q)*(Real.exp (b*q)*signed p a (b::ls) C q) =
      (Real.exp (-b*q)*Real.exp (b*q))*
        (signed p a (b::ls) C q - b*signed p a ls C q) by ring,hE q,one_mul]

private theorem signed_smoothOn (p a : ι → ℝ) (ha : ∀ i, 0<a i)
    (hs : ∑ i,p i=1) (C : ℝ) :
    ∀ (ls : List ℝ) (n : ℕ), ContDiffOn ℝ n (signed p a ls C) (Ioi 0) := by
  intro ls
  induction ls with
  | nil =>
    intro n
    have hl : ContDiff ℝ ⊤ (laplace p a) := by unfold laplace; fun_prop
    have h : ContDiffOn ℝ n (fun q => (1-laplace p a q)/q^2 - C*laplace p a q) (Ioi 0) := by
      have hf : ContDiffOn ℝ n (laplace p a) (Ioi 0) := (hl.of_le (by simp)).contDiffOn
      have hg : ContDiffOn ℝ n (fun q : ℝ => q^2) (Ioi 0) := by fun_prop
      exact ((contDiffOn_const.sub hf).div hg (fun q hq => (sq_pos_of_pos hq).ne')).sub
        (contDiffOn_const.mul hf)
    exact h.congr (fun q hq => signed_nil p a ha hs C q hq)
  | cons b ls ih =>
    intro n
    have hn : (n:WithTop ℕ∞)+1 = ((n+1:ℕ):WithTop ℕ∞) := by norm_cast
    have hs' := (ih (n+1)).deriv_of_isOpen isOpen_Ioi (m:=n) (by rw [hn])
    have hconst : ContDiffOn ℝ n (fun _ : ℝ => b) (Ioi 0) := contDiffOn_const
    refine (hs'.add (hconst.mul (ih n))).congr ?_
    intro q hq
    rw [(signed_deriv p a ha ls b C q hq).deriv]
    ring

private theorem signed_jet_vanish (p a : ι → ℝ) (ha : ∀ i, 0<a i)
    (hs : ∑ i,p i=1) (ls : List ℝ) (b C q : ℝ) (hq : 0<q) (k : ℕ)
    (h : ∀ j≤k+1, iteratedDeriv j (signed p a ls C) q=0) :
    iteratedDeriv k (signed p a (b::ls) C) q=0 := by
  have he : signed p a (b::ls) C =ᶠ[𝓝 q]
      (fun x => deriv (signed p a ls C) x+b*signed p a ls C x) := by
    filter_upwards [Ioi_mem_nhds hq] with x hx
    rw [(signed_deriv p a ha ls b C x hx).deriv]
    ring
  rw [he.iteratedDeriv_eq]
  have hf := (signed_smoothOn p a ha hs C ls (k+1)).contDiffAt (Ioi_mem_nhds hq)
  exact deriv_add_const_mul_vanish (by exact_mod_cast hf) h

private theorem signed_zero_of_contact_jet [Nonempty ι] (p a : ι → ℝ) (ha : ∀ i, 0<a i)
    (hs : ∑ i,p i=1) (C q : ℝ) (hq : 0<q) {k : ℕ}
    (hz : ∀ j≤k, iteratedDeriv j (contact p a C) q=0) :
    iteratedDeriv k (signed p a [] C) q=0 := by
  have he : signed p a [] C =ᶠ[𝓝 q]
      contact p a C * (fun x => (-1:ℝ)/x^2) := by
    filter_upwards [Ioi_mem_nhds hq] with x hx
    rw [signed_eq_contact p a ha hs C x hx]
    simp only [Pi.mul_apply]
    ring
  rw [he.iteratedDeriv_eq]
  have hh : ContDiff ℝ ⊤ (laplace p a) := by unfold laplace; fun_prop
  have hc : ContDiff ℝ ⊤ (contact p a C) := by unfold contact; fun_prop
  exact mul_iteratedDeriv_eq_zero (hc.of_le (by simp)).contDiffAt
    (by fun_prop (disch := exact (sq_pos_of_pos hq).ne')) hz

/-- Counting arbitrary multiplicities, no positive contact family can exceed
twice the number of physical sites. -/
theorem contact_order_capacity [Nonempty ι] (p a : ι → ℝ) (hp : ∀ i, 0<p i)
    (ha : ∀ i, 0<a i) (hs : ∑ i,p i=1) (C : ℝ) {m : ℕ} {l u : ℝ} (hl : 0≤l)
    (hz : JetZeros (contact p a C) u l m) : m≤2*Fintype.card ι := by
  classical
  by_contra! hlt
  let xs := (Finset.univ : Finset ι).toList.map a
  let steps := (doubled xs).reverse
  have hlen : steps.length=2*Fintype.card ι := by simp [steps,xs,doubled_length]
  have hcover (i : ι) : a i∈xs := List.mem_map.mpr ⟨i,by simp,rfl⟩
  have hj : JetZeros (signed p a [] C) u l (steps.length+1) := by
    refine (hz.take (by omega : steps.length+1≤m)).transfer hl ?_
    intro q hq k h j hj
    exact signed_zero_of_contact_jet p a ha hs C q hq.1 (fun i hi => h i (hi.trans hj))
  obtain ⟨q,hq,hzero⟩ := JetZeros.weightedList (fun ls => signed p a ls C)
    (fun ls b q hq => signedStep p a ha ls b C q (hl.trans_lt hq.1))
    (fun ls b q hq k => signed_jet_vanish p a ha hs ls b C q (hl.trans_lt hq.1) k) steps [] hj
  simp only [steps,List.reverse_reverse,List.append_nil] at hzero
  exact (signed_positive p a hp ha xs hcover C q (hl.trans_lt hq.1)).ne' hzero

end ResetSpan
