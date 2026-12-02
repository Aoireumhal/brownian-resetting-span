import ResetSpan.Alternation
import ResetSpan.Target
noncomputable section
open Set Filter
open scoped Topology
namespace ResetSpan
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem signed_eq_contact (p a : ι → ℝ) (ha : ∀ i, 0 < a i) (hs : ∑ i,p i=1)
    (C q : ℝ) (hq : 0<q) :
    signed p a [] C q = - contact p a C q / q^2 := by
  rw [signed_nil p a ha hs C q hq,contact]
  field_simp [hq.ne']
  <;> ring

theorem signed_pair (p a : ι → ℝ) (ha : ∀ i, 0 < a i) (hs : ∑ i,p i=1)
    {C q : ℝ} (hq : 0<q) (b : ℝ) (hz : contact p a C q = 0 ∧ jet p a C 1 q = 0) :
    signed p a [] C q=0 ∧ signed p a [b] C q=0 := by
  have hfac : DifferentiableAt ℝ (fun z : ℝ => -Real.exp (b*z)/z^2) q := by
    fun_prop (disch := positivity)
  have hder := hfac.hasDerivAt.mul (contact_deriv p a ha C q)
  have hlocal : (fun z : ℝ => -Real.exp (b*z)/z^2 * contact p a C z)
      =ᶠ[𝓝 q] (fun z => Real.exp (b*z)*signed p a [] C z) := by
    filter_upwards [Ioi_mem_nhds hq] with z hz'
    rw [signed_eq_contact p a ha hs _ _ hz']
    ring
  have hh := hder.congr_of_eventuallyEq hlocal.symm
  have he := (signedStep p a ha [] b C q hq).unique hh
  simp only [hz.1,hz.2,mul_zero,zero_mul,add_zero] at he
  exact ⟨by simp [signed_eq_contact p a ha hs C q hq,hz.1],
    (mul_eq_zero.mp he).resolve_left (Real.exp_ne_zero _)⟩

/-- Saturating the number of sites by positive double contacts forces global
optimality. This includes arbitrary locations of the postulated contacts; no
local-extremum, simplicity, or global sign assumption is made. -/
theorem global_of_contacts (p a : ι → ℝ) (hp : ∀ i, 0 < p i) (ha : ∀ i, 0 < a i)
    (hs : ∑ i,p i=1) (C : ℝ) (x : Fin (Fintype.card ι) → ℝ)
    (ho : StrictMono x) (hx : ∀ i, 0 < x i)
    (hcontact : ∀ i, contact p a C (x i)=0 ∧ jet p a C 1 (x i)=0) :
    ∀ y, 0<y → C ≤ meanTime p a y := by
  classical
  intro y hy
  by_contra! hneg
  have hfy : signed p a [] C y < 0 := by
    rw [signed_nil_mean p a hp ha hs C y hy]
    exact mul_neg_of_pos_of_neg (laplace_pos p a hp y) (sub_neg.mpr hneg)
  let sites := (Finset.univ : Finset ι).toList.map a
  have hcov (i : ι) : a i ∈ sites := List.mem_map.mpr ⟨i,by simp,rfl⟩
  have hlen : (doubled sites).length = 2*Fintype.card ι := by simp [doubled_length,sites]
  generalize he : (doubled sites).reverse = steps
  have hsteps : steps.length = 2*Fintype.card ι := by rw [← he,List.length_reverse,hlen]
  have hcard := Fintype.card_pos (α := ι)
  cases steps with
  | nil => simp at hsteps
  | cons b bs =>
    let f := fun (ls : List ℝ) (q : ℝ) => signed p a ls C q
    have hd (ls : List ℝ) (d : ℝ) : WeightedStep (f ls) (f (d::ls)) d := signedStep p a ha ls d C
    have hpair (i) := signed_pair p a ha hs (hx i) b (hcontact i)
    let u := 1+y+∑ i,x i
    have hsum : 0 ≤ ∑ i,x i := Finset.sum_nonneg fun i _ => (hx i).le
    have hyu : y < u := by dsimp [u]; linarith
    have hxu (i) : x i < u := by
      have hh := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset _)) => (hx j).le)
        (Finset.mem_univ i)
      dsimp [u]; linarith
    have hA := double_to_alt (hd [] b) hy hyu hfy.le (fun h => hfy.ne h.1)
      (sortedChain x ho hx hxu hpair)
    have hcount : bs.length+1 = 2*Fintype.card ι := hsteps
    have hpar : parity bs.length=true := by
      have hh : parity (bs.length+1)=false := hcount ▸ parity_even _
      simpa [parity] using hh
    have hA' : Alt (f [b]) (parity bs.length) 0 u (bs.length+1) := by rw [hpar,hcount]; exact hA
    obtain ⟨q,hq,_,hzero⟩ := applyAlt f hd (le_refl 0) bs [b] hA'
    have heq : bs.reverse ++ [b] = doubled sites := by
      have hh := congrArg List.reverse he
      simpa using hh.symm
    change signed p a (bs.reverse ++ [b]) C q ≤ 0 at hzero
    rw [heq] at hzero
    exact (signed_positive p a hp ha sites hcov C q hq).not_ge hzero
end ResetSpan
