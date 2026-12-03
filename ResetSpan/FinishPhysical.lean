import ResetSpan.ContactData
import ResetSpan.ReferenceFamily
import ResetSpan.Normalize
import Mathlib.Order.Fin.Tuple

noncomputable section
open Set
namespace ResetSpan.Newton
open ResetSpan.Quadrature

private def physicalWeight {k : ℕ} (z : NodeParams k) (p b : ℝ) : Fin (k+1) → ℝ :=
  Fin.lastCases p (fun i => fastWeights z i/b^2)

private def physicalSupport {k : ℕ} (z : NodeParams k) (b : ℝ) : Fin (k+1) → ℝ :=
  Fin.lastCases 1 (fun i => z.2 i/b)

private theorem physical_laplace {k : ℕ} (z : NodeParams k) (p b q : ℝ) (hb : 0<b) :
    laplace (physicalWeight z p b) (physicalSupport z b) q = profile z p b (q/b)/b^2 := by
  simp only [laplace,Fin.sum_univ_castSucc,physicalWeight,physicalSupport,
    Fin.lastCases_castSucc,Fin.lastCases_last,profile,atomicEval,add_div,Finset.sum_div]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro i _
    rw [show -(z.2 i/b)*q = -(z.2 i)*(q/b) by ring]
    ring
  · rw [show -b*(q/b) = -1*q by field_simp]
    field_simp

/-- Assemble the normalized atomic law, collect its slow and fast double contacts,
and rescale the support into the claimed quadratic span. -/
theorem feasible_of_physical_contacts {k : ℕ} (hk : 0<k) (δ p C b : ℝ) (z : NodeParams k)
    (hb : b=referenceScale k) (hδ : 0<δ) (hz : z ∈ admissibleNodes k b)
    (hn : p+fastMass b z=1)
    (hmax : ∀ q ∈ Icc (1:ℝ) 3,(1+C*q^2)*profile z p b (q/b)/b^2-1 ≤ 0)
    (hslow : ∃ q ∈ Ioo (1:ℝ) 3,(1+C*q^2)*profile z p b (q/b)/b^2-1=0)
    (hfast : ∀ j : Fin k, let s : ℝ := 1+(j.val:ℝ)*δ
      ((b^2)⁻¹+C*s^2)*profile z p b s=1 ∧
      ((b^2)⁻¹+C*s^2)*profileSlope z p b s+2*C*s*profile z p b s=0) :
    feasible (k+1) ((18250/59)*(k:ℝ)^2) := by
  have hk' : 1≤(k:ℝ) := by exact_mod_cast hk
  have hscale : b=500*(k:ℝ) := hb
  have hb' : 0<b := by linarith
  have hbp : 3<b := by linarith
  have hkp : 0<(k:ℝ) := by linarith
  have hp : 0<p := by linarith [hz.2.2]
  let P := physicalWeight z p b
  let A := physicalSupport z b
  have hy (i : Fin k) : 0<z.2 i := lt_trans (by positivity) (hz.2.1 i).2.1
  have hP : ∀ i,0<P i := by
    refine Fin.lastCases (by simpa [P,physicalWeight] using hp) (fun i => ?_)
    simp only [P,physicalWeight,Fin.lastCases_castSucc,fastWeights]
    exact div_pos (mul_pos (hz.2.1 i).1 (Real.exp_pos (z.2 i))) (sq_pos_of_pos hb')
  have hA : ∀ i,0<A i := Fin.lastCases (by norm_num [A,physicalSupport])
    (fun i => by simpa only [A,physicalSupport,Fin.lastCases_castSucc] using div_pos (hy i) hb')
  have hsum : ∑ i,P i=1 := by
    rw [Fin.sum_univ_castSucc]
    simpa only [P,physicalWeight,Fin.lastCases_castSucc,Fin.lastCases_last,
      ← Finset.sum_div,fastWeights,fastMass,add_comm p] using hn
  have horder : StrictMono A := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro j hj
      exact False.elim ((not_lt_of_ge (Fin.le_last j)) hj)
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro _
        simp only [A,physicalSupport,Fin.lastCases_castSucc,Fin.lastCases_last]
        exact (div_lt_one hb').mpr (hz.2.1 i).2.2
      · intro hij
        simp only [A,physicalSupport,Fin.lastCases_castSucc]
        exact div_lt_div_of_pos_right (hz.1 (show i<j from hij)) hb'
  let d := 73*(k:ℝ)*b/118
  have hd : 0<d := by dsimp [d]; positivity
  have cap : d=(18250/59)*(k:ℝ)^2 := by dsimp [d]; rw [hscale]; ring
  have hbound : ∀ i,1≤d*A i ∧ d*A i≤(18250/59)*(k:ℝ)^2 := by
    refine Fin.lastCases ?_ (fun i => ?_)
    · simp only [A,physicalSupport,Fin.lastCases_last]
      rw [mul_one,cap]
      constructor
      · nlinarith [sq_nonneg ((k:ℝ)-1)]
      · rfl
    · simp only [A,physicalSupport,Fin.lastCases_castSucc]
      rw [show d*(z.2 i/b)=73*(k:ℝ)*z.2 i/118 by dsimp [d]; field_simp]
      have hlow := (div_lt_iff₀ (show 0<73*(k:ℝ) by positivity)).mp (hz.2.1 i).2.1
      have hhi := mul_le_mul_of_nonneg_left (hz.2.1 i).2.2.le (show 0≤73*(k:ℝ) by positivity)
      constructor
      · linarith
      · rw [← cap]; dsimp [d]; linarith only [hhi]
  have hphys (q : ℝ) : contact P A C q=(1+C*q^2)*profile z p b (q/b)/b^2-1 := by
    rw [contact,physical_laplace z p b q hb']; ring
  obtain ⟨slow,hs,hzero⟩ := hslow
  have slowPair : contact P A C slow=0 ∧ jet P A C 1 slow=0 := by
    have eq : contact P A C slow=0 := (hphys slow).trans hzero
    have hm : IsMaxOn (contact P A C) (Icc 1 3) slow := by
      intro q hq
      change contact P A C q ≤ contact P A C slow
      rw [eq,hphys]; exact hmax q hq
    exact ⟨eq,(hm.isLocalMax (Icc_mem_nhds hs.1 hs.2)).hasDerivAt_eq_zero (contact_deriv P A hA C slow)⟩
  let S (j : Fin k) : ℝ := 1+(j.val:ℝ)*δ
  have hS (j : Fin k) : 1≤S j := by dsimp [S]; linarith [mul_nonneg (Nat.cast_nonneg j.val) hδ.le]
  have physicalFast (s : ℝ) : contact P A C (b*s)=((b^2)⁻¹+C*s^2)*profile z p b s-1 := by
    rw [hphys,mul_div_cancel_left₀ s hb'.ne']
    field_simp
  have fastPair (j : Fin k) : contact P A C (b*S j)=0 ∧ jet P A C 1 (b*S j)=0 := by
    obtain ⟨hv,hdv⟩ := hfast j
    change ((b^2)⁻¹+C*(S j)^2)*profile z p b (S j)=1 at hv
    change ((b^2)⁻¹+C*(S j)^2)*profileSlope z p b (S j)+2*C*(S j)*profile z p b (S j)=0 at hdv
    refine ⟨by rw [physicalFast,hv,sub_self],?_⟩
    have h1 := (contact_deriv P A hA C (b*S j)).comp (S j) ((hasDerivAt_id (S j)).const_mul b)
    have h2 := (((((hasDerivAt_id (S j)).pow 2).const_mul C).const_add ((b^2)⁻¹)).mul
      (profile_deriv z p b (S j))).sub_const 1
    have hderiv : HasDerivAt (fun x => contact P A C (b*x)) 0 (S j) := by
      simp_rw [physicalFast]
      convert h2 using 1 <;> simp only [Pi.pow_apply,id_eq, Nat.cast_ofNat, Nat.reduceSub,
        pow_one,mul_one,Pi.mul_apply] <;> first | rfl | linear_combination -hdv
    have ee := hderiv.unique h1
    simp only [mul_one] at ee
    exact (mul_eq_zero.mp ee.symm).resolve_right hb'.ne'
  let X : Fin (k+1) → ℝ := Fin.cons slow (fun j => b*S j)
  have hX : StrictMono X := by
    apply Fin.strictMono_cons.mpr
    constructor
    · intro j
      have := mul_le_mul_of_nonneg_left (hS j) hb'.le
      linarith [hs.2]
    · intro i j hij
      apply mul_lt_mul_of_pos_left _ hb'
      change 1+(i.val:ℝ)*δ < 1+(j.val:ℝ)*δ
      linarith [mul_lt_mul_of_pos_right (by exact_mod_cast hij : (i.val:ℝ) < j.val) hδ]
  have hXp : ∀ i,0<X i := Fin.cases (by change 0<slow; linarith [hs.1]) (fun j =>
    mul_pos hb' (by linarith [hS j]))
  exact feasible_of_contact_family (by omega) P A X hd hsum hP horder hbound hX hXp
    (Fin.cases slowPair fastPair)

/-- The same construction with fast contacts supplied by the Newton residual. -/
theorem feasible_of_physical_residual {k : ℕ} (hk : 0<k) (δ p C b : ℝ) (z : NodeParams k)
    (hb : b=referenceScale k) (hδ : 0<δ) (hz : z ∈ admissibleNodes k b)
    (hn : p+fastMass b z=1)
    (hmax : ∀ q ∈ Icc (1:ℝ) 3,(1+C*q^2)*profile z p b (q/b)/b^2-1 ≤ 0)
    (hslow : ∃ q ∈ Ioo (1:ℝ) 3,(1+C*q^2)*profile z p b (q/b)/b^2-1=0)
    (hr : residual k b ((δ,p,C),z)=0) : feasible (k+1) ((18250/59)*(k:ℝ)^2) :=
  feasible_of_physical_contacts hk δ p C b z hb hδ hz hn hmax hslow
    (fun j => contact_equations j.isLt δ p C b z hr)

end ResetSpan.Newton
