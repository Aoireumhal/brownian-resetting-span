import ResetSpan.GaussRule
import ResetSpan.Alternation
import ResetSpan.Lower
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Finset.Sort
noncomputable section
open Polynomial Set
namespace ResetSpan.Quadrature

private theorem altDerivatives (F : ℕ → ℝ → ℝ)
    (hd : ∀ n, WeightedStep (F n) (F (n+1)) 0) {l u : ℝ} (hl : 0≤l) :
    ∀ n j, Alt (F j) (parity n) l u (n+1) → ∃ z, l<z ∧ z<u ∧ F (j+n) z≤0
  | 0,j,⟨z,hz,hu,hs,_⟩ => ⟨z,hz,hu,by simpa [Side,parity] using hs⟩
  | n+1,j,hh => by
    have ht := altStep (hd j) hl hh
    obtain ⟨z,hz,hu,he⟩ := altDerivatives F hd hl n (j+1) (by simpa [parity] using ht)
    exact ⟨z,hz,hu,by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using he⟩

/-- Hermite interpolation at positive nodes of even contact is a global
minorant of the exponential. The degree may be strictly smaller than 2k−1. -/
theorem hermite_minorant {k : ℕ} (hk : 0<k) (s : Finset ℝ) (hs : s.card=k)
    (hx : ∀ x∈s, 0<x) (p : ℝ[X]) (hd : p.natDegree<2*k)
    (hv : ∀ x∈s, p.eval x=Real.exp x ∧ p.derivative.eval x=Real.exp x)
    (y : ℝ) (hy : 0<y) : p.eval y≤Real.exp y := by
  classical
  by_contra! hneg
  let f := fun (j : ℕ) (z : ℝ) => Real.exp z - (derivative^[j] p).eval z
  have step (j) : WeightedStep (f j) (f (j+1)) 0 := by
    intro z _
    simp only [zero_mul,Real.exp_zero,one_mul,f,Function.iterate_succ_apply']
    convert (
      (Real.hasDerivAt_exp z).sub ((derivative^[j] p).hasDerivAt z)) using 1
  let nodesOrd := s.orderIsoOfFin hs
  let x := fun i : Fin k => (nodesOrd i : ℝ)
  have hpos (i) : 0<x i := hx _ (nodesOrd i).property
  have hord : StrictMono x := fun _ _ h => nodesOrd.strictMono h
  have hpair (i) : f 0 (x i)=0 ∧ f 1 (x i)=0 := by
    obtain ⟨ha,hb⟩ := hv _ (nodesOrd i).property
    change p.eval (x i)=_ at ha
    change p.derivative.eval (x i)=_ at hb
    constructor
    · exact sub_eq_zero.mpr ha.symm
    · exact sub_eq_zero.mpr hb.symm
  let u := 1+y+∑ i,x i
  have hyu : y<u := by
    have hh : 0≤∑ i,x i := Finset.sum_nonneg fun i _ => (hpos i).le
    dsimp [u]; linarith
  have hxu (i) : x i<u := by
    have hh := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset _)) => (hpos j).le)
      (Finset.mem_univ i)
    dsimp [u]; linarith
  have hfy : f 0 y<0 := sub_neg.mpr hneg
  have hh := double_to_alt (step 0) hy hyu hfy.le (fun h => hfy.ne h.1) (sortedChain x hord hpos hxu hpair)
  let n := 2*k-1
  have hn : n+1=2*k := by dsimp [n]; omega
  have hpar : parity n=true := by
    have hh' : parity (n+1)=false := hn ▸ parity_even _
    simpa [parity] using hh'
  obtain ⟨z,_,_,hz⟩ := altDerivatives f step (le_refl 0) n 1 (by rw [hpar,hn]; exact hh)
  have hz' : f (2*k) z≤0 := by convert hz using 2 <;> omega
  simp [f,iterate_derivative_eq_zero hd] at hz'
  exact (Real.exp_pos z).not_ge hz'
end ResetSpan.Quadrature
