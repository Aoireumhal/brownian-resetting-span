import ResetSpan.SpanContactsReduction
import ResetSpan.SpanContactsChebyshev
import ResetSpan.AtomIdent
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The square cluster reduction Jacobian is invertible once its jet rows
have their physical directional derivative identities. -/

noncomputable section
open Set
namespace ResetSpan.Newton
open Quadrature

private def selectedSites {m n : ℕ} (a : Fin (m+1) → ℝ) (e : Fin n → Fin (m+1)) : Finset ℝ :=
  Finset.univ.image (a ∘ e)

/-- Affine-exponential variation of the Laplace sum under perturbing every
weight and the selected interior sites. -/
def reductionVariation {m n l : ℕ} (p a : Fin (m+1) → ℝ) (e : Fin n → Fin (m+1))
    (z : ReductionState m n l) : ℝ → ℝ :=
  affineExponential (Finset.univ.image a) (atomCoeff a z.1)
    (atomCoeff (a ∘ e) (fun j => -(p (e j))*z.2.1 j))

theorem reductionVariation_eq_sum {m n l : ℕ}
    (p a : Fin (m+1) → ℝ) (e : Fin n → Fin (m+1)) (z : ReductionState m n l) (q : ℝ) :
    reductionVariation p a e z q =
      (∑ i, z.1 i*Real.exp (-a i*q)) +
      ∑ j, (-(p (e j))*z.2.1 j)*(q*Real.exp (-a (e j)*q)) := by
  unfold reductionVariation affineExponential
  simp only [add_mul,Finset.sum_add_distrib,mul_assoc]
  rw [atomCoeff_sum,atomCoeff_sum]
  · simp [mul_assoc]
  · intro j
    exact Finset.mem_image.mpr ⟨e j,Finset.mem_univ _,rfl⟩
  · intro i
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

/-- The endpoint-sparing Jacobian is determined by the normalization and
all but the last Taylor row at each cluster. The final rows then determine
the center directions. -/
theorem clusterReductionMap_invertible_of_kernel_conditions {m n l : ℕ}
    (p a : Fin (m+1) → ℝ) (c : Fin l → ℝ) (e : Fin n → Fin (m+1)) (b : Fin l → ℕ)
    (hp : ∀ i,0<p i) (ha : Function.Injective a) (he : Function.Injective e)
    (hc : StrictMono c) (hcpos : ∀ i,0<c i) (hb : ∀ i,0<b i)
    (hcount : ∑ i,b i=m+1) (hdim : n+l=m+2)
    (T : ReductionState m n l →L[ℝ] ℝ × (∀ i : Fin l, V (2*b i)))
    (hleading : ∀ z, T z=0 → reductionVariation p a e z 0=0 ∧
      ∀ i j, j<2*b i-1 → iteratedDeriv j (reductionVariation p a e z) (c i)=0)
    (hcenter : ∀ z, T z=0 → z.1=0 → z.2.1=0 → z.2.2=0) :
    T.IsInvertible := by
  classical
  have hker : Function.Injective T.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨hzero,hjets⟩ := hleading z hz
    let u := 1+∑ i,c i
    have hu (i : Fin l) : c i<u := by
      have h := Finset.single_le_sum (fun j _ => (hcpos j).le) (Finset.mem_univ i)
      dsimp [u]
      linarith only [h]
    have hu0 : 0<u := by
      dsimp [u]
      linarith only [Finset.sum_nonneg (s:=Finset.univ) (fun i _ => (hcpos i).le)]
    let k (i : Fin l) := 2*b i-2
    have hk (i : Fin l) : k i+1=2*b i-1 := by dsimp [k]; have := hb i; omega
    have hsum : 1 + ∑ i, (k i+1) = m+1+n := by
      have heq : (∑ i, (k i+1)) + l = 2*(m+1) := by
        have hx (i : Fin l) : k i+1+1 = 2*b i := by have := hk i; have := hb i; omega
        calc
          (∑ i, (k i+1)) + l = ∑ i, (k i+1+1) := by simp [Finset.sum_add_distrib]
          _ = ∑ i, 2*b i := Finset.sum_congr rfl (fun i _ => hx i)
          _ = 2*(m+1) := by rw [← Finset.mul_sum,hcount]
      omega
    have hcJ : JetZeros (reductionVariation p a e z) u 0 (∑ i, (k i+1)) :=
      JetZeros.of_strictMono c k hc hcpos hu (fun i j hji => hjets i j (lt_of_le_of_lt hji (by rw [← hk]; exact Nat.lt_succ_self _)))
    have hJ : JetZeros (reductionVariation p a e z) u (-1) (m+1+n) := by
      rw [← hsum]
      exact JetZeros.cons (q:=0) (k:=0) (by norm_num) hu0
        (fun j hj => by rwa [Nat.eq_zero_of_le_zero hj,iteratedDeriv_zero]) hcJ
    let s := Finset.univ.image a
    let d := selectedSites a e
    let w := atomCoeff a z.1
    let v := atomCoeff (a ∘ e) (fun j => -(p (e j))*z.2.1 j)
    have hs : s.card=m+1 := by simp [s,Finset.card_image_of_injective _ ha]
    have hd : d.card=n := by simp [d,selectedSites,Finset.card_image_of_injective _ (ha.comp he)]
    have hv (x : ℝ) (hx : x∉d) : v x=0 :=
      atomCoeff_zero _ _ _ (by
        rintro ⟨i,hi⟩
        exact hx (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩))
    have hc0 : ∀ x∈s,w x=0 ∧ v x=0 := by
      apply affineExponential_chebyshev s d w v hv
      rwa [hs,hd]
    have hwz : z.1=0 := by
      funext i
      have h := (hc0 (a i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).1
      simpa only [w,atomCoeff_at _ _ ha,Pi.zero_apply] using h
    have hvz : z.2.1=0 := by
      funext i
      have h := (hc0 (a (e i)) (Finset.mem_image.mpr ⟨e i,Finset.mem_univ _,rfl⟩)).2
      change atomCoeff (a ∘ e) (fun j => -(p (e j))*z.2.1 j) ((a ∘ e) i)=0 at h
      rw [atomCoeff_at _ _ (ha.comp he)] at h
      exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (hp (e i)).ne')
    exact Prod.ext hwz (Prod.ext hvz (hcenter z hz hwz hvz))
  have hfin : Module.finrank ℝ (ReductionState m n l) =
      Module.finrank ℝ (ℝ × (∀ i : Fin l, V (2*b i))) := by
    simp only [ReductionState,V,Module.finrank_prod,Module.finrank_self,Module.finrank_fin_fun]
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun,←Finset.mul_sum,hcount]
    omega
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hker
  exact ⟨(LinearEquiv.ofBijective T.toLinearMap ⟨hker,hsur⟩).toContinuousLinearEquiv,rfl⟩

end ResetSpan.Newton
