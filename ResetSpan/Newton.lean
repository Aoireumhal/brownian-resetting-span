import ResetSpan.HermitePolynomial
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
noncomputable section
open Polynomial Set
namespace ResetSpan.Newton
abbrev V (n : ℕ) := Fin n → ℝ
abbrev End (n : ℕ) := V n →L[ℝ] V n

/-- An out-of-range coordinate is the zero vector. -/
def unitVec (n i : ℕ) : V n := fun j => if j.val=i then 1 else 0

def columns {n : ℕ} (c : Fin n → V n) : End n := LinearMap.toContinuousLinearMap {
  toFun := fun v => ∑ i, v i • c i
  map_add' := by intro u v; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro r v; simp [Finset.smul_sum,smul_smul] }

theorem columns_on_unit {n : ℕ} (c : Fin n → V n) (i : Fin n) :
    columns c (unitVec n i.val)=c i := by
  change (∑ j, unitVec n i.val j • c j)=_
  rw [Finset.sum_eq_single i]
  · simp [unitVec]
  · intro j _ hne
    simp [unitVec,show j.val≠i.val from fun h => hne (Fin.ext h)]
  · simp

theorem unitVec_end {n i : ℕ} (h : n ≤ i) : unitVec n i=0 := by
  funext j
  simp [unitVec,show j.val≠i from by omega]

theorem expand {n : ℕ} (v : V n) : ∑ i : Fin n, v i • unitVec n i.val=v := by
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [unitVec]
  · intro i _ hne
    simp [unitVec,show j.val≠i.val from fun h => hne (Fin.ext h.symm)]
  · simp

def shift (n : ℕ) : End n := columns (fun i => unitVec n (i.val+1))
def diagonal (n : ℕ) : End n := columns (fun i => ((i.val/2 : ℕ):ℝ) • unitVec n i.val)
def operator (n : ℕ) (δ : ℝ) : End n := shift n + δ • diagonal n

theorem operator_on_unit {n : ℕ} (δ : ℝ) (i : Fin n) :
    operator n δ (unitVec n i.val) =
      unitVec n (i.val+1) + ((((i.val/2 : ℕ):ℝ)*δ) • unitVec n i.val) := by
  simp [operator,shift,diagonal,columns_on_unit,smul_smul,mul_comm]

theorem shift_power (n r : ℕ) : (shift n ^ r) (unitVec n 0) = unitVec n r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',mul_apply_eq_comp,ih]
    by_cases h : r<n
    · exact columns_on_unit _ (⟨r,h⟩ : Fin n)
    · rw [unitVec_end (by omega : n≤r),map_zero,unitVec_end (by omega : n≤r+1)]

def basisPoly (δ : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => (X-C (((n/2 : ℕ):ℝ)*δ))*basisPoly δ n

theorem full_double (δ : ℝ) {k j : ℕ} (hj : j<k) :
    (basisPoly δ (2*k)).eval (j*δ)=0 ∧ (basisPoly δ (2*k)).derivative.eval (j*δ)=0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have eq : 2*(k+1)=2*k+1+1 := by omega
    have h1 : (2*k+1)/2=k := by omega
    have h0 : (2*k)/2=k := by omega
    rw [eq,basisPoly,basisPoly,h1,h0]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
    · obtain ⟨a,b⟩ := ih hj
      simp [derivative_mul,a,b]
    · simp [derivative_mul]

def row {n : ℕ} (f : Fin n → ℝ) : V n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
  toFun := fun v => ∑ i, v i*f i
  map_add' := by intro x y; simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by intro r v; simp [Finset.mul_sum,mul_assoc] }

theorem row_on_unit {n : ℕ} (f : Fin n → ℝ) (i : Fin n) : row f (unitVec n i.val) = f i := by
  change (∑ j, unitVec n i.val j*f j)=_
  rw [Finset.sum_eq_single i]
  · simp [unitVec]
  · intro j _ hne
    simp [unitVec,show j.val≠i.val from fun h => hne (Fin.ext h)]
  · simp

def value (n : ℕ) (δ z : ℝ) : V n →L[ℝ] ℝ := row (fun i => (basisPoly δ i.val).eval z)
def slope (n : ℕ) (δ z : ℝ) : V n →L[ℝ] ℝ := row (fun i => (basisPoly δ i.val).derivative.eval z)

/-- In the Newton basis, quotient multiplication intertwines the value and
slope at every repeated node, including the boundary column. -/
theorem intertwines {k j : ℕ} (hj : j<k) (δ : ℝ) (v : V (2*k)) :
    value (2*k) δ (j*δ) (operator (2*k) δ v) = (j*δ)*value (2*k) δ (j*δ) v ∧
    slope (2*k) δ (j*δ) (operator (2*k) δ v) =
      value (2*k) δ (j*δ) v + (j*δ)*slope (2*k) δ (j*δ) v := by
  let z : ℝ := j*δ
  let L := value (2*k) δ z
  let D := slope (2*k) δ z
  let B := operator (2*k) δ
  have hd := full_double δ hj
  have hv (r : ℕ) (hr : r≤2*k) :
      L (unitVec (2*k) r)=(basisPoly δ r).eval z ∧
      D (unitVec (2*k) r)=(basisPoly δ r).derivative.eval z := by
    rcases lt_or_eq_of_le hr with h|rfl
    · exact ⟨row_on_unit _ (⟨r,h⟩ : Fin (2*k)),row_on_unit _ (⟨r,h⟩ : Fin (2*k))⟩
    · rw [unitVec_end le_rfl,map_zero,map_zero]
      exact ⟨hd.1.symm,hd.2.symm⟩
  have hu (i : Fin (2*k)) :
      L (B (unitVec (2*k) i.val))=z*L (unitVec (2*k) i.val) ∧
      D (B (unitVec (2*k) i.val))=L (unitVec (2*k) i.val)+z*D (unitVec (2*k) i.val) := by
    dsimp only [B]
    rw [operator_on_unit δ i]
    have a := hv i.val i.isLt.le
    have b := hv (i.val+1) (by omega)
    simp only [map_add,map_smul,smul_eq_mul,a.1,a.2,b.1,b.2,basisPoly,
      derivative_mul,derivative_sub,derivative_C,derivative_X,eval_sub,eval_C,eval_X,
      eval_mul,eval_add,eval_one,eval_zero]
    constructor <;> ring
  change L (B v)=z*L v ∧ D (B v)=L v+z*D v
  rw [← expand v]
  simp only [map_sum,map_smul,smul_eq_mul,fun i => (hu i).1,fun i => (hu i).2,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  constructor <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem initial_evaluation {k j : ℕ} (hj : j<k) (δ : ℝ) :
    value (2*k) δ (j*δ) (unitVec (2*k) 0)=1 ∧
    slope (2*k) δ (j*δ) (unitVec (2*k) 0)=0 := by
  let i : Fin (2*k) := ⟨0,by omega⟩
  have h1 := row_on_unit (fun h : Fin (2*k) => (basisPoly δ h.val).eval (j*δ)) i
  have h2 := row_on_unit (fun h : Fin (2*k) => (basisPoly δ h.val).derivative.eval (j*δ)) i
  simpa [i,basisPoly,value,slope] using And.intro h1 h2

theorem exp_shift_coordinate {n : ℕ} (a : ℝ) (i : Fin n) :
    (NormedSpace.exp (a • shift n)) (unitVec n 0) i =
      a^i.val/(i.val.factorial : ℝ) := by
  let L : End n →L[ℝ] ℝ := (ContinuousLinearMap.proj i) ∘L
    (ContinuousLinearMap.apply ℝ (V n) (unitVec n 0))
  have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (a • shift n)).mapL L
  have hev (r : ℕ) : L ((r.factorial:ℝ)⁻¹ • (a • shift n)^r) =
      (r.factorial:ℝ)⁻¹ * (a^r * unitVec n r i) := by
    simp [L,smul_pow,shift_power,smul_eq_mul]
  change L (NormedSpace.exp (a • shift n))=_
  rw [← hsum.tsum_eq]
  simp_rw [hev]
  rw [tsum_eq_single i.val]
  · simp [unitVec,div_eq_inv_mul]
  · intro r hne
    simp [unitVec,hne.symm]

theorem shift_coord_zero {n : ℕ} (h : 0<n) (v : V n) : shift n v ⟨0,h⟩ = 0 := by
  change (∑ i : Fin n, v i • unitVec n (i.val+1)) ⟨0,h⟩=_
  simp [Finset.sum_apply,unitVec]

theorem shift_coord_succ {n r : ℕ} (h : r+1<n) (v : V n) :
    shift n v ⟨r+1,h⟩ = v ⟨r,by omega⟩ := by
  change (∑ i : Fin n, v i • unitVec n (i.val+1)) ⟨r+1,h⟩=_
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single (⟨r,by omega⟩ : Fin n)]
  · simp [unitVec]
  · intro i _ hne
    have : r≠i.val := fun h' => hne (Fin.ext h'.symm)
    simp [unitVec,this]
  · simp

end ResetSpan.Newton
