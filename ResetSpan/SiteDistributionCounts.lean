import ResetSpan.SincGaussian
import ResetSpan.PhysicalFrequencySlack

/-! Cardinality comparison for high-contact physical nodes and ordinary Laguerre roots. -/

noncomputable section
open Finset Polynomial Filter
open scoped Topology
namespace ResetSpan.Quadrature

/-- The sum of a function with weights and with a polynomial square. -/
def squareSum (s : Finset ℝ) (w g : ℝ → ℝ) (P : ℝ[X]) : ℝ :=
  ∑ x ∈ s, w x * g x * (P.eval x)^2

private theorem nodes_eval_zero {s : Finset ℝ} {x : ℝ} (hx : x ∈ s) :
    (nodes s).eval x = 0 := by
  unfold nodes
  rw [eval_prod]
  exact prod_eq_zero hx (by simp)

private theorem squareSum_pos {s : Finset ℝ} {w : ℝ → ℝ}
    (hw : ∀ x ∈ s, 0 < w x) {P : ℝ[X]} (hp : P ≠ 0) (hd : P.natDegree < s.card) :
    0 < squareSum s w (fun _ => 1) P := by
  classical
  have hex : ∃ x ∈ s, P.eval x ≠ 0 := by
    by_contra! h
    have hc := card_le_degree_of_subset_roots (p:=P) (Z:=s)
      (fun x hx => (mem_roots hp).mpr (h x (Finset.mem_val.mp hx)))
    exact (not_le_of_gt hd) hc
  obtain ⟨x,hx,hp⟩ := hex
  exact sum_pos' (fun y hy => by simpa using mul_nonneg (hw y hy).le (sq_nonneg (P.eval y)))
    ⟨x,hx,by simpa using mul_pos (hw x hx) (sq_pos_of_ne_zero hp)⟩

/-- A polynomial vanishing on the two exceptional sets transfers a strict
sign count whenever the loss in the affine quadratic form is below its margin. -/
theorem compare_sign_count {a s : Finset ℝ} {d : ℕ} (hsize : d ≤ s.card)
    {v w r g : ℝ → ℝ} (hv : ∀ x ∈ a, 0 ≤ v x) (hw : ∀ x ∈ s, 0 < w x)
    {c A η : ℝ} (hc : 0 < c) (hη : η < c*A)
    (hr : ∀ x ∈ s, c ≤ r x) (hA : 0 ≤ A)
    (hclose : ∀ P : ℝ[X], P.natDegree < d →
      |squareSum a v g P - squareSum s (fun x => w x * r x) g P|
        ≤ η * squareSum s w (fun _ => 1) P) :
    d ≤ (a.filter fun x => 0 < g x).card + (s.filter fun x => g x < A).card := by
  classical
  by_contra! hcard
  let T := (a.filter fun x => 0 < g x) ∪ (s.filter fun x => g x < A)
  let P := nodes T
  have hd : P.natDegree < d := by
    rw [nodes_degree]
    exact (Finset.card_union_le _ _).trans_lt hcard
  have hp : P ≠ 0 := (nodes_monic T).ne_zero
  have hnorm := squareSum_pos hw hp (hd.trans_le hsize)
  have ha : squareSum a v g P ≤ 0 := by
    apply sum_nonpos
    intro x hx
    by_cases hg : 0 < g x
    · have hz : P.eval x = 0 := nodes_eval_zero (mem_union_left _ (mem_filter.mpr ⟨hx,hg⟩))
      simp [hz]
    · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hv x hx) (le_of_not_gt hg))
        (sq_nonneg _)
  have hs : (c*A) * squareSum s w (fun _ => 1) P ≤ squareSum s (fun x => w x * r x) g P := by
    rw [squareSum, mul_sum, squareSum]
    apply sum_le_sum
    intro x hx
    by_cases hg : g x < A
    · have hz : P.eval x = 0 := nodes_eval_zero (mem_union_right _ (mem_filter.mpr ⟨hx,hg⟩))
      simp [hz]
    · have hh : c*A ≤ r x*g x := mul_le_mul (hr x hx) (le_of_not_gt hg) hA (hc.le.trans (hr x hx))
      have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (hw x hx).le)
        (sq_nonneg (P.eval x))
      simp only [mul_one]
      convert hb using 1 <;> ring
  have he := (abs_le.mp (hclose P hd)).1
  have ht := mul_lt_mul_of_pos_right hη hnorm
  linarith only [ha,hs,he,ht]

private theorem squareSum_cut {s : Finset ℝ} {w : ℝ → ℝ} {t : ℝ} {P : ℝ[X]} :
    squareSum s w (fun x => x-t) P =
      squareSum s w id P - t*squareSum s w (fun _ => 1) P := by
  rw [squareSum, squareSum, squareSum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  dsimp
  ring

private theorem squareSum_cut_neg {s : Finset ℝ} {w : ℝ → ℝ} {t : ℝ} {P : ℝ[X]} :
    squareSum s w (fun x => t-x) P = -squareSum s w (fun x => x-t) P := by
  rw [squareSum, squareSum, ← sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  ring

/-- An affine moment perturbation gives two threshold bounds with an explicit
rank deficit and an explicit tolerance in the threshold. -/
theorem compare_threshold_counts {a s : Finset ℝ} {d : ℕ} (ha : d ≤ a.card) (hs : d ≤ s.card)
    {v w r : ℝ → ℝ} (hv : ∀ x ∈ a, 0 ≤ v x) (hw : ∀ x ∈ s, 0 < w x)
    {c t A U ε : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (hgap : ε*(U+|t|) < c*A) (hr : ∀ x ∈ s, c ≤ r x)
    (hU : ∀ x ∈ s, x ≤ U)
    (hzero : ∀ P : ℝ[X], P.natDegree < d →
      |squareSum a v (fun _ => 1) P - squareSum s (fun x => w x * r x) (fun _ => 1) P|
        ≤ ε * squareSum s w (fun _ => 1) P)
    (hone : ∀ P : ℝ[X], P.natDegree < d →
      |squareSum a v id P - squareSum s (fun x => w x * r x) id P|
        ≤ ε * squareSum s w id P) :
    ((s.filter fun x => x ≤ t-A).card ≤ (a.filter fun x => x ≤ t).card + (s.card-d)) ∧
    ((a.filter fun x => x ≤ t).card ≤ (s.filter fun x => x ≤ t+A).card + (a.card-d)) := by
  classical
  have hclose (P : ℝ[X]) (hd : P.natDegree < d) :
      |squareSum a v (fun x => x-t) P - squareSum s (fun x => w x * r x) (fun x => x-t) P|
        ≤ (ε*(U+|t|)) * squareSum s w (fun _ => 1) P := by
    simp only [squareSum_cut]
    let W := fun x => w x * r x
    let D := squareSum a v id P - squareSum s W id P
    let E := squareSum a v (fun _ => 1) P - squareSum s W (fun _ => 1) P
    change |squareSum a v id P - t*squareSum a v (fun _ => 1) P -
      (squareSum s W id P - t*squareSum s W (fun _ => 1) P)| ≤ _
    rw [show squareSum a v id P - t*squareSum a v (fun _ => 1) P -
      (squareSum s W id P - t*squareSum s W (fun _ => 1) P) = D-t*E by dsimp [D,E]; ring]
    have hb : squareSum s w id P ≤ U*squareSum s w (fun _ => 1) P := by
      rw [squareSum, squareSum, mul_sum]
      apply sum_le_sum
      intro x hx
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hU x hx) (hw x hx).le) (sq_nonneg (P.eval x))
      simpa only [id_eq, mul_one, mul_left_comm U (w x), mul_assoc] using h
    calc
      _ ≤ |D| + |t*E| := abs_sub D (t*E)
      _ ≤ ε*(U*squareSum s w (fun _ => 1) P) + |t| *(ε*squareSum s w (fun _ => 1) P) := by
        rw [abs_mul]
        exact add_le_add ((hone P hd).trans (mul_le_mul_of_nonneg_left hb hε))
          (mul_le_mul_of_nonneg_left (hzero P hd) (abs_nonneg t))
      _ = _ := by ring
  have hlow := compare_sign_count hs hv hw hc hgap hr hA (g:=fun x => t-x)
    (fun P hd => by simpa only [squareSum_cut_neg, neg_sub_neg, abs_sub_comm] using hclose P hd)
  have hhigh := compare_sign_count hs hv hw hc hgap hr hA hclose
  have hlo : (a.filter fun x => 0<t-x).card ≤ (a.filter fun x => x≤t).card :=
    card_le_card (fun x hx => (mem_filter.mp hx).elim fun h hx => mem_filter.mpr ⟨h,(sub_pos.mp hx).le⟩)
  have hhi : (s.filter fun x => x-t<A).card ≤ (s.filter fun x => x≤t+A).card :=
    card_le_card (fun x hx => (mem_filter.mp hx).elim fun h hx => mem_filter.mpr ⟨h,by linarith only [hx]⟩)
  have hl : (s.filter fun x => t-x<A) = (s.filter fun x => ¬ x≤t-A) := by
    ext x
    simp only [mem_filter]
    rw [not_le]
    constructor <;> intro hx <;> exact ⟨hx.1,by linarith only [hx.2]⟩
  have hh : (a.filter fun x => 0<x-t) = (a.filter fun x => ¬ x≤t) := by
    ext x
    simp only [mem_filter, sub_pos, not_le]
  rw [hl] at hlow
  rw [hh] at hhigh
  have hcs := card_filter_add_card_filter_not (s:=s) (fun x => x≤t-A)
  have hca := card_filter_add_card_filter_not (s:=a) (fun x => x≤t)
  omega

end ResetSpan.Quadrature

namespace ResetSpan
open Quadrature HardEdge

private theorem sum_on_scaled_sites {m : ℕ} [Nonempty (Fin m)] (a w : Fin m → ℝ) (ha : Function.Injective a)
    (f : ℝ → ℝ) :
    ∑ x ∈ Finset.univ.image a, w (Function.invFun a x)*f x = ∑ i, w i*f (a i) := by
  classical
  rw [Finset.sum_image (fun _ _ _ _ h => ha h)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Function.leftInverse_invFun ha i]

/-- Every cutoff count in a normalized physical contact of order at least
  2d is sandwiched by ordinary Laguerre cutoff counts of degree d+K. -/
theorem eventual_physical_threshold_counts (r δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ᶠ d : ℕ in atTop, ∃ s : Finset ℝ, s.card = d+K ∧
      (∀ x, x ∈ s ↔ (laguerrePolyOne (d+K)).IsRoot x) ∧
      ∀ {m : ℕ} (a p : Fin m → ℝ) {C q : ℝ},
        d ≤ m → Function.Injective a → (∀ i, 0 ≤ p i) → 0 < C → 0 < q →
        (∀ j<2*d, iteratedDeriv j (contact p a C) q = 0) →
        (d:ℝ)*contactFrequency (C*q^2) ≤ 18/25 →
        let z := Finset.univ.image (fun i => q*a i)
        ((s.filter fun x => x ≤ 4*(d:ℝ)*(r-δ)).card ≤
            (z.filter fun x => x ≤ 4*(d:ℝ)*r).card + K) ∧
        ((z.filter fun x => x ≤ 4*(d:ℝ)*r).card ≤
            (s.filter fun x => x ≤ 4*(d:ℝ)*(r+δ)).card + (m-d)) := by
  classical
  obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn (s:=Set.Icc (0:ℝ) 3)
    (Set.nonempty_Icc.mpr (by norm_num)) Real.continuous_sinc.continuousOn
  let c := Real.sinc v
  have hc : 0<c := Real.sinc_pos (by rw [abs_of_nonneg hv.1]; exact hv.2.trans_lt Real.pi_gt_three)
  let ε := c*δ/(5+4*|r|)
  have he : 0<ε := by dsimp [ε]; positivity
  have ht := (Real.summable_pow_div_factorial 3).tendsto_atTop_zero
  obtain ⟨K,hK⟩ := ((ht.eventually_lt_const (by linarith : 0<ε/2))).exists
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop (24*K+1)] with d hd
  have hd0 : 0<d := by omega
  have hdp : 0<(d:ℝ) := by exact_mod_cast hd0
  have hn : 0<d+K := by omega
  obtain ⟨s,w,hsc,hsw,hroots,hex⟩ := gammaMoment_one_gauss hn
  let U := 4*((d+K:ℕ):ℝ)
  have hU : ∀ x∈s, x ≤ U := by
    intro x hx
    apply (largestLaguerreZero_isGreatest (d+K) hn).2 ((hroots x).mp hx) |>.trans
    obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    dsimp [U]; rw [he,Nat.cast_succ]
    exact (largestLaguerreZero_spec n).2.2.1.le
  have hW (x : ℝ) (hx : x∈s) : 0 ≤ w x ∧ 0 < x ∧ x ≤ U :=
    ⟨(hsw x hx).2.le,(hsw x hx).1,hU x hx⟩
  refine ⟨s,hsc,hroots,?_⟩
  intro m a p C q hdm ha hp hC hq hjet hf
  have : Nonempty (Fin m) := ⟨⟨0, hd0.trans_le hdm⟩⟩
  let u := C*q^2
  have hu : 0<u := by dsimp [u]; positivity
  let ν := contactFrequency u
  have hν : 0<ν := contactFrequency_pos hu
  let f := fun i : Fin m => q*a i
  have hf_inj : Function.Injective f := fun i j hij => ha (mul_left_cancel₀ hq.ne' hij)
  let z := Finset.univ.image f
  let weight := fun i : Fin m => u*(p i*Real.exp (-(q*a i)))
  let V := fun x : ℝ => weight (Function.invFun f x)
  have hZ : z.card = m := by
    change (Finset.univ.image f).card = m
    rw [card_image_of_injective _ hf_inj,card_univ,Fintype.card_fin]
  have hV (x : ℝ) (_ : x∈z) : 0≤V x := by dsimp [V,weight]; positivity [hp (Function.invFun f x)]
  have hkR : (24:ℝ)*K+1≤d := by exact_mod_cast hd
  have hUd : U≤5*(d:ℝ) := by dsimp [U]; push_cast; linarith only [hkR]
  have hprod : ν*U≤3 := by
    have hscaled : U ≤ (25/6:ℝ)*(d:ℝ) := by dsimp [U]; push_cast; linarith only [hkR]
    have h1 := mul_le_mul_of_nonneg_left hscaled hν.le
    change (d:ℝ)*ν ≤ 18/25 at hf
    linarith only [h1,hf]
  have hR (x : ℝ) (hx : x∈s) : c ≤ Real.sinc (ν*x) :=
    hmin ⟨(mul_pos hν (hsw x hx).1).le,(mul_le_mul_of_nonneg_left (hU x hx) hν.le).trans hprod⟩
  have hmoment (F : ℝ[X]) (hF : F.natDegree < 2*d) :
      sincMoment ν F = ∑ x∈z, V x*F.eval x := by
    rw [show (∑ x∈z,V x*F.eval x) = ∑ i, weight i*F.eval (f i) from
      sum_on_scaled_sites f weight hf_inj F.eval]
    have hm := contact_moments p a hC hq hjet F hF
    rw [contactMoment_eq_sinc hu] at hm
    change u⁻¹*sincMoment ν F = _ at hm
    have h := congrArg (u * ·) hm
    rw [← mul_assoc,mul_inv_cancel₀ hu.ne',one_mul,mul_sum] at h
    simpa only [weight,f,mul_assoc] using h
  have herr (F : ℝ[X]) (hF : F.natDegree < 2*d)
      (hpos : ∀ y : ℝ,0<y→0≤F.eval y) :
      |sincMoment ν F - ∑ x∈s,w x*Real.sinc (ν*x)*F.eval x| ≤ ε*gammaMoment 1 F := by
    have hG : 0≤gammaMoment 1 F := by
      rw [hex F (by omega)]
      exact sum_nonneg fun x hx => mul_nonneg (hsw x hx).2.le (hpos x (hsw x hx).1)
    apply (abs_sinc_gauss_error (K:=K) hν hW hex F (by omega) hpos).trans
    apply mul_le_mul_of_nonneg_right _ hG
    have hB : (ν*U)^K ≤ (3:ℝ)^K := pow_le_pow_left₀ (by dsimp [U]; positivity) hprod K
    have hfac : (K.factorial:ℝ) ≤ (K+1).factorial := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ K)
    have hden : (0:ℝ)<K.factorial := by exact_mod_cast Nat.factorial_pos K
    calc
      _ ≤ 2*3^K/(K.factorial:ℝ) := div_le_div₀ (by positivity) (by linarith only [hB]) hden hfac
      _ ≤ ε := by rw [mul_div_assoc]; linarith only [hK]
  have hg : ε*(U+|4*(d:ℝ)*r|) < c*(4*(d:ℝ)*δ) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤4*(d:ℝ))]
    have hb := mul_le_mul_of_nonneg_left
      (show U+4*(d:ℝ)*|r| ≤ (5+4*|r|)*(d:ℝ) by linarith only [hUd]) he.le
    have hh : ε*((5+4*|r|)*(d:ℝ)) = c*δ*(d:ℝ) := by
      dsimp [ε]
      field_simp
    rw [hh] at hb
    have hp := mul_pos (mul_pos hc hδ) hdp
    linarith only [hb,hp]
  have hcompare := compare_threshold_counts (a:=z) (s:=s) (d:=d) (v:=V) (w:=w)
    (r:=fun x => Real.sinc (ν*x)) (t:=4*(d:ℝ)*r) (A:=4*(d:ℝ)*δ) (U:=U)
    (by rwa [hZ]) (by omega) hV (fun x hx => (hsw x hx).2) hc (by positivity) he.le hg hR hU
  have h0 (P : ℝ[X]) (hP : P.natDegree < d) : (P^2).natDegree < 2*d :=
    natDegree_pow_le.trans_lt (by omega)
  have h1 (P : ℝ[X]) (hP : P.natDegree < d) : (X*P^2).natDegree < 2*d := by
    apply natDegree_mul_le.trans_lt
    rw [natDegree_X]
    have h := natDegree_pow_le (p:=P) (n:=2)
    omega
  have hmass (P : ℝ[X]) (hP : P.natDegree < d) :
      |squareSum z V (fun _ => 1) P -
        squareSum s (fun x => w x * Real.sinc (ν*x)) (fun _ => 1) P|
        ≤ ε * squareSum s w (fun _ => 1) P := by
    have h := herr (P^2) (h0 P hP) (fun y _ => by rw [eval_pow]; positivity)
    rw [hmoment _ (h0 P hP),hex _ (by have := h0 P hP; omega)] at h
    simpa only [squareSum,eval_pow,mul_one] using h
  have hfirst (P : ℝ[X]) (hP : P.natDegree < d) :
      |squareSum z V id P - squareSum s (fun x => w x * Real.sinc (ν*x)) id P|
        ≤ ε * squareSum s w id P := by
    have h := herr (X*P^2) (h1 P hP)
      (fun y hy => by rw [eval_mul,eval_X,eval_pow]; positivity)
    rw [hmoment _ (h1 P hP),hex _ (by have := h1 P hP; omega)] at h
    simpa only [squareSum,eval_mul,eval_X,eval_pow,id_eq,mul_assoc] using h
  have h := hcompare hmass hfirst
  rwa [hZ,hsc,Nat.add_sub_cancel_left, ← mul_sub, ← mul_add] at h

end ResetSpan
