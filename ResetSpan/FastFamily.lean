import ResetSpan.ReferenceFamily
import ResetSpan.ContactData
noncomputable section
open Set
namespace ResetSpan.Newton
open ResetSpan.Quadrature

def rectangle : Set (ℝ × ℝ) := Icc 0.995 1 ×ˢ Icc 1.4 1.6

theorem residue_unique {k : ℕ} (hk : 0<k) {b δ p p' C : ℝ} (hb : 0<b) (hδ : 0<δ) (hC : 0<C)
    {z z' : NodeParams k} (ok : z∈admissibleNodes k b) (ok' : z'∈admissibleNodes k b)
    (hr : residual k b ((δ,p,C),z)=0) (hr' : residual k b ((δ,p',C),z')=0)
    (extra : p=p' ∨ p+fastMass b z=p'+fastMass b z') : p=p' ∧ z=z' := by
  let x (i : Fin k) := 1+(i.val:ℝ)*δ
  have ho : StrictMono x := fun i j hij => add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast hij : (i.val:ℝ)<j.val) hδ) _
  have hx (i : Fin k) : 0<x i := by dsimp [x]; positivity
  have eq (i : Fin k) : profile z p b (x i)=profile z' p' b (x i) ∧
      profileSlope z p b (x i)=profileSlope z' p' b (x i) := by
    obtain ⟨a,d⟩ := contact_equations i.isLt δ p C b z hr
    obtain ⟨a',d'⟩ := contact_equations i.isLt δ p' C b z' hr'
    have non : (b^2)⁻¹+C*(x i)^2≠0 := by positivity
    have e : profile z p b (x i)=profile z' p' b (x i) := mul_left_cancel₀ non (a.trans a'.symm)
    refine ⟨e,mul_left_cancel₀ non ?_⟩
    change _*profileSlope z p b (x i)+2*C*(x i)*profile z p b (x i)=0 at d
    change _*profileSlope z' p' b (x i)+2*C*(x i)*profile z' p' b (x i)=0 at d'
    rw [e] at d
    linarith
  have mass (u : NodeParams k) (q : ℝ) :
      atomicEval u.2 (fastWeights u) (q*b^2) b (fun _ => 1)=(q+fastMass b u)*b^2 := by
    simp only [atomicEval,mul_one,fastMass,fastWeights,add_mul,div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')]
    ring
  have he' : p*b^2=p'*b^2 ∨
      atomicEval z.2 (fastWeights z) (p*b^2) b (fun _ => 1) =
      atomicEval z'.2 (fastWeights z') (p'*b^2) b (fun _ => 1) := by
    rcases extra with h|h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [mass,mass,h])
  have ids := identify_jets hk z.2 (fastWeights z) z'.2 (fastWeights z') b (p*b^2) (p'*b^2)
    x ho hx (fun i => (eq i).1) (fun i => (eq i).2) he'
  have fb (u : NodeParams k) (h : u∈admissibleNodes k b) :
      atomCoeff u.2 (fastWeights u) b=0 := by
    apply atomCoeff_zero; rintro ⟨i,hi⟩
    exact (h.2.1 i).2.2.ne hi
  have idb := ids b
  rw [fb _ ok,fb _ ok'] at idb
  simp only [sub_self,if_true,zero_add,sub_eq_zero] at idb
  have hp := mul_right_cancel₀ (pow_ne_zero 2 hb.ne') idb
  subst p'
  have feq (a : ℝ) : atomCoeff z.2 (fastWeights z) a=atomCoeff z'.2 (fastWeights z') a := by
    simpa [sub_eq_zero] using ids a
  have wn (u : NodeParams k) (hu : u∈admissibleNodes k b) (i : Fin k) : fastWeights u i≠0 :=
    mul_ne_zero (hu.2.1 i).1.ne' (Real.exp_ne_zero _)
  obtain ⟨ye,we⟩ := ordered_ext z.2 (fastWeights z) z'.2 (fastWeights z') ok.1 ok'.1 (wn _ ok) (wn _ ok') feq
  refine ⟨rfl,Prod.ext ?_ ye⟩
  funext i
  have e := congrFun we i
  change z.1 i*Real.exp (z.2 i)=z'.1 i*Real.exp (z'.2 i) at e
  rw [ye] at e
  exact mul_right_cancel₀ (Real.exp_ne_zero _) e

theorem fast_family {k : ℕ} (hk : 0<k) :
    ∃ δ : ℝ,0<δ ∧ ∃ f : ℝ × ℝ → NodeParams k, ContinuousOn f rectangle ∧
      ∀ q∈rectangle, f q ∈ admissibleNodes k (referenceScale k) ∧
        residual k (referenceScale k) ((δ,q),f q)=0 := by
  let b := referenceScale k
  let U : Set (Parameters × NodeParams k) := Prod.snd ⁻¹' admissibleNodes k b
  have hu : IsOpen U := (admissible_open k b).preimage continuous_snd
  have hb : 0<b := by dsimp [b,referenceScale]; positivity
  obtain ⟨ε,hε,sol⟩ := compact_implicit_sections rectangle (isCompact_Icc.prod isCompact_Icc)
    (residual k b) U hu (D := 1) zero_lt_one (fun q hq => by
      obtain ⟨z,hz,hr,hd⟩ := has_reference hk hq.1 hq.2
      exact ⟨z,hz,hr,((residual_smooth k b).of_le le_top).contDiffAt,hd⟩) (fun δ hδ _ q hq z z' hz hz' hr hr' =>
        (residue_unique hk hb hδ (by linarith [hq.2.1] : 0<q.2) hz hz' hr hr' (Or.inl rfl)).2)
  obtain ⟨f,hf,hs⟩ := sol (ε/2) (by positivity) (by linarith)
  exact ⟨ε/2,by positivity,f,hf,hs⟩

end ResetSpan.Newton
