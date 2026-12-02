import ResetSpan.SpanContacts
import ResetSpan.SpanContactsMultiplicity
import ResetSpan.SpanContactsSaturation

/-! Rayleigh bounds for every cluster of a minimizing Brownian resetting sequence. -/

noncomputable section
open Set Polynomial
namespace ResetSpan

/-- A minimal-span limit retains all sites and all contact multiplicities.
At any cluster the limiting sites bound the entire polynomial Rayleigh spectrum
through the cluster's double-contact multiplicity. -/
theorem minimalSpan_cluster_rayleigh {m : ℕ} (hm : 0<m) (hn : {B | feasible m B}.Nonempty) :
    ∃ L : ContactLimit m,
      (∀ i, 0 < L.p i) ∧ StrictMono L.a ∧
      ∀ {k : ℕ} (e : Fin k → Fin m), StrictMono e →
        ∀ {q : ℝ} (hq : 0<q), (∀ i, L.x (e i)=q) →
        let M := contactMoment (show 0<L.C*q^2 by positivity [L.C_pos])
        ∀ P : ℝ[X], P ≠ 0 → P.natDegree < k →
          0<M (P^2) ∧ q ≤ M (X*P^2) / M (P^2) ∧
            M (X*P^2) / M (P^2) ≤ q*minimalSpan m := by
  obtain ⟨L,B,S,_,hp,ha,hx,hC⟩ := minimalSpan_contact_limit hm hn
  obtain ⟨hpos,hmono⟩ := contact_limit_no_site_loss hm S L hp ha hx hC
  refine ⟨L,hpos,hmono,?_⟩
  intro k e he q hq hz M P hP hd
  have hk : k ≤ Fintype.card (Fin m) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e he.injective
  have hcl (j : ℕ) (hj : j<2*k) :
      iteratedDeriv j (contact L.p L.a L.C) q = 0 :=
    contact_limit_cluster S L hp ha hx hC e he hz hj
  simpa only [mul_one] using contact_rayleigh_bounds L.p L.a hpos hmono.injective
    L.C_pos hq hk hcl (fun i => (L.sites_Icc i).1) (fun i => (L.sites_Icc i).2) P hP hd

end ResetSpan
