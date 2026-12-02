import ResetSpan.Capacity

/-! The span problem in terms of the positive physical reset rate r. -/
noncomputable section
namespace ResetSpan

def timeAtRate {ι : Type*} [Fintype ι] (p a : ι → ℝ) (r : ℝ) := meanTime p a (Real.sqrt r)

theorem span_of_rates {ι : Type*} [Fintype ι] [Nonempty ι] (p a : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∑ i,p i = 1) {l B : ℝ}
    (hl : 0 < l) (hal : ∀ i, l ≤ a i) (hab : ∀ i, a i ≤ B)
    {k : ℕ} (hk : 0 < k) (r : Fin k → ℝ) (ho : StrictMono r) (hr : ∀ i, 0 < r i)
    (hopt : ∀ i s, 0 < s → timeAtRate p a (r i) ≤ timeAtRate p a s) :
    (k:ℝ) - Real.sqrt (2*k:ℕ)/2 < B/l := by
  apply span_of_minimizers p a hp hs hl hal hab hk (fun i => Real.sqrt (r i))
    (fun i j hij => Real.sqrt_lt_sqrt (hr i).le (ho hij)) (fun i => Real.sqrt_pos.mpr (hr i))
  intro i y hy
  simpa only [timeAtRate,Real.sqrt_sq hy.le] using hopt i (y^2) (sq_pos_of_pos hy)

theorem no_excess_rates {ι : Type*} [Fintype ι] [Nonempty ι] (p a : ι → ℝ)
    (hp : ∀ i, 0 < p i) (ha : ∀ i, 0 < a i) (hs : ∑ i,p i=1)
    (r : Fin (Fintype.card ι+1) → ℝ) (ho : StrictMono r) (hr : ∀ i, 0 < r i)
    (hopt : ∀ i s, 0 < s → timeAtRate p a (r i) ≤ timeAtRate p a s) : False := by
  apply no_excess_minimizers p a hp ha hs (fun i => Real.sqrt (r i))
    (fun i j hij => Real.sqrt_lt_sqrt (hr i).le (ho hij)) (fun i => Real.sqrt_pos.mpr (hr i))
  intro i y hy
  simpa only [timeAtRate, Real.sqrt_sq hy.le] using hopt i (y^2) (sq_pos_of_pos hy)

/-- Feasible physical spans with exactly m sites, scaled so every site lies in [1,B].
All positive rates outside the displayed minimizing set are automatically excluded by no_excess_rates. -/
def feasible (m : ℕ) (B : ℝ) : Prop :=
  ∃ p a r : Fin m → ℝ, StrictMono a ∧ (∀ i, 1 ≤ a i ∧ a i ≤ B) ∧
    (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧ StrictMono r ∧ (∀ i, 0 < r i) ∧
    ∀ i s, 0 < s → timeAtRate p a (r i) ≤ timeAtRate p a s

def minimalSpan (m : ℕ) : ℝ := sInf {B | feasible m B}

theorem feasible_lower_bound {m : ℕ} (hm : 0 < m) {B : ℝ} (h : feasible m B) :
    (m:ℝ)-Real.sqrt (2*m:ℕ)/2 < B := by
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨p,a,r,_,hab,hp,hs,ho,hr,hopt⟩ := h
  simpa using span_of_rates p a hp hs zero_lt_one (fun i => (hab i).1) (fun i => (hab i).2)
    hm r ho hr hopt

theorem infimum_lower_bound {m : ℕ} (hm : 0 < m) (hn : {B | feasible m B}.Nonempty) :
    (m:ℝ)-Real.sqrt (2*m:ℕ)/2 ≤ minimalSpan m :=
  le_csInf hn (fun _ h => (feasible_lower_bound hm h).le)

/-- A candidate sharp growth law. Its truth is not assumed in any theorem. -/
def QuadraticGrowth : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
    {B | feasible m B}.Nonempty ∧ c*(m:ℝ)^2 ≤ minimalSpan m ∧ minimalSpan m ≤ C*(m:ℝ)^2

end ResetSpan
