import CoveringTheory.BranchDecision

namespace CoveringTheory
variable {k : ℕ}

def tableSteps (k : ℕ) (e : ℚ) : ℕ :=
  ⌈((k - 1 : ℕ) : ℚ) * (1 + (e/2)⁻¹)⌉₊

def tableRows (b : Fin k) (e : ℚ) := words b (2 * tableSteps k e)

abbrev IntervalData (k : ℕ) := ℚ → RowTests k → ℚ × ℚ

def IntervalLaw (b : Fin k) (x : Bool) (r : IntervalData k) : Prop :=
  ∀ e : ℚ, 0 < e → ∀ S : RowTests k, RootAvoiding (presented x S) →
    (1 : ℚ) / k ≤ (r e S).1 ∧ (r e S).2 ≤ 1 ∧
    (r e S).2 - (r e S).1 ≤ e/2 ∧
    ∀ K : AddSubgroup (Gamma k), (∀ a ∈ tableRows b e, a ∈ K ↔ a ∈ presented x S) →
      freq b K ∈ Set.Icc ((r e S).1 : ℝ) ((r e S).2 : ℝ)

theorem interval_self {b : Fin k} {x : Bool} {r : IntervalData k}
    (hl : IntervalLaw b x r) {e : ℚ} (he : 0 < e) {S : RowTests k}
    (hs : RootAvoiding (presented x S)) :
    freq b (presented x S) ∈ Set.Icc ((r e S).1 : ℝ) ((r e S).2 : ℝ) :=
  (hl e he S hs).2.2.2 _ (fun _ _ => Iff.rfl)

end CoveringTheory
