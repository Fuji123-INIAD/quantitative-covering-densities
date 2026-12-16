import CoveringTheory.IntervalSpec
import CoveringTheory.FullPatterns

/-! REV3 Appendix C. Rational thresholds, finite lists of row presentations
and the three equivalent oracle specifications. -/
namespace CoveringTheory
variable {k : ℕ}

def ExactMenu (b : Fin k) (x : Bool) (j : ℕ) (α : ℚ) (M : Finset (RowTests k)) : Prop :=
  (∀ S ∈ M, presented x S ∈ ambientFamily k x j) ∧
  IsAntichain (· ≤ ·) (presented x '' (M : Set (RowTests k))) ∧
  ∀ K ∈ ambientFamily k x j, (α : ℝ) ≤ freq b K ↔ ∃ S ∈ M, presented x S ≤ K

def LeftGap (b : Fin k) (x : Bool) (j : ℕ) (α δ : ℚ) : Prop :=
  0 < δ ∧ ∀ K ∈ ambientFamily k x j, freq b K < α → freq b K ≤ (α : ℝ) - δ

def PredicateLaw (b : Fin k) (x : Bool) (j : ℕ) (α : ℚ) (f : RowTests k → Bool) : Prop :=
  ∀ S, presented x S ∈ ambientFamily k x j →
    (f S = true ↔ (α : ℝ) ≤ freq b (presented x S))

def ApproxMenu (b : Fin k) (x : Bool) (j : ℕ) (α ε : ℚ) (M : Finset (RowTests k)) : Prop :=
  (∀ S ∈ M, presented x S ∈ ambientFamily k x j) ∧
  IsAntichain (· ≤ ·) (presented x '' (M : Set (RowTests k))) ∧
  ∀ K ∈ ambientFamily k x j,
    ((α : ℝ) ≤ freq b K → ∃ S ∈ M, presented x S ≤ K) ∧
    ((∃ S ∈ M, presented x S ≤ K) → (α : ℝ) - ε < freq b K)

end CoveringTheory
