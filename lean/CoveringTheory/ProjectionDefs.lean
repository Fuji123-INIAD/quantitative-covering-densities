import CoveringTheory.Transfer
import CoveringTheory.GridRat
import CoveringTheory.RelationLength
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace CoveringTheory
open scoped RealInnerProductSpace
variable {G W V : Type*} [AddCommGroup G] [AddCommGroup W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The width comparison written for every ordered pair of marks. -/
def ProjectionBound (j : W →+ V) (P : G →+ V) (T : Finset G) (A : V →L[ℝ] V) : Prop :=
  ∀ t : W, t ≠ 0 → ∀ a ∈ T, ∀ b ∈ T,
    ‖j t‖ ^ 2 + ⟪P (a - b), j t⟫ ≤ ⟪A (j t), j t⟫

def StrictProjection (j : W →+ V) (P : G →+ V) (T : Finset G) (A : V →L[ℝ] V) : Prop :=
  ∀ t : W, t ≠ 0 → ∀ a ∈ T, ∀ b ∈ T,
    ‖j t‖ ^ 2 + ⟪P (a - b), j t⟫ < ⟪A (j t), j t⟫

def Nearest (j : W →+ V) (x : V) : Prop := ∀ t : W, ‖x‖ ≤ ‖x + j t‖

end CoveringTheory
