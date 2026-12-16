import CoveringTheory.Direction
import CoveringTheory.OrthogonalProduct
import CoveringTheory.WidthPositive

namespace CoveringTheory
open Finset
open scoped RealInnerProductSpace

variable {G V ι : Type*} [AddCommGroup G] [Module.Free ℤ G] [Module.Finite ℤ G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] {L : AddSubgroup G} {j : L →+ V} {P : G →+ V} {T : Finset G}
  (b : Basis ι ℝ V) (e : Basis ι ℤ L) (hj : Function.Injective j) (hjb : ∀ i, j (e i) = b i)
  [DecidableEq (G ⧸ L)]

include hj hjb

theorem anisotropic (hp : Projects L j P) (hs : T.Nonempty) (A : V →L[ℝ] V)
    (ha : ∀ t : L, t ≠ 0 → width P T (j t) ≤ ⟪(A-1) (j t), j t⟫) :
    0 < A.det ∧ density (T.image (QuotientAddGroup.mk' L)) ≤ A.det * density T ∧
    (RationalOn j P → ∀ ρ ∈ fractions T,
      ∃ σ ∈ fractions (T.image (QuotientAddGroup.mk' L)), σ ≤ ρ * A.det) :=
  projection_matrix b e hj hjb hp hs ((width_iff j P T A hs).mpr ha)

theorem projection_orthogonal (hp : Projects L j P) (hs : T.Nonempty)
    (horth : ∀ i k, i ≠ k → ⟪b i,b k⟫ = 0) :
    density (T.image (QuotientAddGroup.mk' L)) ≤ density T *
      ∏ i, (1 + width P T (‖b i‖⁻¹ • b i) / ‖b i‖) := by
  classical
  obtain ⟨A,ha,he⟩ := orthogonal_product b e hjb horth P T
  rw [mul_comm, ← he]
  exact (projection_matrix b e hj hjb hp hs ha).2.1

end CoveringTheory
