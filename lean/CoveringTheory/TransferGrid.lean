import CoveringTheory.ScaleRefine
import CoveringTheory.SharedMean

namespace CoveringTheory
open Finset
open scoped Pointwise

variable {G W V : Type*} [AddCommGroup G] [AddCommGroup W] [AddCommGroup V]

/-- G_D, for a lattice embedding j. -/
def grid (j : W →+ V) (D : ℕ) : AddSubgroup V :=
  j.range.comap (nsmulAddMonoidHom D)

theorem mem_grid (j : W →+ V) (D : ℕ) (x : V) :
    x ∈ grid j D ↔ ∃ w, j w = D • x := Iff.rfl

def Transversal (j : W →+ V) (D : ℕ) (F : Finset V) : Prop :=
  (∀ x ∈ F, x ∈ grid j D) ∧ ∀ x ∈ grid j D, ∃! t : W, x + j t ∈ F

def Projects (L : AddSubgroup G) (j : L →+ V) (P : G →+ V) : Prop :=
  ∀ l : L, P l = j l

def RationalOn (j : W →+ V) (P : G →+ V) : Prop :=
  ∀ x, ∃ D : ℕ, 0 < D ∧ P x ∈ grid j D

def transferPeriod (L : AddSubgroup G) (P : G →+ V) (M : ℕ) : AddSubgroup G :=
  L ⊔ P.ker.map (nsmulAddMonoidHom M)

end CoveringTheory
