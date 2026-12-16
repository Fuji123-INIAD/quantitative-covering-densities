import CoveringTheory.ElementaryRadius
import CoveringTheory.ScaleIndex
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.Tactic.Abel

namespace CoveringTheory
open Finset
open scoped RealInnerProductSpace
variable {k : ℕ}

abbrev RowSpace (k : ℕ) := EuclideanSpace ℝ (Fin k)

def RatVec (x : RowSpace k) : Prop := ∀ i, ∃ q : ℚ, x i = (q : ℝ)

noncomputable def rowHom (k : ℕ) : Gamma k →+ RowSpace k where
  toFun := rowVec
  map_zero' := by ext i; simp [rowVec_apply]
  map_add' := rowVec_add

noncomputable def gsCoeff (x g : RowSpace k) : ℝ := ⟪x,g⟫ / ‖g‖^2

noncomputable def gsStep (Q : Gamma k →+ RowSpace k) (g : RowSpace k) :
    Gamma k →+ RowSpace k where
  toFun x := Q x - gsCoeff (Q x) g • g
  map_zero' := by simp [gsCoeff]
  map_add' := by
    intro x y
    simp only [map_add, gsCoeff, inner_add_left, add_div, add_smul]
    abel

def Rounded (K : AddSubgroup (Gamma k)) (Q : Gamma k →+ RowSpace k) (c : ℝ) : Prop :=
  ∀ x ∈ K, ∃ z ∈ K, Q z = Q x ∧ rowLength z ^ 2 ≤ ‖Q x‖^2 + c

noncomputable def correction (a : ℕ → ℝ) (q s : ℕ) : ℝ :=
  (∑ i ∈ Ioc s q, a i ^ 2) / 4

noncomputable def scheduleBound (a : ℕ → ℝ) (q : ℕ) : ℝ :=
  if h : (Icc 1 q).Nonempty then
    Real.sqrt ((Icc 1 q).sup' h (fun s => a s ^ 2 + correction a q s))
  else 0

end CoveringTheory
