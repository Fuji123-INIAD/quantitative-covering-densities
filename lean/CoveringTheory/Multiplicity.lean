import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

namespace CoveringTheory
open Finset

variable {I : Type*} [Fintype I]

def degree (u : I → ℕ) := ∑ i, u i

def supp (u : I → ℕ) := univ.filter fun i => 0 < u i

def atom [DecidableEq I] (i : I) : I → ℕ := fun j => if j = i then 1 else 0

theorem degree_add (u v : I → ℕ) : degree (u + v) = degree u + degree v := by
  simp [degree, sum_add_distrib]

theorem degree_atom [DecidableEq I] (i : I) : degree (atom i) = 1 := by
  simp [degree, atom]

theorem coord_le_degree (u : I → ℕ) (i : I) : u i ≤ degree u :=
  single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem degree_eq_zero {u : I → ℕ} : degree u = 0 ↔ u = 0 := by
  constructor
  · intro h
    exact funext fun i => Nat.eq_zero_of_le_zero ((coord_le_degree u i).trans h.le)
  · rintro rfl
    simp [degree]

/-- A finite bounding box suffices even when membership in P is classical. -/
noncomputable def cut (P : (I → ℕ) → Prop) (t : ℕ) : Finset (I → ℕ) := by
  classical
  exact (univ.image (fun v : I → Fin (t+1) => fun i => (v i).val)).filter
    (fun u => P u ∧ degree u ≤ t)

theorem mem_cut {P : (I → ℕ) → Prop} {t : ℕ} {u : I → ℕ} :
    u ∈ cut P t ↔ P u ∧ degree u ≤ t := by
  classical
  rw [cut, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  exact mem_image.mpr ⟨fun i => ⟨u i, Nat.lt_succ_of_le ((coord_le_degree u i).trans h.2)⟩,
    mem_univ _, rfl⟩

end CoveringTheory
