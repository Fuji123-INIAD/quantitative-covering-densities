import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.Card

namespace CoveringTheory
open Finset

variable {I Q : Type*} [AddCommGroup Q] [DecidableEq Q]

def hits (d : Finset I) (p : I → Q) (c : Finset Q) (x : Q) :=
  d.filter fun i => x + p i ∈ c

/-- All labels survive, even when p identifies distinct offsets. -/
theorem sum_hits [Fintype Q] (d : Finset I) (p : I → Q) (c : Finset Q) :
    (∑ x : Q, (hits d p c x).card) = d.card * c.card := by
  simp only [hits, card_filter]
  rw [sum_comm]
  have each (i : I) : (∑ x : Q, if x + p i ∈ c then 1 else 0) = c.card := by
    rw [show (∑ x : Q, if x + p i ∈ c then 1 else 0) =
          ∑ x : Q, if x ∈ c then 1 else 0 from
      Equiv.sum_comp (Equiv.addRight (p i)) (fun x => if x ∈ c then (1 : ℕ) else 0)]
    rw [← card_filter]
    simp
  simp [each]

def shift (p : I → Q) (x : Q) (w : Finset I) := w.image (fun i => x + p i)

theorem inter_shift (w : Finset I) (p : I → Q) (c : Finset Q) (x : Q) :
    c ∩ shift p x w = shift p x (hits w p c x) := by
  ext z
  simp only [mem_inter, shift, mem_image, hits, mem_filter]
  constructor
  · rintro ⟨hz, i, hi, rfl⟩
    exact ⟨i, ⟨hi, hz⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hz⟩, rfl⟩
    exact ⟨hz, i, hi, rfl⟩

theorem sum_inter_shift [Fintype Q] (w : Finset I) (p : I → Q) (c : Finset Q)
    (hp : Set.InjOn p ↑w) :
    (∑ x : Q, (c ∩ shift p x w).card) = w.card * c.card := by
  rw [← sum_hits w p c]
  apply sum_congr rfl
  intro x _
  rw [inter_shift]
  apply card_image_of_injOn
  intro i hi j hj h
  exact hp (mem_filter.mp hi).1 (mem_filter.mp hj).1 (add_left_cancel h)

end CoveringTheory
