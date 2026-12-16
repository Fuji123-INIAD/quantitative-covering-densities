import CoveringTheory.FiniteAverage
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! REV3 §5.1. Integer residual sums on a finite period quotient. The four
labels are kept separate even when their images in Q coincide. -/

namespace CoveringTheory
open Finset

variable {Q : Type} [AddCommGroup Q] [DecidableEq Q]

def centerBit (c : Finset Q) (z : Q) : ℤ := if z ∈ c then 1 else 0

def forwardRes (A : Fin 4 → Q) (c : Finset Q) (z : Q) : ℤ :=
  (∑ i, centerBit c (z - A i)) - 1

def reverseRes (A : Fin 4 → Q) (c : Finset Q) (z : Q) : ℤ :=
  (∑ i, centerBit c (z + A i)) - 1

theorem forwardRes_nonneg (A : Fin 4 → Q) (c : Finset Q)
    (hc : ∀ z, ∃ i, z - A i ∈ c) (z : Q) : 0 ≤ forwardRes A c z := by
  obtain ⟨i, hi⟩ := hc z
  apply sub_nonneg.mpr
  have h := single_le_sum (f := fun j => centerBit c (z - A j))
    (fun j _ => by dsimp only [centerBit]; split <;> decide) (mem_univ i)
  exact (show (1 : ℤ) = centerBit c (z - A i) by simp [centerBit,hi]).le.trans h

theorem forwardRes_le (A : Fin 4 → Q) (c : Finset Q) (z : Q) : forwardRes A c z ≤ 3 := by
  have h : (∑ i, centerBit c (z - A i)) ≤ ∑ _ : Fin 4, (1 : ℤ) :=
    sum_le_sum fun i _ => by unfold centerBit; split <;> decide
  simp at h
  unfold forwardRes
  omega

variable [Fintype Q]

theorem sum_centerBit_shift (c : Finset Q) (x : Q) : (∑ z, centerBit c (z + x)) = c.card := by
  calc
    _ = ∑ z, centerBit c z := Equiv.sum_comp (Equiv.addRight x) (centerBit c)
    _ = _ := by
      unfold centerBit
      rw [← sum_filter]
      simp

theorem sum_four_shifts (A : Fin 4 → Q) (c : Finset Q) :
    (∑ z, ∑ i, centerBit c (z + A i)) = 4 * (c.card : ℤ) := by
  rw [sum_comm]
  simp [sum_centerBit_shift]

theorem sum_forwardRes (A : Fin 4 → Q) (c : Finset Q) :
    (∑ z, forwardRes A c z) = 4 * (c.card : ℤ) - Fintype.card Q := by
  unfold forwardRes
  rw [sum_sub_distrib]
  simp_rw [sub_eq_add_neg (a := (_ : Q))]
  rw [sum_four_shifts (fun i => -A i)]
  simp

theorem sum_reverseRes (A : Fin 4 → Q) (c : Finset Q) :
    (∑ z, reverseRes A c z) = 4 * (c.card : ℤ) - Fintype.card Q := by
  unfold reverseRes
  rw [sum_sub_distrib, sum_four_shifts]
  simp

omit [DecidableEq Q] in
/-- Translation by a+b interchanges the two forward arguments with the
reverse arguments. This applies to arbitrary integer-valued functions. -/
theorem pair_moment (x : Q → ℤ) (a b : Q) :
    (∑ z, x (z + a) * x (z + b)) = ∑ z, x (z - a) * x (z - b) := by
  rw [← Equiv.sum_comp (Equiv.addRight (a + b)) (fun z => x (z-a) * x (z-b))]
  apply sum_congr rfl
  intro z _
  change _ = x (z + (a+b) - a) * x (z + (a+b) - b)
  rw [show z + (a+b) - a = z + b by abel, show z + (a+b) - b = z + a by abel, mul_comm]

omit [DecidableEq Q] in
theorem four_moment (A : Fin 4 → Q) (x : Q → ℤ) :
    (∑ z, (∑ i, x (z + A i)) ^ 2) = ∑ z, (∑ i, x (z - A i)) ^ 2 := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl (fun i _ => pair_moment x (A i) (A j))

omit [AddCommGroup Q] [DecidableEq Q] in
theorem residual_square_sum (x : Q → ℤ) :
    (∑ z, (x z - 1) ^ 2) = (∑ z, x z ^ 2) - 2 * (∑ z, x z) + Fintype.card Q := by
  simp_rw [show ∀ z, (x z - 1) ^ 2 = x z ^ 2 - 2 * x z + 1 by intro z; ring]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp

theorem reverseRes_moment (A : Fin 4 → Q) (c : Finset Q) :
    (∑ z, reverseRes A c z ^ 2) = ∑ z, forwardRes A c z ^ 2 := by
  unfold reverseRes forwardRes
  rw [residual_square_sum, residual_square_sum, four_moment, sum_four_shifts]
  have hf : (∑ z, ∑ i, centerBit c (z - A i)) = 4 * (c.card : ℤ) := by
    simpa only [sub_eq_add_neg] using sum_four_shifts (fun i => -A i) c
  rw [hf]

theorem reverseRes_moment_le (A : Fin 4 → Q) (c : Finset Q)
    (hh : ∀ z, 0 ≤ forwardRes A c z) :
    (∑ z, reverseRes A c z ^ 2) ≤ 3 * ∑ z, forwardRes A c z := by
  rw [reverseRes_moment, mul_sum]
  apply sum_le_sum
  intro z _
  rw [sq]
  exact mul_le_mul_of_nonneg_right (forwardRes_le A c z) (hh z)

end CoveringTheory
