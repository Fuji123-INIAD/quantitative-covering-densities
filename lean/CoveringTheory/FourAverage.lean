import CoveringTheory.FourMoment

/-! REV3 §5.1. Sum the two pairs of tested rows over every origin in a period.
The shifts may coincide. No independence or injectivity is required. -/

namespace CoveringTheory
open Finset

variable {Q : Type} [AddCommGroup Q]

def pairWeight (m : ℕ) (f : Q → ℤ) (u v : ℕ → Q) (z : Q) :=
  ∑ i ∈ range m, (f (z + u i) + f (z + v i))

theorem pairWeight_nonneg (m : ℕ) (f : Q → ℤ) (u v : ℕ → Q) (z : Q)
    (hf : ∀ a, 0 ≤ f a) : 0 ≤ pairWeight m f u v z :=
  sum_nonneg (fun _ _ => add_nonneg (hf _) (hf _))

theorem pairWeight_pos (m : ℕ) (f : Q → ℤ) (u v : ℕ → Q) (z : Q)
    (hf : ∀ a, 0 ≤ f a)
    (hw : ∃ i ∈ range m, f (z + u i) ≠ 0 ∨ f (z + v i) ≠ 0) :
    1 ≤ pairWeight m f u v z := by
  obtain ⟨i, hi, h⟩ := hw
  have hu := hf (z + u i)
  have hv := hf (z + v i)
  exact le_trans (show 1 ≤ f (z + u i) + f (z + v i) by omega)
    (single_le_sum (f := fun j => f (z + u j) + f (z + v j))
      (fun _ _ => add_nonneg (hf _) (hf _)) hi)

variable [Fintype Q]

theorem pairWeight_sum (m : ℕ) (f : Q → ℤ) (u v : ℕ → Q) :
    (∑ z, pairWeight m f u v z) = (m : ℤ) * (2 * ∑ z, f z) := by
  have shift_sum (a : Q) : (∑ z, f (z + a)) = ∑ z, f z :=
    Equiv.sum_comp (Equiv.addRight a) f
  unfold pairWeight
  rw [sum_comm]
  simp only [sum_add_distrib, shift_sum, ← two_mul, sum_const, card_range, nsmul_eq_mul]

theorem four_average (n : ℕ) (H G : Q → ℤ) (u v w y : ℕ → Q)
    (hh : ∀ z, 0 ≤ H z) (hm : (∑ z, G z ^ 2) ≤ 3 * ∑ z, H z)
    (hw : ∀ z, (∃ i ∈ range (3*n+2), H (z + u i) ≠ 0 ∨ H (z + v i) ≠ 0) ∨
      (∃ i ∈ range (3*n+1), G (z + w i) ≠ 0 ∨ G (z + y i) ≠ 0)) :
    (Fintype.card Q : ℤ) ≤ (24 * (n : ℤ) + 10) * (∑ z, H z) := by
  let g := fun z => G z ^ 2
  have hg : ∀ z, 0 ≤ g z := fun z => sq_nonneg _
  have at_origin (z : Q) : 1 ≤ pairWeight (3*n+2) H u v z + pairWeight (3*n+1) g w y z := by
    rcases hw z with h | ⟨i,hi,h⟩
    · exact le_add_of_le_of_nonneg (pairWeight_pos _ _ _ _ _ hh h)
        (pairWeight_nonneg _ _ _ _ _ hg)
    · apply le_add_of_nonneg_of_le (pairWeight_nonneg _ _ _ _ _ hh)
      apply pairWeight_pos _ _ _ _ _ hg
      exact ⟨i,hi,h.imp (fun h => pow_ne_zero _ h) (fun h => pow_ne_zero _ h)⟩
  calc
    (Fintype.card Q : ℤ) = ∑ _ : Q, (1 : ℤ) := by simp
    _ ≤ ∑ z, (pairWeight (3*n+2) H u v z + pairWeight (3*n+1) g w y z) :=
      sum_le_sum fun z _ => at_origin z
    _ = ((3*n+2 : ℕ) : ℤ) * (2 * ∑ z, H z) + ((3*n+1 : ℕ) : ℤ) * (2 * ∑ z, g z) := by
      rw [sum_add_distrib, pairWeight_sum, pairWeight_sum]
    _ ≤ ((3*n+2 : ℕ) : ℤ) * (2 * ∑ z, H z) +
        ((3*n+1 : ℕ) : ℤ) * (2 * (3 * ∑ z, H z)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by decide))
        (Int.ofNat_nonneg _))
    _ = (24 * (n : ℤ) + 10) * (∑ z, H z) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring

end CoveringTheory
