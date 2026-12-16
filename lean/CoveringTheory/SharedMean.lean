import CoveringTheory.SharedLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace CoveringTheory
open Finset
open scoped Pointwise

variable {I H Q : Type*} [Fintype I] [AddCommGroup H] [AddCommGroup Q]
  [Fintype H] [Fintype Q] [DecidableEq H] [DecidableEq Q]
  (h : I → H) (s : I → Q) (ξ : Q → H) (C : Finset H)

omit [DecidableEq Q] in
/-- REV3 proj:shared. Normalized finite averages, with each offset counted once. -/
theorem shared_mean :
    (∑ a, ((liftCentres h s ξ C a).card : ℝ) / Fintype.card Q) / Fintype.card H =
      (∑ y, ((C - liftOffsets h s ξ y).card : ℝ) / Fintype.card H) / Fintype.card Q ∧
    (∑ a, ((liftCentres h s ξ C a).card : ℝ) / Fintype.card Q) / Fintype.card H ≤
      ((C.card : ℝ) / Fintype.card H) *
        ((∑ y, ((liftOffsets h s ξ y).card : ℝ)) / Fintype.card Q) := by
  have hs (f : H → ℝ) (a : ℝ) : (∑ i, f i / a) = (∑ i, f i) / a := by
    simp only [div_eq_mul_inv, sum_mul]
  have ht (f : Q → ℝ) (a : ℝ) : (∑ i, f i / a) = (∑ i, f i) / a := by
    simp only [div_eq_mul_inv, sum_mul]
  constructor
  · rw [hs, ht, ← Nat.cast_sum, ← Nat.cast_sum, shared_count, div_right_comm]
  · rw [hs, div_right_comm, ← div_mul_eq_div_div, div_mul_div_comm]
    have hh : (0:ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
    have hq : (0:ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
    apply div_le_div_of_nonneg_right _ (mul_nonneg hh.le hq.le)
    exact_mod_cast shared_bound h s ξ C

theorem shared_window (hc : ∀ x, ∃ i, x - h i ∈ C) :
    Fintype.card H * window univ (univ.image s) ≤ C.card * ∑ y, (liftOffsets h s ξ y).card := by
  refine le_trans ?_ (shared_bound h s ξ C)
  rw [← card_univ, ← sum_const_nat (s := (univ : Finset H))
    (f := fun _ => window univ (univ.image s)) (by intros; rfl)]
  apply sum_le_sum
  intro a _
  apply window_le
  intro x _
  obtain ⟨i,hi⟩ := shared_cover h s ξ C hc a x
  exact ⟨_, mem_image_of_mem _ (mem_univ i),hi⟩

/-- Averaging over a finite family of lifts. The budget is on distinct
offsets and is uniform in the target point. -/
theorem shared_transfer {U : Type*} (F : Finset U) (hf : F.Nonempty) (X : U → Q → H)
    (N : ℕ) (hc : ∀ x, ∃ i, x - h i ∈ C)
    (hb : ∀ y, ∑ u ∈ F, (liftOffsets h s (X u) y).card ≤ N) :
    density (univ.image s) ≤ ((C.card : ℝ) / Fintype.card H) * (N / (F.card : ℝ)) := by
  have hs : (univ.image s).Nonempty := by
    obtain ⟨i,_⟩ := hc 0
    exact ⟨_,mem_image_of_mem _ (mem_univ i)⟩
  have htot : F.card * (Fintype.card H * window univ (univ.image s)) ≤
      C.card * (Fintype.card Q * N) := by
    have ht := sum_le_sum (s := F) (fun u _ => shared_window h s (X u) C hc)
    rw [sum_const, smul_eq_mul, ← mul_sum, sum_comm] at ht
    exact ht.trans (Nat.mul_le_mul_left _ (by simpa using
      (sum_le_sum (s := univ) (fun y _ => hb y))))
  rw [density_finite hs, div_mul_div_comm, div_le_div_iff₀
    (Nat.cast_pos.mpr Fintype.card_pos) (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (card_pos.mpr hf)))]
  simp only [mul_assoc, mul_left_comm, mul_comm] at htot ⊢
  exact_mod_cast htot

end CoveringTheory
