import CoveringTheory.Transport

/-! REV3, Lemma 3.2. Every paired mark uses the same lift of a given point.
Offsets and centres are finite sets, so coincidences are counted only once. -/
namespace CoveringTheory
open Finset
open scoped Pointwise

variable {I H Q : Type*} [Fintype I] [AddCommGroup H] [AddCommGroup Q]
  [DecidableEq H] (h : I → H) (s : I → Q) (ξ : Q → H) (C : Finset H)

def liftOffsets (y : Q) : Finset H :=
  univ.image (fun i => ξ (y + s i) - h i)

variable [Fintype Q]

def liftCentres (a : H) : Finset Q :=
  univ.filter (fun y => a ∈ C - liftOffsets h s ξ y)

theorem mem_liftCentres (a : H) (y : Q) :
    y ∈ liftCentres h s ξ C a ↔ ∃ z ∈ liftOffsets h s ξ y, a + z ∈ C := by
  rw [liftCentres, mem_filter, and_iff_right (mem_univ _), mem_sub]
  constructor
  · rintro ⟨c, hc, z, hz, rfl⟩
    exact ⟨z, hz, by rwa [sub_add_cancel]⟩
  · rintro ⟨z, hz, hc⟩
    exact ⟨a+z, hc, z, hz, add_sub_cancel_right _ _⟩

theorem shared_cover (hc : ∀ x, ∃ i, x - h i ∈ C) (a : H) (x : Q) :
    ∃ i, x - s i ∈ liftCentres h s ξ C a := by
  obtain ⟨i, hi⟩ := hc (a + ξ x)
  refine ⟨i, (mem_liftCentres h s ξ C a _).mpr ⟨_, mem_image_of_mem _ (mem_univ i), ?_⟩⟩
  rwa [sub_add_cancel, ← add_sub_assoc]

variable [Fintype H]

theorem shared_count :
    (∑ a, (liftCentres h s ξ C a).card) = ∑ y, (C - liftOffsets h s ξ y).card := by
  simp only [liftCentres, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← card_filter, filter_mem_eq_inter, univ_inter]

theorem shared_bound :
    (∑ a, (liftCentres h s ξ C a).card) ≤ C.card * ∑ y, (liftOffsets h s ξ y).card := by
  rw [shared_count, mul_sum]
  exact sum_le_sum fun y _ => card_image₂_le (· - ·) C (liftOffsets h s ξ y)

end CoveringTheory
