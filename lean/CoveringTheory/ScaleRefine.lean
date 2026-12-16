import CoveringTheory.ScaleIndex
import CoveringTheory.Refinement

namespace CoveringTheory

variable {G : Type*} [AddCommGroup G] [Module.Free ℤ G] [Module.Finite ℤ G]

theorem scale_refine {P : AddSubgroup G} [Fintype (G ⧸ P)]
    {S : Finset G} {c : Finset (G ⧸ P)} (hc : QuotCover (QuotientAddGroup.mk' P) S c) :
    0 < P.index ∧ ∃ (_ : Fintype (G ⧸ scalePeriod G P.index))
      (b : Finset (G ⧸ scalePeriod G P.index)),
      QuotCover (QuotientAddGroup.mk' (scalePeriod G P.index)) S b ∧
      (∀ x, QuotientAddGroup.mk' (scalePeriod G P.index) x ∈ b ↔ QuotientAddGroup.mk' P x ∈ c) ∧
      (b.card : ℝ) / Fintype.card (G ⧸ scalePeriod G P.index) =
      (c.card : ℝ) / Fintype.card (G ⧸ P) := by
  have hp : 0 < P.index := by rw [AddSubgroup.index_eq_card]; exact Nat.card_pos
  letI := scalePeriod_finite G P.index hp
  letI : Fintype (G ⧸ scalePeriod G P.index) := Fintype.ofFinite _
  exact ⟨hp, inferInstance, refine_period (scalePeriod_le_index P) hc⟩

theorem scale_fraction {S : Finset G} {r : ℝ} (hr : r ∈ fractions S) :
    ∃ m : ℕ, 0 < m ∧ ∃ (_ : Fintype (G ⧸ scalePeriod G m)) (b : Finset (G ⧸ scalePeriod G m)),
      QuotCover (QuotientAddGroup.mk' (scalePeriod G m)) S b ∧
      r = (b.card : ℝ) / Fintype.card (G ⧸ scalePeriod G m) := by
  obtain ⟨P, fi, c, hc, rfl⟩ := hr
  obtain ⟨hp, ft, b, hb, _, he⟩ := scale_refine hc
  exact ⟨P.index, hp, ft, b, hb, he.symm⟩

end CoveringTheory
