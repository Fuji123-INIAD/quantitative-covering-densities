import CoveringTheory.LocalExchange
import CoveringTheory.Separation
import Mathlib.Data.Real.Archimedean

namespace CoveringTheory
open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G]

/-- Quotient representatives of periodic covers. A Fintype here witnesses finite index. -/
def fractions (S : Finset G) : Set ℝ :=
  {r | ∃ (P : AddSubgroup G) (_ : Fintype (G ⧸ P)) (c : Finset (G ⧸ P)),
    QuotCover (QuotientAddGroup.mk' P) S c ∧ r = (c.card : ℝ) / Fintype.card (G ⧸ P)}

noncomputable def density (S : Finset G) : ℝ := sInf (fractions S)

variable {S F W : Finset G}

theorem fractions_nonempty (hs : S.Nonempty) : (fractions S).Nonempty := by
  let P : AddSubgroup G := ⊤
  letI : Fintype (G ⧸ P) := Fintype.ofFinite _
  obtain ⟨c, hc⟩ := optimal_exists (QuotientAddGroup.mk' P) hs
  exact ⟨_, P, inferInstance, c, hc.1, rfl⟩

theorem fractions_bdd (S : Finset G) : BddBelow (fractions S) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨P, fi, c, _, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

variable [DecidableEq G]

theorem density_lower (hf : F.Nonempty) (hs : S.Nonempty) :
    (window F S : ℝ) / (F - S).card ≤ density S := by
  classical
  refine le_csInf (fractions_nonempty hs) ?_
  rintro _ ⟨P, fi, c, hc, rfl⟩
  obtain ⟨f,hf⟩ := hf
  obtain ⟨s,hs⟩ := hs
  have hd : 0 < (F - S).card :=
    card_pos.mpr ⟨_, mem_sub.mpr ⟨f,hf,s,hs,rfl⟩⟩
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  rw [mul_comm, mul_comm (c.card : ℝ)]
  exact_mod_cast lower F hc

theorem density_upper [AddGroup.FG G] (hs : S.Nonempty) (hw : W.Nonempty)
    (h : W + S ⊆ F) : density S ≤ (window F S : ℝ) / W.card := by
  classical
  obtain ⟨P, hP, hp⟩ := separate_finite W
  letI : P.FiniteIndex := hP
  letI : Fintype (G ⧸ P) := AddSubgroup.fintypeQuotientOfFiniteIndex
  obtain ⟨c, ho⟩ := optimal_exists (QuotientAddGroup.mk' P) hs
  refine le_trans (csInf_le (fractions_bdd S) ⟨P, inferInstance, c, ho.1, rfl⟩) ?_
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr (card_pos.mpr hw))).mpr
  rw [mul_comm, mul_comm (window F S : ℝ)]
  exact_mod_cast upper h hp ho

def erosion (F S : Finset G) := (F - S).filter fun w => ∀ s ∈ S, w + s ∈ F

theorem mem_erosion (hs : S.Nonempty) (w : G) :
    w ∈ erosion F S ↔ ∀ s ∈ S, w + s ∈ F := by
  rw [erosion, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨s, hs⟩ := hs
  exact mem_sub.mpr ⟨_, h s hs, s, hs, add_sub_cancel_right _ _⟩

/-- REV3 Lemma 2.1. -/
theorem finite_window [AddGroup.FG G] (hf : F.Nonempty) (hs : S.Nonempty) :
    (window F S : ℝ) / (F - S).card ≤ density S ∧
    ((erosion F S).Nonempty → density S ≤ (window F S : ℝ) / (erosion F S).card) := by
  refine ⟨density_lower hf hs, fun hw => density_upper hs hw ?_⟩
  intro z hz
  obtain ⟨w,hw,s,hS,rfl⟩ := mem_add.mp hz
  exact (mem_erosion hs w).mp hw s hS

theorem expanded [AddGroup.FG G] {E : Finset G} (he : E.Nonempty) (hs : S.Nonempty) :
    (window (E + S) S : ℝ) / (E + S - S).card ≤ density S ∧
      density S ≤ (window (E + S) S : ℝ) / E.card := by
  refine ⟨density_lower ?_ hs, density_upper hs he (Subset.refl _)⟩
  obtain ⟨e, he⟩ := he
  obtain ⟨s, hs⟩ := hs
  exact ⟨_, mem_add.mpr ⟨e,he,s,hs,rfl⟩⟩

theorem density_finite [Fintype G] (hs : S.Nonempty) :
    density S = (window univ S : ℝ) / Fintype.card G := by
  have hu : (univ : Finset G) - S = univ := by
    obtain ⟨s,hs⟩ := hs
    apply eq_univ_of_forall
    intro x
    exact mem_sub.mpr ⟨x+s,mem_univ _,s,hs,add_sub_cancel_right _ _⟩
  apply le_antisymm
  · simpa using (density_upper (F := univ) hs (univ_nonempty (α := G)) (subset_univ _))
  · simpa [hu] using density_lower (univ_nonempty (α := G)) hs

end CoveringTheory
