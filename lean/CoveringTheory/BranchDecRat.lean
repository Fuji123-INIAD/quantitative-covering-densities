import CoveringTheory.BranchCode
import CoveringTheory.EffectiveRat

namespace CoveringTheory
variable {k : ℕ}
attribute [local instance] ratMemDec

def ratLeDec (P Q : RowTests k) : Decidable (rowSpace P ≤ rowSpace Q) :=
  decidable_of_iff (∀ a ∈ P, ratRow a ∈ rowSpace Q) rowSpace_le_iff.symm

attribute [local instance] ratLeDec

def ratMeetDec (P B C : RowTests k) :
    Decidable (rowSpace P ⊓ rowSpace B = rowSpace C) :=
  decidable_of_iff (rowSpace C ≤ rowSpace P ∧ rowSpace C ≤ rowSpace B ∧
      rowDim (P ∪ B) + rowDim C = rowDim P + rowDim B)
    (by simp only [rowDim_eq,meet_finite])

def ratRootsDec (P : RowTests k) : Decidable (RootAvoiding (rowLattice (rowSpace P))) :=
  decidable_of_iff (∀ i l : Fin k, i ≠ l → ratRow (root i l) ∉ rowSpace P)
    (by simp only [RootAvoiding,mem_rowLattice])

attribute [local instance] ratMeetDec ratRootsDec

def xCheck (A : RowTests k) (R : Meets k) (s j : ℕ) : Decidable (xCriterion A R s j) :=
  let P := jointRows A R
  decidable_of_iff (rowDim P ≤ s ∧ s ≤ j ∧ RootAvoiding (rowLattice (rowSpace P)) ∧
    ∀ z ∈ R, rowSpace P ⊓ rowSpace z.1 = rowSpace z.2 ∧
      s + rowDim z.1 ≤ k-1 + rowDim z.2)
    (by simp only [rowDim_eq,P,xCriterion])

def xPresentDec (j : ℕ) (c : BranchCode k) (P : RowTests k) :
    Decidable (presented true P ∈ branchSet true j c) :=
  decidable_of_iff (c.1 ≤ j ∧ RootAvoiding (rowLattice (rowSpace P)) ∧
    rowSpace c.2.1 ≤ rowSpace P ∧
    (∀ z ∈ c.2.2.1, rowSpace P ⊓ rowSpace z.1 = rowSpace z.2) ∧ rowDim P = c.1) (by
      have he : presented true P = rowLattice (rowSpace P) := rfl
      simp only [branchSet,branchD,if_true,exactBranch,xBound,familyX,familyY,
        Set.mem_setOf_eq,presented_span,presented_rank,rowDim_eq]
      have hs := presented_sat true P rfl
      rw [he] at hs ⊢
      exact ⟨fun h => ⟨h.1,⟨⟨hs,h.2.1,h.2.2.2.2.le⟩,h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2⟩,
        fun h => ⟨h.1,h.2.1.1.2.1,h.2.1.2.1,h.2.1.2.2,h.2.2⟩⟩)

end CoveringTheory
