import CoveringTheory.BranchDecRat
import CoveringTheory.BranchYDec
import CoveringTheory.Feasibility

namespace CoveringTheory
variable {k : ℕ}
attribute [local instance] intMemDec gammaEnc

def presentMem (x : Bool) (P : RowTests k) (a : Gamma k) :
    Decidable (a ∈ presented x P) := by
  cases x
  · exact intMemDec P a
  · exact ratMemDec P a

attribute [local instance] presentMem

def presentRoots (x : Bool) (P : RowTests k) : Decidable (RootAvoiding (presented x P)) :=
  inferInstanceAs (Decidable (∀ i l : Fin k, i ≠ l → root i l ∉ presented x P))

def presentLe (x : Bool) (P Q : RowTests k) : Decidable (presented x P ≤ presented x Q) :=
  decidable_of_iff (∀ a ∈ P, a ∈ presented x Q) (presented_le (presented_sat x Q)).symm

attribute [local instance] presentRoots

def presentValid (x : Bool) (j : ℕ) (P : RowTests k) :
    Decidable (presented x P ∈ ambientFamily k x j) :=
  decidable_of_iff (RootAvoiding (presented x P) ∧ rowDim P ≤ j)
    (by rw [ambient_iff,presented_rank,rowDim_eq,and_iff_right (presented_sat x P)])

def yCheck (P N : RowTests k) (s j : ℕ) : Decidable (yCriterion P N s j) :=
  decidable_of_iff (s ≤ j ∧ (RootAvoiding (presented false P) ∧ rowDim P ≤ s) ∧
    (∀ a ∈ P, a ∈ presented false P) ∧ ∀ a ∈ N, a ∉ presented false P)
    (by rw [rowDim_eq,← presented_rank false]; rfl)

def yPresentDec (j : ℕ) (c : BranchCode k) (P : RowTests k) :
    Decidable (presented false P ∈ branchSet false j c) :=
  decidable_of_iff (c.1 ≤ j ∧ ((RootAvoiding (presented false P) ∧ rowDim P ≤ c.1) ∧
      (∀ a ∈ c.2.1, a ∈ presented false P) ∧ ∀ a ∈ c.2.2.2, a ∉ presented false P) ∧
      rowDim P = c.1)
    (by rw [rowDim_eq,← presented_rank false]; rfl)

def branchDec (x : Bool) (j : ℕ) (c : BranchCode k) : Decidable (branchTest x j c) := by
  cases x
  · exact yCheck _ _ _ _
  · exact xCheck _ _ _ _

def branchMember (x : Bool) (j : ℕ) (c : BranchCode k) (P : RowTests k) :
    Decidable (presented x P ∈ branchSet x j c) := by
  cases x
  · exact yPresentDec j c P
  · exact xPresentDec j c P

attribute [local instance] branchDec branchMember

def familyDec (x : Bool) (j : ℕ) (F : Finset (BranchCode k)) (hj : capOK k x j) :
    Decidable (constrained x j F).Nonempty :=
  decidable_of_iff (∃ c ∈ F, branchTest x j c) (constrained_nonempty hj F).symm

def branchWitness (x : Bool) (j : ℕ) (c : BranchCode k)
    (hj : capOK k x j) (h : branchTest x j c) :
    {P : RowTests k // presented x P ∈ branchSet x j c} :=
  codedFind (fun P => presented x P ∈ branchSet x j c)
    (branch_presentable ((feasibility hj).mp h))

end CoveringTheory
