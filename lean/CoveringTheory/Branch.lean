import CoveringTheory.RankSpectrum

namespace CoveringTheory
attribute [local instance] membershipTopology
variable {k : ℕ}

abbrev RowTests (k : ℕ) := Finset (Gamma k)
abbrev Meets (k : ℕ) := Finset (RowTests k × RowTests k)

def rowSpace (P : RowTests k) := rationalSpan (P : Set (Gamma k))

def jointRows (A : RowTests k) (R : Meets k) : RowTests k :=
  A ∪ R.biUnion Prod.snd

def xBound (A : RowTests k) (R : Meets k) (h : ℕ) : Set (AddSubgroup (Gamma k)) :=
  {K | K ∈ familyX k h ∧ rowSpace A ≤ rationalSpan (K : Set (Gamma k)) ∧
    ∀ z ∈ R, rationalSpan (K : Set (Gamma k)) ⊓ rowSpace z.1 = rowSpace z.2}

def yBound (P N : RowTests k) (h : ℕ) : Set (AddSubgroup (Gamma k)) :=
  {K | K ∈ familyY k h ∧ (∀ a ∈ P, a ∈ K) ∧ ∀ a ∈ N, a ∉ K}

def exactBranch (D : ℕ → Set (AddSubgroup (Gamma k))) (s : ℕ) :=
  {K | K ∈ D s ∧ relationRank K = s}

def xCriterion (A : RowTests k) (R : Meets k) (s j : ℕ) : Prop :=
  let W := rowSpace (jointRows A R)
  Module.finrank ℚ W ≤ s ∧ s ≤ j ∧ RootAvoiding (rowLattice W) ∧
    ∀ z ∈ R, W ⊓ rowSpace z.1 = rowSpace z.2 ∧
      s + Module.finrank ℚ (rowSpace z.1) ≤ k-1 + Module.finrank ℚ (rowSpace z.2)

def yCriterion (P N : RowTests k) (s j : ℕ) : Prop :=
  s ≤ j ∧ AddSubgroup.closure (P : Set (Gamma k)) ∈ yBound P N s

def BranchLaw (D : ℕ → Set (AddSubgroup (Gamma k))) (s : ℕ)
    (W : AddSubgroup (Gamma k)) : Prop :=
  (∀ h ≤ s, IsClosed (D h) ∧ CanRaise (D h) h) ∧
  (∀ h ≤ s, D h = {K | K ∈ D s ∧ relationRank K ≤ h}) ∧ IsLeast (D s) W

end CoveringTheory
