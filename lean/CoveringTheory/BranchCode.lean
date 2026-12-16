import CoveringTheory.Presentation

namespace CoveringTheory
variable {k : ℕ}

/-- Rank and positive rows, then intersection tests for X and forbidden rows for Y.
Only the component for the chosen family is used. -/
abbrev BranchCode (k : ℕ) := ℕ × RowTests k × Meets k × RowTests k

def capOK (k : ℕ) (x : Bool) (j : ℕ) : Prop := if x then j < k-1 else j ≤ k-1

def branchD (x : Bool) (c : BranchCode k) :=
  if x then xBound c.2.1 c.2.2.1 else yBound c.2.1 c.2.2.2

def branchMin (x : Bool) (c : BranchCode k) :=
  if x then rowLattice (rowSpace (jointRows c.2.1 c.2.2.1))
  else AddSubgroup.closure (c.2.1 : Set (Gamma k))

def branchTest (x : Bool) (j : ℕ) (c : BranchCode k) : Prop :=
  if x then xCriterion c.2.1 c.2.2.1 c.1 j else yCriterion c.2.1 c.2.2.2 c.1 j

def branchSet (x : Bool) (j : ℕ) (c : BranchCode k) :=
  {K | c.1 ≤ j ∧ K ∈ exactBranch (branchD x c) c.1}

def constrained (x : Bool) (j : ℕ) (F : Finset (BranchCode k)) :=
  ⋃ c ∈ F, branchSet x j c

theorem branch_ambient {x : Bool} {j : ℕ} {c : BranchCode k} :
    branchSet x j c ⊆ ambientFamily k x j := by
  rintro K ⟨hs,hK,hr⟩
  cases x
  · change K ∈ yBound _ _ _ at hK
    exact ⟨hK.1.1,hr.le.trans hs⟩
  · change K ∈ xBound _ _ _ at hK
    exact ⟨hK.1.1,hK.1.2.1,hr.le.trans hs⟩

theorem constrained_ambient {x : Bool} {j : ℕ} {F : Finset (BranchCode k)} :
    constrained x j F ⊆ ambientFamily k x j := by
  intro K h
  obtain ⟨_,_,hc⟩ := Set.mem_iUnion₂.mp h
  exact branch_ambient hc

theorem branch_presentable {x : Bool} {j : ℕ} {c : BranchCode k}
    (h : (branchSet x j c).Nonempty) : ∃ P : RowTests k, presented x P ∈ branchSet x j c := by
  obtain ⟨K,hK⟩ := h
  obtain ⟨P,hP⟩ := presented_exists (ambient_iff.mp (branch_ambient hK)).1
  exact ⟨P,hP.symm ▸ hK⟩

end CoveringTheory
