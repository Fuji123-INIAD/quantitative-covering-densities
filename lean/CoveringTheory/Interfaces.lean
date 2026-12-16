import CoveringTheory.PatternIntervals

/-! Representation checks for C.1, C.3 and C.4. -/
namespace CoveringTheory
attribute [local instance] presentMem
variable {k j : ℕ} {b : Fin k} {x : Bool} {α e : ℚ} {M : Finset (RowTests k)}

theorem branch_min_rank (c : BranchCode k) :
    relationRank (branchMin true c) = Module.finrank ℚ (rowSpace (jointRows c.2.1 c.2.2.1)) :=
  presented_rank true _

def integerApprox (b : Fin k) (x : Bool) (j : ℕ) (α e : ℚ) :=
  (menuAlgorithm b x j α e).image (integerRows b x)

theorem integer_approx (b : Fin k) (x : Bool) (j : ℕ) (hk : 2 ≤ k) (α : ℚ) (he : 0 < e) :
    let A := presented false '' (integerApprox b x j α e : Set (RowTests k))
    A ⊆ ambientFamily k x j ∧ IsAntichain (· ≤ ·) A ∧
      ∀ K ∈ ambientFamily k x j,
        ((α : ℝ) ≤ freq b K → ∃ L ∈ A, L ≤ K) ∧
        ((∃ L ∈ A, L ≤ K) → (α : ℝ) - e < freq b K) := by
  have h := approximate_menu b x j hk α he
  dsimp only [integerApprox]
  rw [Finset.coe_image,Set.image_image]
  simp only [integerRows_eq]
  refine ⟨?_,h.2.1,?_⟩
  · rintro _ ⟨S,hs,rfl⟩
    exact h.1 _ hs
  · intro K hK
    constructor
    · intro hh
      obtain ⟨S,hs,hl⟩ := (h.2.2 K hK).1 hh
      exact ⟨_,⟨S,hs,rfl⟩,hl⟩
    · rintro ⟨_,⟨S,hs,rfl⟩,hl⟩
      exact (h.2.2 K hK).2 ⟨S,hs,hl⟩

/-- An exact list supplied as input can even have redundant entries. -/
def CoversThreshold (b : Fin k) (x : Bool) (j : ℕ) (α : ℚ) (M : Finset (RowTests k)) :=
  ∀ K ∈ ambientFamily k x j, (α : ℝ) ≤ freq b K ↔ ∃ S ∈ M, presented false S ≤ K

theorem read_redundant (h : CoversThreshold b x j α M) :
    IntPredicate b x j α (readInteger M) := by
  intro S hs
  rw [readInteger,decide_eq_true_eq,h _ hs]
  simp only [presented_le (x := false) (K := presented false S) (fun hf => by cases hf)]

def redundantGap (hk : 2 ≤ k) (h : CoversThreshold b x j α M) :
    {δ : ℚ // LeftGap b x j α δ} :=
  oracleGapOfPredicate hk (read_redundant h)

end CoveringTheory
