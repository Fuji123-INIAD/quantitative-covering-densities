import CoveringTheory.BranchUnion
import CoveringTheory.CodedSearch

namespace CoveringTheory
variable {k : ℕ}

/-- A list of integral rows for an integer span or its saturation. -/
def presented (x : Bool) (P : RowTests k) : AddSubgroup (Gamma k) :=
  if x then hull (P : Set (Gamma k)) else AddSubgroup.closure (P : Set (Gamma k))

def ambientFamily (k : ℕ) (x : Bool) (j : ℕ) :=
  if x then familyX k j else familyY k j

theorem presented_span (x : Bool) (P : RowTests k) :
    rationalSpan (presented x P : Set (Gamma k)) = rowSpace P := by
  cases x
  · exact span_closure_eq _
  · exact span_hull_eq _

theorem presented_subset (x : Bool) (P : RowTests k) : (P : Set (Gamma k)) ⊆ presented x P := by
  cases x
  · exact AddSubgroup.subset_closure
  · exact subset_hull _

theorem presented_le {x : Bool} {K : AddSubgroup (Gamma k)} (hs : x = true → Saturated K)
    {P : RowTests k} : presented x P ≤ K ↔ ∀ a ∈ P, a ∈ K := by
  constructor
  · exact fun h _ ha => h (presented_subset x P ha)
  · intro h
    cases x
    · exact (AddSubgroup.closure_le _).mpr (fun a ha => h a ha)
    · exact (hull_mono (show (P : Set (Gamma k)) ⊆ K from fun a ha => h a ha)).trans (hs rfl)

theorem presented_exists {x : Bool} {K : AddSubgroup (Gamma k)} (hs : x = true → Saturated K) :
    ∃ P : RowTests k, presented x P = K := by
  obtain ⟨P,hP⟩ := membership_fg K
  refine ⟨P,le_antisymm ((presented_le hs).mpr ?_) ?_⟩
  · intro a ha
    rw [← hP]
    exact AddSubgroup.subset_closure ha
  · rw [← hP]
    exact (AddSubgroup.closure_le _).mpr (presented_subset x P)

theorem presented_rank (x : Bool) (P : RowTests k) :
    relationRank (presented x P) = Module.finrank ℚ (rowSpace P) := by
  rw [relationRank,presented_span]

theorem ambient_iff {x : Bool} {j : ℕ} {K : AddSubgroup (Gamma k)} :
    K ∈ ambientFamily k x j ↔ (x = true → Saturated K) ∧ RootAvoiding K ∧ relationRank K ≤ j := by
  cases x <;> simp [ambientFamily,familyX,familyY]

theorem presented_sat (x : Bool) (P : RowTests k) : x = true → Saturated (presented x P) := by
  rintro rfl
  exact hull_saturated _

theorem meet_finite (P B C : RowTests k) :
    rowSpace P ⊓ rowSpace B = rowSpace C ↔
      rowSpace C ≤ rowSpace P ∧ rowSpace C ≤ rowSpace B ∧
      Module.finrank ℚ (rowSpace (P ∪ B)) + Module.finrank ℚ (rowSpace C) =
        Module.finrank ℚ (rowSpace P) + Module.finrank ℚ (rowSpace B) := by
  have he : rowSpace (P ∪ B) = rowSpace P ⊔ rowSpace B := by
    rw [rowSpace,Finset.coe_union,rationalSpan,Set.image_union,Submodule.span_union]
    rfl
  rw [he]
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace P) (rowSpace B)
  constructor
  · intro h
    rw [← h]
    exact ⟨inf_le_left,inf_le_right,hd⟩
  · rintro ⟨hp,hb,h⟩
    exact (Submodule.eq_of_le_of_finrank_eq (le_inf hp hb) (by omega)).symm

end CoveringTheory
