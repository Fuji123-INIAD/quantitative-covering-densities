import CoveringTheory.BranchImage

namespace CoveringTheory
attribute [local instance] membershipTopology
open Finset
variable {k : ℕ}

theorem represent_space {E : Submodule ℚ (Fin k → ℚ)} (he : E ≤ rowAmbient k) :
    ∃ P : RowTests k, rowSpace P = E := by
  obtain ⟨P,hP⟩ := membership_fg (rowLattice E)
  exact ⟨P,by rw [rowSpace,← span_closure_eq,hP,span_rowLattice he]⟩

theorem rowSpace_le_iff {P : RowTests k} {E : Submodule ℚ (Fin k → ℚ)} :
    rowSpace P ≤ E ↔ ∀ a ∈ P, ratRow a ∈ E := by
  rw [rowSpace,rationalSpan,Submodule.span_le]
  exact ⟨fun h a ha => h ⟨a,ha,rfl⟩,by rintro h _ ⟨a,ha,rfl⟩; exact h a ha⟩

theorem bundle_rows (L : Finset (RowTests k)) (E : Submodule ℚ (Fin k → ℚ)) :
    rowSpace (L.biUnion id) ≤ E ↔ ∀ P ∈ L, rowSpace P ≤ E := by
  simp only [rowSpace_le_iff]
  constructor
  · exact fun h P hP a ha => h a (mem_biUnion.mpr ⟨P,hP,ha⟩)
  · intro h a ha
    obtain ⟨P,hP,hA⟩ := mem_biUnion.mp ha
    exact h P hP a hA

variable {ι : Type*} {X : Type*} [TopologicalSpace X]

theorem closure_branches (F : Finset ι) (T : ι → Set X) :
    closure (⋃ i ∈ F, T i) = ⋃ i ∈ F, closure (T i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih => simp only [Finset.set_biUnion_insert, closure_union, ih]

theorem derived_branches (F : Finset ι) (T : ι → Set X) :
    derivedSet (⋃ i ∈ F, T i) = ⋃ i ∈ F, derivedSet (T i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.not_mem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact Set.eq_empty_of_subset_empty ((isClosed_iff_derivedSet_subset _).mp isClosed_empty)
  | @insert i F hi ih => simp only [Finset.set_biUnion_insert, derivedSet_union, ih]

theorem surviving_closure (F : Finset ι) (T D : ι → Set X) (good : ι → Prop)
    (he : ∀ i ∈ F, good i ↔ (T i).Nonempty)
    (hd : ∀ i ∈ F, good i → closure (T i) = D i) :
    closure (⋃ i ∈ F, T i) = ⋃ i ∈ F, ⋃ (_ : good i), D i := by
  rw [closure_branches]
  apply Set.iUnion_congr
  intro i
  apply Set.iUnion_congr
  intro hi
  by_cases h : good i
  · simp [h,hd i hi h]
  · have ht := Set.not_nonempty_iff_eq_empty.mp (mt (he i hi).mpr h)
    simp [h,ht]

theorem branch_critical {D : ℕ → Set (AddSubgroup (Gamma k))} {s : ℕ}
    {W : AddSubgroup (Gamma k)} (hl : BranchLaw D s W) {h : ℕ}
    (hh : h < relationRank W) : D h = ∅ := by
  have := (branch_rank hl le_rfl hl.2.2.1).2.2
  exact Set.eq_empty_iff_forall_not_mem.mpr fun _ hm =>
    let ht := branch_rank hl (show h ≤ s by omega) hm
    (not_le.mpr hh) (ht.2.1.trans ht.2.2)

end CoveringTheory
