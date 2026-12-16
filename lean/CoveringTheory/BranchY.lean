import CoveringTheory.BranchLaw

/-! Integer branches. Raising rank while retaining the negative tests in N
also retains all positive tests, since the new subgroup contains the old one. -/
namespace CoveringTheory
attribute [local instance] membershipTopology
variable {k s j : ℕ} {P N : RowTests k}

theorem y_closed (P N : RowTests k) (s : ℕ) : IsClosed (yBound P N s) := by
  rw [yBound, Set.setOf_and, Set.setOf_and]
  refine (closed_Y k s).inter (IsClosed.inter ?_ ?_)
  · exact membership_closed_all (fun a => membership_closed_all (fun _ =>
      (membership_clopen a).isClosed))
  · exact membership_closed_all (fun a => membership_closed_all (fun _ =>
      (membership_clopen a).compl.isClosed))

theorem y_raise (P N : RowTests k) (hs : s ≤ k-1) : CanRaise (yBound P N s) s := by
  intro K hK F
  obtain ⟨L,hL,hle,hr,hf⟩ := extend_Y hs hK.1 (N ∪ F)
  exact ⟨L,⟨hL,fun a ha => hle (hK.2.1 a ha),fun a ha h =>
    hK.2.2 a ha (hf a (Finset.mem_union_left _ ha) h)⟩,hle,hr,
    fun a ha => hf a (Finset.mem_union_right _ ha)⟩

theorem y_closure_le {K : AddSubgroup (Gamma k)} (h : K ∈ yBound P N s) :
    AddSubgroup.closure (P : Set (Gamma k)) ≤ K :=
  (AddSubgroup.closure_le _).mpr (fun a ha => h.2.1 a ha)

theorem y_law (hj : j ≤ k-1) (hc : yCriterion P N s j) :
    BranchLaw (yBound P N) s (AddSubgroup.closure (P : Set (Gamma k))) := by
  refine ⟨fun h hh => ⟨y_closed _ _ _, y_raise _ _ (hh.trans (hc.1.trans hj))⟩, ?_,
    hc.2, fun _ h => y_closure_le h⟩
  intro h hh
  ext K
  exact ⟨fun a => ⟨⟨⟨a.1.1,a.1.2.trans hh⟩,a.2⟩,a.1.2⟩,
    fun a => ⟨⟨a.1.1.1,a.2⟩,a.1.2⟩⟩

theorem y_criterion (P N : RowTests k) (s : ℕ) {j : ℕ} (hj : j ≤ k-1) :
    yCriterion P N s j ↔ s ≤ j ∧ (exactBranch (yBound P N) s).Nonempty := by
  refine ⟨fun h => ⟨h.1,branch_exists (y_law hj h)⟩, ?_⟩
  rintro ⟨hs,K,hK,_⟩
  have h := y_closure_le hK
  exact ⟨hs,⟨fun i l hil hr => hK.1.1 i l hil (h hr),
    (membership_rank_mono h).trans hK.1.2⟩,fun _ ha => AddSubgroup.subset_closure ha,
    fun a ha hm => hK.2.2 a ha (h hm)⟩

end CoveringTheory
