import CoveringTheory.Branch
namespace CoveringTheory
attribute [local instance] membershipTopology
variable {k s : ℕ} {D : ℕ → Set (AddSubgroup (Gamma k))} {W : AddSubgroup (Gamma k)}

theorem branch_dense (hl : BranchLaw D s W) : closure (exactBranch D s) = D s :=
  exact_dense (hl.1 s le_rfl).1 (hl.1 s le_rfl).2

theorem branch_exists (hl : BranchLaw D s W) : (exactBranch D s).Nonempty := by
  obtain ⟨L,hL,_,hr,_⟩ := (hl.1 s le_rfl).2 W hl.2.2.1 ∅
  exact ⟨L,hL,hr⟩

theorem branch_rank (hl : BranchLaw D s W) {h : ℕ} (hh : h ≤ s)
    {K : AddSubgroup (Gamma k)} (hK : K ∈ D h) :
    K ∈ D s ∧ relationRank W ≤ relationRank K ∧ relationRank K ≤ h := by
  rw [hl.2.1 h hh] at hK
  exact ⟨hK.1,membership_rank_mono (hl.2.2.2 hK.1),hK.2⟩

theorem branch_derived (hl : BranchLaw D s W) {h : ℕ} (hh : h+1 ≤ s) :
    derivedSet (D (h+1)) = D h := by
  rw [derived_rank (hl.1 _ hh).1 (hl.1 _ hh).2 (fun _ hK => (branch_rank hl hh hK).2.2),
    hl.2.1 h (by omega), hl.2.1 (h+1) hh]
  ext K
  exact ⟨fun a => ⟨a.1.1,Nat.le_of_lt_succ a.2⟩,fun a =>
    ⟨⟨a.1,Nat.le_succ_of_le a.2⟩,Nat.lt_succ_of_le a.2⟩⟩

theorem branch_bottom (hl : BranchLaw D s W) :
    derivedSet (D (relationRank W)) = ∅ := by
  have hp := (branch_rank hl le_rfl hl.2.2.1).2.2
  rw [derived_rank (hl.1 _ hp).1 (hl.1 _ hp).2 (fun _ hK => (branch_rank hl hp hK).2.2)]
  exact Set.eq_empty_iff_forall_not_mem.mpr fun _ h => (not_lt.mpr (branch_rank hl hp h.1).2.1) h.2

end CoveringTheory
