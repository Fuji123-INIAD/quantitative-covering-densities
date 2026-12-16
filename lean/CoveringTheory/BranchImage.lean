import CoveringTheory.BranchLaw
namespace CoveringTheory
attribute [local instance] membershipTopology
variable {k s : ℕ} {D : ℕ → Set (AddSubgroup (Gamma k))} {W : AddSubgroup (Gamma k)}
variable (b : Fin k) (hk : 2 ≤ k) (hl : BranchLaw D s W)
include hk hl

theorem branch_image :
    closure (freq b '' exactBranch D s) = freq b '' D s := by
  letI := membership_compact (Gamma k)
  have hf := freq_continuous b hk
  refine Set.Subset.antisymm (closure_minimal (Set.image_mono (fun _ h => h.1))
    (((hl.1 s le_rfl).1.isCompact.image hf).isClosed)) ?_
  have h := image_closure_subset_closure_image (s := exactBranch D s) hf
  rwa [branch_dense hl] at h

theorem branch_inf : sInf (freq b '' exactBranch D s) = freq b W := by
  have hn := (branch_exists hl).image (freq b)
  refine le_antisymm ?_ (le_csInf hn ?_)
  · have hm : freq b W ∈ closure (freq b '' exactBranch D s) := by
      rw [branch_image b hk hl]
      exact ⟨W,hl.2.2.1,rfl⟩
    have hb : BddBelow (freq b '' exactBranch D s) := by
      refine ⟨0,?_⟩
      rintro _ ⟨K,_,rfl⟩
      exact freq_nonneg b K
    exact closure_minimal (fun _ h => csInf_le hb h) isClosed_Ici hm
  · rintro _ ⟨K,hK,rfl⟩
    exact freq_mono b (hl.2.2.2 hK.1)

theorem branch_max : ∃ v, IsGreatest (freq b '' exactBranch D s) v ∧
    IsGreatest (freq b '' D s) v := by
  obtain ⟨K,hK,hm⟩ := freq_max b hk (branch_exists hl)
  have hg : IsGreatest (freq b '' exactBranch D s) (freq b K) := by
    refine ⟨⟨K,hK,rfl⟩,?_⟩
    rintro _ ⟨J,hJ,rfl⟩
    exact hm J hJ
  refine ⟨_,hg,⟨K,hK.1,rfl⟩,?_⟩
  rw [← branch_image b hk hl]
  exact closure_minimal hg.2 isClosed_Iic

theorem branch_iterate {i : ℕ} (hi : i ≤ s - relationRank W) :
    derivedSet^[i] (closure (freq b '' exactBranch D s)) ⊆ freq b '' D (s-i) := by
  letI := membership_compact (Gamma k)
  rw [branch_image b hk hl]
  induction i with
  | zero => exact Set.Subset.rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have h := (derivedSet_mono _ _ (ih (by omega))).trans
      (derived_image (hl.1 (s-i) (by omega)).1.isCompact (freq_continuous b hk))
    have he : derivedSet (D (s-i)) = D (s-(i+1)) := by
      simpa only [show s-(i+1)+1 = s-i by omega] using
        branch_derived hl (h := s-(i+1)) (by omega)
    rw [he] at h
    exact h

theorem branch_terminal :
    derivedSet^[s - relationRank W + 1] (closure (freq b '' exactBranch D s)) = ∅ := by
  letI := membership_compact (Gamma k)
  have hp := (branch_rank hl le_rfl hl.2.2.1).2.2
  have h := branch_iterate b hk hl (i := s - relationRank W) le_rfl
  rw [Nat.sub_sub_self hp] at h
  rw [Function.iterate_succ_apply']
  have ht := (derivedSet_mono _ _ h).trans
    (derived_image (hl.1 _ hp).1.isCompact (freq_continuous b hk))
  rw [branch_bottom hl,Set.image_empty] at ht
  exact Set.eq_empty_of_subset_empty ht

end CoveringTheory
