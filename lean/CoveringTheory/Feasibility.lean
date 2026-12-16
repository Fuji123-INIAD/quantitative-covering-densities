import CoveringTheory.BranchCode
import CoveringTheory.BranchX
import CoveringTheory.BranchY

namespace CoveringTheory
attribute [local instance] membershipTopology
variable {k : ℕ} {x : Bool} {j : ℕ} {c : BranchCode k}

theorem feasibility (hj : capOK k x j) :
    branchTest x j c ↔ (branchSet x j c).Nonempty := by
  have h : (branchSet x j c).Nonempty ↔ c.1 ≤ j ∧
      (exactBranch (branchD x c) c.1).Nonempty :=
    ⟨by rintro ⟨K,hs,hK⟩; exact ⟨hs,K,hK⟩, by rintro ⟨hs,K,hK⟩; exact ⟨K,hs,hK⟩⟩
  rw [h]
  cases x
  · exact y_criterion _ _ _ hj
  · exact x_iff hj

theorem branch_law (hj : capOK k x j) (hc : branchTest x j c) :
    BranchLaw (branchD x c) c.1 (branchMin x c) := by
  cases x
  · exact y_law (j := j) hj hc
  · exact x_law (j := j) hj hc

theorem branch_eq (hj : capOK k x j) (hc : branchTest x j c) :
    branchSet x j c = exactBranch (branchD x c) c.1 := by
  obtain ⟨_,hs,_⟩ := (feasibility hj).mp hc
  simp [branchSet,hs]

theorem constrained_closure (hj : capOK k x j) (F : Finset (BranchCode k)) :
    closure (constrained x j F) =
      ⋃ c ∈ F, ⋃ (_ : branchTest x j c), branchD x c c.1 := by
  apply surviving_closure F (branchSet x j) (fun c => branchD x c c.1)
    (branchTest x j) (fun _ _ => feasibility hj)
  intro c _ hc
  rw [branch_eq hj hc,branch_dense (branch_law hj hc)]

theorem constrained_nonempty (hj : capOK k x j) (F : Finset (BranchCode k)) :
    (constrained x j F).Nonempty ↔ ∃ c ∈ F, branchTest x j c := by
  constructor
  · rintro ⟨K,hK⟩
    obtain ⟨c,hc,hm⟩ := Set.mem_iUnion₂.mp hK
    exact ⟨c,hc,(feasibility hj).mpr ⟨K,hm⟩⟩
  · rintro ⟨c,hc,hm⟩
    obtain ⟨K,hK⟩ := (feasibility hj).mp hm
    exact ⟨K,Set.mem_iUnion₂.mpr ⟨c,hc,hK⟩⟩

theorem constrained_image (hj : capOK k x j) (b : Fin k) (hk : 2 ≤ k)
    (F : Finset (BranchCode k)) :
    closure (freq b '' constrained x j F) =
      freq b '' (⋃ c ∈ F, ⋃ (_ : branchTest x j c), branchD x c c.1) := by
  letI := membership_compact (Gamma k)
  rw [← constrained_closure hj F]
  exact Set.Subset.antisymm (closure_minimal (Set.image_mono subset_closure)
    (isClosed_closure.isCompact.image (freq_continuous b hk)).isClosed)
    (image_closure_subset_closure_image (freq_continuous b hk))

end CoveringTheory
