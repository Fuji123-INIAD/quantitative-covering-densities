import CoveringTheory.MembershipClosed
import CoveringTheory.ExtensionX
import CoveringTheory.ExtensionY
import CoveringTheory.RankFinite
import Mathlib.Topology.DerivedSet

namespace CoveringTheory
open Filter Topology
attribute [local instance] membershipTopology
variable {k j : ℕ} {S : Set (AddSubgroup (Gamma k))}

def CanRaise (S : Set (AddSubgroup (Gamma k))) (j : ℕ) : Prop :=
  ∀ K ∈ S, ∀ F : Finset (Gamma k), ∃ L ∈ S, K ≤ L ∧ relationRank L = j ∧
    ∀ a ∈ F, a ∈ L → a ∈ K

theorem exact_dense (hc : IsClosed S) (hr : CanRaise S j) :
    closure {K | K ∈ S ∧ relationRank K = j} = S := by
  refine Set.Subset.antisymm (closure_minimal (fun _ h => h.1) hc) ?_
  intro K hK
  apply mem_closure_iff_nhds.mpr
  intro U hu
  obtain ⟨F,hF⟩ := membership_nhds hu
  obtain ⟨L,hL,hle,he,hf⟩ := hr K hK F
  exact ⟨L,hF L (fun a ha => ⟨fun h => hle h, hf a ha⟩),hL,he⟩

theorem derived_rank (hc : IsClosed S) (hr : CanRaise S j)
    (hb : ∀ K ∈ S, relationRank K ≤ j) :
    derivedSet S = {K | K ∈ S ∧ relationRank K < j} := by
  letI := membership_t2 (Gamma k)
  ext K
  constructor
  · intro h
    refine ⟨(isClosed_iff_derivedSet_subset S).mp hc h, ?_⟩
    by_contra! hle
    let A := {J : AddSubgroup (Gamma k) | K ≤ J ∧ relationRank J ≤ relationRank K} \ {K}
    have ha : A.Finite := (same_rank_finite K).diff
    have hu : Set.Ici K ∩ Aᶜ ∈ 𝓝 K :=
      inter_mem ((cone_open K).mem_nhds (by simp)) (ha.isClosed.isOpen_compl.mem_nhds (by simp [A]))
    obtain ⟨L,⟨⟨hl,hn⟩,hs⟩,hne⟩ := accPt_iff_nhds.mp (mem_derivedSet.mp h) _ hu
    exact hn ⟨⟨hl,(hb L hs).trans hle⟩,hne⟩
  · rintro ⟨hK,hlt⟩
    apply mem_derivedSet.mpr
    apply accPt_iff_nhds.mpr
    intro U hu
    obtain ⟨F,hF⟩ := membership_nhds hu
    obtain ⟨L,hL,hle,he,hf⟩ := hr K hK F
    exact ⟨L,⟨hF L (fun a ha => ⟨fun h => hle h, hf a ha⟩),hL⟩,fun e =>
      hlt.ne (e ▸ he)⟩

theorem exact_dense_Y (hj : j ≤ k-1) :
    closure {K | K ∈ familyY k j ∧ relationRank K = j} = familyY k j :=
  exact_dense (closed_Y k j) (fun _ h => extend_Y hj h)

theorem exact_dense_X (hj : j < k-1) :
    closure {K | K ∈ familyX k j ∧ relationRank K = j} = familyX k j :=
  exact_dense (closed_X k j) (fun _ h => extend_X hj h)

theorem derived_Y (hj : j+1 ≤ k-1) :
    derivedSet (familyY k (j+1)) = familyY k j := by
  rw [derived_rank (closed_Y k _) (j := j+1) (fun _ h => extend_Y hj h) (fun _ h => h.2)]
  ext K
  simp only [familyY, Set.mem_setOf_eq]
  exact ⟨fun h => ⟨h.1.1,Nat.le_of_lt_succ h.2⟩,fun h =>
    ⟨⟨h.1,Nat.le_succ_of_le h.2⟩,Nat.lt_succ_of_le h.2⟩⟩

theorem derived_X (hj : j+1 < k-1) :
    derivedSet (familyX k (j+1)) = familyX k j := by
  rw [derived_rank (closed_X k _) (j := j+1) (fun _ h => extend_X hj h) (fun _ h => h.2.2)]
  ext K
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,Nat.le_of_lt_succ h.2⟩,fun h =>
    ⟨⟨h.1,h.2.1,Nat.le_succ_of_le h.2.2⟩,Nat.lt_succ_of_le h.2.2⟩⟩

end CoveringTheory
