import CoveringTheory.ModelRank

/-! REV3 Appendix B.1. The topology induced by the product of membership
bits on the ambient group. The instance is local to this file. -/
namespace CoveringTheory
open Filter Topology
open scoped Classical

noncomputable def membershipIndicator {G : Type*} [AddCommGroup G] (K : AddSubgroup G) :
    G → Bool := fun x => decide (x ∈ K)

noncomputable def membershipTopology (G : Type*) [AddCommGroup G] :
    TopologicalSpace (AddSubgroup G) :=
  TopologicalSpace.induced (membershipIndicator (G := G)) inferInstance

attribute [local instance] membershipTopology

variable {G : Type*} [AddCommGroup G] {K J : AddSubgroup G} {U : Set (AddSubgroup G)}

theorem membership_bit {a : G} :
    membershipIndicator K a = membershipIndicator J a ↔ (a ∈ K ↔ a ∈ J) := by
  rw [Bool.eq_iff_iff]
  simp [membershipIndicator]

theorem membership_embedding (G : Type*) [AddCommGroup G] :
    IsEmbedding (membershipIndicator (G := G)) := by
  refine ⟨⟨rfl⟩, ?_⟩
  intro K J he
  ext a
  exact membership_bit.mp (congrFun he a)

theorem membership_t2 (G : Type*) [AddCommGroup G] : T2Space (AddSubgroup G) :=
  (membership_embedding G).t2Space

theorem membership_nhds (hu : U ∈ 𝓝 K) :
    ∃ F : Finset G, ∀ J : AddSubgroup G, (∀ a ∈ F, a ∈ K ↔ a ∈ J) → J ∈ U := by
  rw [(membership_embedding G).toIsInducing.nhds_eq_comap, mem_comap] at hu
  obtain ⟨T,ht,hs⟩ := hu
  rw [nhds_pi, mem_pi] at ht
  obtain ⟨I,hI,t,ht,hsub⟩ := ht
  refine ⟨hI.toFinset, ?_⟩
  intro J hJ
  apply hs
  apply hsub
  intro a ha
  rw [← membership_bit.mpr (hJ a (hI.mem_toFinset.mpr ha))]
  exact mem_of_mem_nhds (ht a)

theorem membership_nhds_of (F : Finset G)
    (h : ∀ J : AddSubgroup G, (∀ a ∈ F, a ∈ K ↔ a ∈ J) → J ∈ U) : U ∈ 𝓝 K := by
  let t := fun a => ({membershipIndicator K a} : Set Bool)
  rw [(membership_embedding G).toIsInducing.nhds_eq_comap, mem_comap]
  refine ⟨(F : Set G).pi t, ?_, ?_⟩
  · rw [nhds_pi, mem_pi]
    exact ⟨_,F.finite_toSet,t,fun a => (isOpen_discrete (t a)).mem_nhds rfl,Set.Subset.rfl⟩
  · intro J hJ
    exact h J (fun a ha => membership_bit.mp (Eq.symm (hJ a ha)))

theorem membership_clopen (a : G) : IsClopen {K : AddSubgroup G | a ∈ K} := by
  have he : {K : AddSubgroup G | a ∈ K} =
      (fun K : AddSubgroup G => membershipIndicator K a) ⁻¹' {true} := by
    ext K
    simp [membershipIndicator]
  rw [he]
  exact (isClopen_discrete _).preimage ((continuous_apply a).comp (membership_embedding G).continuous)

end CoveringTheory
