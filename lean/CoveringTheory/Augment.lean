import CoveringTheory.FullPatterns
namespace CoveringTheory
open Finset
variable {k : ℕ} {x : Bool} {j : ℕ} {K : AddSubgroup (Gamma k)}

def extraLine (a : Gamma k) : RowTests k × RowTests k := ({a},∅)

def augment (c : BranchCode k) (S N : RowTests k) : BranchCode k :=
  (c.1,c.2.1 ∪ S,c.2.2.1 ∪ N.image extraLine,c.2.2.2 ∪ N)

theorem negative_line (hs : Saturated K) {a : Gamma k} (ha : a ≠ 0) :
    rationalSpan (K : Set (Gamma k)) ⊓ rowSpace ({a} : RowTests k) =
      rowSpace (∅ : RowTests k) ↔ a ∉ K := by
  simp only [rowSpace,rationalSpan,coe_singleton,Set.image_singleton,coe_empty,Set.image_empty,
    Submodule.span_empty]
  constructor
  · intro he h
    have hm : ratRow a ∈ rationalSpan (K : Set (Gamma k)) ⊓ Submodule.span ℚ {ratRow a} :=
      ⟨Submodule.subset_span ⟨a,h,rfl⟩,Submodule.subset_span (Set.mem_singleton _)⟩
    rw [rationalSpan,he] at hm
    exact ha (ratRow_injective ((show ratRow a = 0 from hm).trans ratRow_zero.symm))
  · intro h
    exact (Submodule.disjoint_span_singleton_of_not_mem (fun hm => h (hs (mem_hull.mpr hm)))).eq_bot

theorem augment_X (A S N : RowTests k) (R : Meets k) (hn : 0 ∉ N) :
    K ∈ xBound (A ∪ S) (R ∪ N.image extraLine) j ↔
      K ∈ xBound A R j ∧ (∀ a ∈ S, a ∈ K) ∧ ∀ a ∈ N, a ∉ K := by
  simp only [xBound,Set.mem_setOf_eq,rowSpace_le_iff,Finset.forall_mem_union,Finset.forall_mem_image]
  constructor
  · rintro ⟨hK,⟨hA,hS⟩,hR,hN⟩
    exact ⟨⟨hK,hA,hR⟩,fun a ha => hK.1 (mem_hull.mpr (hS a ha)),
      fun a ha => (negative_line hK.1 (fun he => hn (he ▸ ha))).mp (hN ha)⟩
  · rintro ⟨⟨hK,hA,hR⟩,hS,hN⟩
    exact ⟨hK,⟨hA,fun a ha => Submodule.subset_span ⟨a,hS a ha,rfl⟩⟩,hR,
      fun a ha => (negative_line hK.1 (fun he => hn (he ▸ ha))).mpr (hN a ha)⟩

theorem augment_iff (c : BranchCode k) {P S : RowTests k} (hs : S ⊆ P) :
    0 ∉ P \ S ∧ K ∈ branchSet x j (augment c S (P \ S)) ↔
      K ∈ branchSet x j c ∧ matchesRows P S K := by
  by_cases hn : 0 ∈ P \ S
  · obtain ⟨hp,hs'⟩ := mem_sdiff.mp hn
    exact iff_of_false (fun h => h.1 hn) (fun h => hs' ((h.2 _ hp).mpr K.zero_mem))
  have he : matchesRows P S K ↔ (∀ a ∈ S, a ∈ K) ∧ ∀ a ∈ P \ S, a ∉ K := by
    constructor
    · exact fun h => ⟨fun a ha => (h a (hs ha)).mp ha,fun a ha hm =>
        (mem_sdiff.mp ha).2 ((h a (mem_sdiff.mp ha).1).mpr hm)⟩
    · exact fun h a ha => ⟨h.1 a,fun hm => by_contra fun ht => h.2 a (mem_sdiff.mpr ⟨ha,ht⟩) hm⟩
  rw [he,and_iff_right hn]
  cases x
  · simp only [branchSet,branchD,augment,exactBranch,Set.mem_setOf_eq,Bool.false_eq_true,
      if_false,yBound,Finset.forall_mem_union]
    tauto
  · simp only [branchSet,branchD,augment,exactBranch,Set.mem_setOf_eq,if_true,
      augment_X _ _ _ _ hn]
    tauto

end CoveringTheory
