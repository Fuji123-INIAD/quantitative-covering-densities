import CoveringTheory.WeightedCore

namespace CoveringTheory
open Finset
variable {I G : Type*} [Fintype I] [DecidableEq I] [DecidableEq G]

def typedPairs (A : I → Finset G) : Finset (I × G) :=
  univ.biUnion fun i => (A i).image (Prod.mk i)

def byType (C : Finset (I × G)) (i : I) : Finset G :=
  (C.filter fun p => p.1 = i).image Prod.snd

theorem typedPairs_mem (A : I → Finset G) (i : I) (a : G) :
    (i,a) ∈ typedPairs A ↔ a ∈ A i := by
  simp [typedPairs]

omit [Fintype I] in
theorem byType_mem (C : Finset (I × G)) (i : I) (a : G) :
    a ∈ byType C i ↔ (i,a) ∈ C := by
  rw [byType,mem_image]
  constructor
  · rintro ⟨⟨l,b⟩,h,he⟩
    obtain ⟨hC,hl⟩ := mem_filter.mp h
    change l = i at hl
    change b = a at he
    subst l b
    exact hC
  · exact fun h => ⟨(i,a),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem typed_equiv_pairs :
    Function.LeftInverse (byType (I := I) (G := G)) typedPairs ∧
    Function.RightInverse (byType (I := I) (G := G)) typedPairs := by
  constructor
  · intro A
    funext i
    ext a
    rw [byType_mem,typedPairs_mem]
  · intro C
    ext ⟨i,a⟩
    rw [typedPairs_mem,byType_mem]

theorem typed_pair_cost (w : I → ℝ) (A : I → Finset G) :
    (∑ p ∈ typedPairs A, w p.1) = weightCost w A := by
  unfold typedPairs
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro i _
    rw [sum_image (by intro a _ b _ h; exact congrArg Prod.snd h)]
    simp [mul_comm]
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    obtain ⟨q,_,he⟩ := mem_image.mp hb
    exact hij (congrArg Prod.fst he.symm)

theorem typed_pair_cover [AddCommGroup G] (F : Finset G) (S A : I → Finset G) :
    typedCover F S A ↔ ∀ f ∈ F, ∃ p ∈ typedPairs A, f - p.2 ∈ S p.1 := by
  constructor
  · intro h f hf
    obtain ⟨i,s,hs,ha⟩ := h f hf
    exact ⟨(i,f-s),(typedPairs_mem _ _ _).mpr ha,by simpa using hs⟩
  · intro h f hf
    obtain ⟨⟨i,a⟩,ha,hs⟩ := h f hf
    exact ⟨i,f-a,hs,by simpa using (typedPairs_mem _ _ _).mp ha⟩

end CoveringTheory
