import CoveringTheory.FullPatterns
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-! The bounded-rank enumeration on the saturated side. Enumerate just
the cardinalities from zero to j and test independence over ℚ. Different
bases for the same saturated subgroup give a single positive pattern. -/
namespace CoveringTheory
open Finset
attribute [local instance] presentMem presentRoots

variable {k : ℕ}

theorem ratRow_range (S : RowTests k) :
    Set.range (fun a : S => ratRow a.val) = ratRow '' (S : Set (Gamma k)) := by
  ext x
  exact ⟨by rintro ⟨a,rfl⟩; exact ⟨a.val,a.property,rfl⟩,
    by rintro ⟨a,ha,rfl⟩; exact ⟨⟨a,ha⟩,rfl⟩⟩

theorem rowDim_card_iff (S : RowTests k) :
    rowDim S = S.card ↔ LinearIndependent ℚ (fun a : S => ratRow a.val) := by
  rw [rowDim_eq, linearIndependent_iff_card_eq_finrank_span, ratRow_range, Fintype.card_coe]
  exact eq_comm

theorem independent_rows (S : RowTests k) :
    ∃ T ⊆ S, rowDim T = T.card ∧ rowSpace T = rowSpace S := by
  let v := fun a : S => ratRow a.val
  obtain ⟨ι,f,hf,hspan,hi⟩ := exists_linearIndependent' ℚ v
  letI : Fintype ι := Fintype.ofInjective f hf
  let g := fun i => (f i).val
  let T := univ.image g
  have hT : T ⊆ S := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact (f i).property
  have hr : ratRow '' (T : Set (Gamma k)) = Set.range (v ∘ f) := by
    rw [show T = univ.image g from rfl, coe_image, coe_univ, Set.image_univ]
    ext x
    exact ⟨by rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨i,rfl⟩,
      by rintro ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,rfl⟩⟩
  have hspace : rowSpace T = rowSpace S := by
    rw [rowSpace, rowSpace, rationalSpan, rationalSpan, hr, ← ratRow_range S]
    exact hspan
  refine ⟨T,hT,?_,hspace⟩
  have hinj : Function.Injective g := Subtype.val_injective.comp hf
  rw [rowDim_eq, rowSpace, rationalSpan, hr, show T = univ.image g from rfl,
    card_image_of_injective _ hinj, card_univ]
  exact (linearIndependent_iff_card_eq_finrank_span.mp hi).symm

def independentSeeds (j : ℕ) (P : RowTests k) : Finset (RowTests k) :=
  ((range (j+1)).biUnion fun i => powersetCard i P).filter fun T =>
    rowDim T = T.card ∧ RootAvoiding (presented true T)

theorem mem_independentSeeds {j : ℕ} {P T : RowTests k} :
    T ∈ independentSeeds j P ↔ T ⊆ P ∧ T.card ≤ j ∧
      LinearIndependent ℚ (fun a : T => ratRow a.val) ∧ RootAvoiding (presented true T) := by
  rw [independentSeeds, mem_filter, rowDim_card_iff]
  constructor
  · rintro ⟨ht,hi⟩
    obtain ⟨i,hj,hp⟩ := mem_biUnion.mp ht
    obtain ⟨hsub,rfl⟩ := mem_powersetCard.mp hp
    exact ⟨hsub,Nat.lt_succ_iff.mp (mem_range.mp hj),hi⟩
  · rintro ⟨hp,hj,hi⟩
    exact ⟨mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_iff.mpr hj),
      mem_powersetCard.mpr ⟨hp,rfl⟩⟩,hi⟩

def independentPatterns (j : ℕ) (P : RowTests k) : Finset (RowTests k) :=
  (independentSeeds j P).image fun T => P.filter (· ∈ presented true T)

theorem independentPatterns_eq (j : ℕ) (P : RowTests k) :
    independentPatterns j P = fullPatterns true j P := by
  ext S
  rw [independentPatterns, mem_image]
  constructor
  · rintro ⟨T,hT,rfl⟩
    obtain ⟨_,hj,hi,hr⟩ := mem_independentSeeds.mp hT
    have hd : relationRank (presented true T) ≤ j := by
      rw [presented_rank, ← rowDim_eq, (rowDim_card_iff T).mpr hi]
      exact hj
    apply full_complete (filter_subset _ _) (ambient_iff.mpr ⟨presented_sat true T,hr,hd⟩)
    exact fun a ha => by simp [ha]
  · intro hS
    obtain ⟨hs,hk,hm⟩ := full_sound hS
    obtain ⟨T,ht,hi,he⟩ := independent_rows S
    have he' : presented true T = presented true S := by
      ext a
      change ratRow a ∈ rowSpace T ↔ ratRow a ∈ rowSpace S
      rw [he]
    obtain ⟨_,hr,hd⟩ := ambient_iff.mp hk
    have hj : T.card ≤ j := by
      rw [← hi, rowDim_eq, he, ← presented_rank true]
      exact hd
    refine ⟨T,mem_independentSeeds.mpr ⟨ht.trans hs,hj,(rowDim_card_iff T).mp hi,
      by rwa [he']⟩,?_⟩
    ext a
    rw [mem_filter,he']
    exact ⟨fun h => (hm a h.1).mpr h.2,fun h => ⟨hs h,(hm a (hs h)).mp h⟩⟩

theorem independentPatterns_zero (j : ℕ) (P : RowTests k) :
    P.filter (· = 0) ∈ independentPatterns j P := by
  have hz : presented true (∅ : RowTests k) = ⊥ := by
    change hull ((∅ : RowTests k) : Set (Gamma k)) = ⊥
    rw [coe_empty, hull_empty]
  apply mem_image.mpr
  refine ⟨∅,mem_independentSeeds.mpr ⟨empty_subset _,by simp,?_,by rw [hz]; exact bot_avoiding _⟩,?_⟩
  · rw [← rowDim_card_iff, rowDim_eq, rowSpace, rationalSpan, coe_empty, Set.image_empty,
      Submodule.span_empty, finrank_bot, card_empty]
  · ext a
    rw [mem_filter,mem_filter,hz,AddSubgroup.mem_bot]

def enumeratePatterns (x : Bool) (j : ℕ) (P : RowTests k) :=
  if x then independentPatterns j P else fullPatterns false j P

theorem enumeratePatterns_eq (x : Bool) (j : ℕ) (P : RowTests k) :
    enumeratePatterns x j P = fullPatterns x j P := by
  cases x
  · rfl
  · exact independentPatterns_eq _ _

end CoveringTheory
