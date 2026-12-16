import CoveringTheory.CodedSearch
import CoveringTheory.Branch
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Finset.Sort

/-! Executable rational row reduction for the finite branch predicates.
Each step removes the component in one pivot direction. The kernel is
the span of the rows already processed, including dependent and zero rows. -/
namespace CoveringTheory
open Finset
attribute [local instance] gammaEnc

variable {k : ℕ}

def ratRemove (p : Fin k → ℚ) : (Fin k → ℚ) →ₗ[ℚ] (Fin k → ℚ) where
  toFun x := x - ((x ⬝ᵥ p) / (p ⬝ᵥ p)) • p
  map_add' := by
    intro x y
    rw [add_dotProduct, add_div, add_smul]
    abel
  map_smul' := by
    intro a x
    rw [smul_dotProduct, smul_eq_mul, mul_div_assoc, mul_smul]
    simp only [RingHom.id_apply, smul_sub]

theorem ratRemove_self (p : Fin k → ℚ) : ratRemove p p = 0 := by
  change p - ((p ⬝ᵥ p) / (p ⬝ᵥ p)) • p = 0
  by_cases h : p = 0
  · simp [h]
  · rw [div_self (mt dotProduct_self_eq_zero.mp h), one_smul, sub_self]

theorem ratRemove_zero_iff (p x : Fin k → ℚ) :
    ratRemove p x = 0 ↔ ∃ c : ℚ, x = c • p := by
  constructor
  · intro h
    exact ⟨(x ⬝ᵥ p) / (p ⬝ᵥ p), sub_eq_zero.mp h⟩
  · rintro ⟨c,rfl⟩
    rw [map_smul, ratRemove_self, smul_zero]

def ratProject : List (Gamma k) → ((Fin k → ℚ) →ₗ[ℚ] (Fin k → ℚ))
  | [] => LinearMap.id
  | a :: L =>
    let Q := ratProject L
    (ratRemove (Q (ratRow a))).comp Q

theorem ratProject_zero_iff (L : List (Gamma k)) (x : Fin k → ℚ) :
    ratProject L x = 0 ↔ x ∈ rowSpace L.toFinset := by
  induction L generalizing x with
  | nil => simp [ratProject, rowSpace, rationalSpan]
  | cons a L ih =>
    rw [ratProject, LinearMap.comp_apply, ratRemove_zero_iff, List.toFinset_cons,
      rowSpace, rationalSpan, coe_insert, Set.image_insert_eq, Submodule.mem_span_insert]
    constructor
    · rintro ⟨c,hc⟩
      refine ⟨c,x - c • ratRow a,(ih _).mp ?_,by abel⟩
      rw [map_sub, map_smul, hc, sub_self]
    · rintro ⟨c,z,hz,rfl⟩
      exact ⟨c, by rw [map_add, map_smul, (ih _).mpr hz, add_zero]⟩

def ratRows {α : Type} [Encodable α] (P : Finset α) : List α :=
  letI : LinearOrder α := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  P.sort (· ≤ ·)

theorem ratRows_eq {α : Type} [Encodable α] [DecidableEq α] (P : Finset α) :
    (ratRows P).toFinset = P := by
  ext x
  rw [List.mem_toFinset]
  unfold ratRows
  exact Finset.mem_sort _

def ratMemDec (P : RowTests k) (a : Gamma k) : Decidable (ratRow a ∈ rowSpace P) :=
  decidable_of_iff (ratProject (ratRows P) (ratRow a) = 0)
    (by rw [ratProject_zero_iff, ratRows_eq])

def ratListDim : List (Gamma k) → ℕ
  | [] => 0
  | a :: L => if ratProject L (ratRow a) = 0 then ratListDim L else ratListDim L + 1

theorem ratListDim_eq (L : List (Gamma k)) :
    ratListDim L = Module.finrank ℚ (rowSpace L.toFinset) := by
  induction L with
  | nil =>
    have he : (([] : List (Gamma k)).toFinset : Set (Gamma k)) = ∅ := by ext x; simp
    rw [ratListDim, rowSpace, rationalSpan, he, Set.image_empty, Submodule.span_empty,
      finrank_bot]
  | cons a L ih =>
    rw [ratListDim, List.toFinset_cons, rowSpace, rationalSpan, coe_insert, Set.image_insert_eq]
    split
    · rename_i h
      rw [Submodule.span_insert_eq_span ((ratProject_zero_iff L _).mp h)]
      exact ih
    · rename_i h
      rw [Submodule.span_insert, sup_comm, ih]
      exact (rank_add_vector _ (mt (ratProject_zero_iff L _).mpr h)).symm

def rowDim (P : RowTests k) : ℕ := ratListDim (ratRows P)

theorem rowDim_eq (P : RowTests k) : rowDim P = Module.finrank ℚ (rowSpace P) := by
  rw [rowDim, ratListDim_eq, ratRows_eq]

end CoveringTheory
