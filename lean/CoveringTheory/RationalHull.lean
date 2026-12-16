import CoveringTheory.Relations
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Order.Field.Rat

/-! Rational spans use all labelled coordinates, with the integer lattice
recovered by pulling the span back along its additive embedding. -/
namespace CoveringTheory

variable {k : ℕ}

def ratRow (a : Gamma k) : Fin k → ℚ := fun i => (a.val i : ℚ)

theorem ratRow_injective : Function.Injective (ratRow (k := k)) := by
  intro a b h
  apply Subtype.ext
  funext i
  have hi : (a.val i : ℚ) = (b.val i : ℚ) := congrFun h i
  exact_mod_cast hi

theorem ratRow_zero : ratRow (0 : Gamma k) = 0 := by
  ext i
  simp [ratRow]

theorem ratRow_add (a b : Gamma k) : ratRow (a+b) = ratRow a + ratRow b := by
  ext i
  simp [ratRow]

def ratRowHom (k : ℕ) : Gamma k →+ (Fin k → ℚ) where
  toFun := ratRow
  map_zero' := ratRow_zero
  map_add' := ratRow_add

def rationalSpan (S : Set (Gamma k)) : Submodule ℚ (Fin k → ℚ) :=
  Submodule.span ℚ (ratRow '' S)

def hull (S : Set (Gamma k)) : AddSubgroup (Gamma k) :=
  (rationalSpan S).toAddSubgroup.comap (ratRowHom k)

def Saturated (K : AddSubgroup (Gamma k)) : Prop :=
  hull (K : Set (Gamma k)) ≤ K

noncomputable def relationRank (K : AddSubgroup (Gamma k)) : ℕ :=
  Module.finrank ℚ (rationalSpan (K : Set (Gamma k)))

theorem mem_hull {a : Gamma k} {S : Set (Gamma k)} :
    a ∈ hull S ↔ ratRow a ∈ rationalSpan S := Iff.rfl

theorem subset_hull (S : Set (Gamma k)) : S ⊆ hull S :=
  fun a ha => mem_hull.mpr (Submodule.subset_span ⟨a,ha,rfl⟩)

theorem hull_mono {S T : Set (Gamma k)} (h : S ⊆ T) : hull S ≤ hull T := by
  intro a ha
  exact mem_hull.mpr (Submodule.span_mono (Set.image_mono h) (mem_hull.mp ha))

theorem hull_saturated (S : Set (Gamma k)) : Saturated (hull S) := by
  have h : rationalSpan (hull S : Set (Gamma k)) ≤ rationalSpan S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact mem_hull.mp ha
  intro a ha
  exact mem_hull.mpr (h (mem_hull.mp ha))

theorem hull_bot : hull ((⊥ : AddSubgroup (Gamma k)) : Set (Gamma k)) = ⊥ := by
  apply le_bot_iff.mp
  have h : rationalSpan ((⊥ : AddSubgroup (Gamma k)) : Set (Gamma k)) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    rw [show a = 0 from ha, ratRow_zero]
    exact Submodule.zero_mem _
  intro a ha
  have he : ratRow a = 0 := h (mem_hull.mp ha)
  exact ratRow_injective (he.trans ratRow_zero.symm)

theorem hull_empty : hull (∅ : Set (Gamma k)) = ⊥ :=
  le_bot_iff.mp ((hull_mono (Set.empty_subset _)).trans_eq hull_bot)

theorem saturated_bot : Saturated (⊥ : AddSubgroup (Gamma k)) := hull_bot.le

end CoveringTheory
