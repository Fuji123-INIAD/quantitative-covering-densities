import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! REV3 §§1–2. Here `k` counts *all* coordinates, so the paper's subscript
on Γ is `k - 1`. Choosing a base label explicitly also allows relabelling. -/
namespace CoveringTheory

def zeroSum (k : ℕ) : AddSubgroup (Fin k → ℤ) where
  carrier := {a | ∑ i, a i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change ∑ i, (a i + b i) = 0
    rw [Finset.sum_add_distrib, show ∑ i, a i = 0 from ha, show ∑ i, b i = 0 from hb,
      add_zero]
  neg_mem' := by
    intro a ha
    change ∑ i, -(a i) = 0
    rw [Finset.sum_neg_distrib, show ∑ i, a i = 0 from ha, neg_zero]

abbrev Gamma (k : ℕ) := ↥(zeroSum k)

variable {k : ℕ}

def unitRow (i : Fin k) : Fin k → ℤ := fun l => if i = l then 1 else 0

theorem root_sum (i j : Fin k) : ∑ l, (unitRow i l - unitRow j l) = 0 := by
  rw [Finset.sum_sub_distrib]
  simp [unitRow]

/-- The diagonal is allowed here to include the base mark. -/
def root (i j : Fin k) : Gamma k := ⟨unitRow i - unitRow j, root_sum i j⟩

theorem root_reverse (i j : Fin k) : root j i = -root i j := by
  apply Subtype.ext
  change unitRow j - unitRow i = -(unitRow i - unitRow j)
  rw [neg_sub]

/-- Squared Euclidean length over the full row, before any real cast. -/
def sqLength (a : Gamma k) : ℤ := ∑ l, (a.val l) ^ 2

theorem root_sqLength {i j : Fin k} (h : i ≠ j) : sqLength (root i j) = 2 := by
  have point (l : Fin k) :
      (unitRow i l - unitRow j l) ^ 2 = unitRow i l + unitRow j l := by
    by_cases hi : i = l
    · subst l
      simp [unitRow, Ne.symm h]
    · by_cases hj : j = l <;> simp [unitRow, hi, hj]
  change ∑ l, (unitRow i l - unitRow j l) ^ 2 = 2
  simp only [point, Finset.sum_add_distrib]
  simp [unitRow]

def mark (base i : Fin k) : Gamma k := root i base

theorem mark_sub_mark (base i j : Fin k) :
    mark base i - mark base j = root i j := by
  apply Subtype.ext
  change (unitRow i - unitRow base) - (unitRow j - unitRow base) = unitRow i - unitRow j
  exact sub_sub_sub_cancel_right _ _ _

def RootAvoiding (K : AddSubgroup (Gamma k)) : Prop :=
  ∀ i j : Fin k, i ≠ j → root i j ∉ K

def quotientMark (K : AddSubgroup (Gamma k)) (base i : Fin k) : Gamma k ⧸ K :=
  (mark base i : Gamma k ⧸ K)

theorem quotientMark_eq_iff (K : AddSubgroup (Gamma k)) (base i j : Fin k) :
    quotientMark K base i = quotientMark K base j ↔ root i j ∈ K := by
  unfold quotientMark
  rw [eq_comm, QuotientAddGroup.eq, add_comm, ← sub_eq_add_neg, mark_sub_mark]

theorem quotientMark_injective_iff (K : AddSubgroup (Gamma k)) (base : Fin k) :
    Function.Injective (quotientMark K base) ↔ RootAvoiding K := by
  constructor
  · intro hinj i j hne hmem
    exact hne (hinj ((quotientMark_eq_iff K base i j).2 hmem))
  · intro hav i j heq
    by_contra hne
    exact hav i j hne ((quotientMark_eq_iff K base i j).1 heq)

def l1Length (a : Gamma k) : ℕ := ∑ l, (a.val l).natAbs

/-- The ℓ¹ description of P_t. Equality with the root word ball is a later step. -/
def rootBall (k t : ℕ) : Set (Gamma k) := {a | l1Length a ≤ 2 * t}

end CoveringTheory
