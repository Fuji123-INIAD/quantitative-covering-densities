import CoveringTheory.Relations
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int

namespace CoveringTheory
open Finset
open scoped Pointwise

variable {k : ℕ}

theorem root_step (a : Gamma k) (i j : Fin k) :
    l1Length (a + root i j) ≤ l1Length a + 2 := by
  let u (i l : Fin k) := if i = l then 1 else 0
  have h (l : Fin k) :
      ((a + root i j).val l).natAbs ≤ (a.val l).natAbs + u i l + u j l := by
    change (a.val l + (unitRow i l - unitRow j l)).natAbs ≤ _
    unfold unitRow u
    split_ifs <;> omega
  simpa [l1Length, sum_add_distrib, u, Nat.add_assoc] using sum_le_sum (s := univ) (fun l _ => h l)

theorem root_descent {a : Gamma k} (ha : a ≠ 0) :
    ∃ i j : Fin k, i ≠ j ∧ l1Length (a - root i j) + 2 = l1Length a := by
  have hz : ∑ i, a.val i = 0 := a.property
  have hi : ∃ i, 0 < a.val i := by
    by_contra! h
    apply ha
    exact Subtype.ext (funext fun i =>
      (sum_eq_zero_iff_of_nonpos (fun j _ => h j)).mp hz i (mem_univ _))
  have hj : ∃ j, a.val j < 0 := by
    by_contra! h
    apply ha
    exact Subtype.ext (funext fun i =>
      (sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp hz i (mem_univ _))
  obtain ⟨i, hi⟩ := hi
  obtain ⟨j, hj⟩ := hj
  have hn : i ≠ j := by rintro rfl; omega
  refine ⟨i,j,hn,?_⟩
  let u (i l : Fin k) := if i = l then 1 else 0
  have h (l : Fin k) :
      ((a - root i j).val l).natAbs + u i l + u j l = (a.val l).natAbs := by
    change (a.val l - (unitRow i l - unitRow j l)).natAbs + _ + _ = _
    by_cases hl : i = l
    · subst l
      simp [unitRow,u,hn.symm]
      omega
    by_cases hl' : j = l
    · subst l
      simp [unitRow,u,hn]
      omega
    simp [unitRow,u,hl,hl']
  simpa [l1Length, sum_add_distrib, u, Nat.add_assoc] using
    sum_congr (s₁ := univ) rfl (fun l _ => h l)

def marks (base : Fin k) : Finset (Gamma k) := univ.image (mark base)

/-- The diagonal difference allows padding; each other step is a directed root. -/
def words (base : Fin k) : ℕ → Finset (Gamma k)
  | 0 => {0}
  | t+1 => words base t + marks base - marks base

theorem mem_words (base : Fin k) (t : ℕ) (a : Gamma k) :
    a ∈ words base t ↔ a ∈ rootBall k t := by
  change _ ↔ l1Length a ≤ 2 * t
  induction t generalizing a with
  | zero =>
    rw [words, mem_singleton]
    constructor
    · rintro rfl
      simp [l1Length]
    · intro h
      by_contra ha
      obtain ⟨_,_,_,he⟩ := root_descent ha
      omega
  | succ t ih =>
    rw [words]
    constructor
    · intro h
      obtain ⟨_,hb,_,hj,rfl⟩ := mem_sub.mp h
      obtain ⟨b,hb',_,hi,rfl⟩ := mem_add.mp hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hj
      rw [add_sub_assoc, mark_sub_mark]
      have := root_step b i j
      have := (ih b).mp hb'
      omega
    · intro h
      have choose : ∃ i j : Fin k, l1Length (a - root i j) ≤ 2 * t := by
        by_cases ha : a = 0
        · refine ⟨base,base,?_⟩
          rw [← mark_sub_mark base, sub_self, ha, sub_self]
          simp [l1Length]
        obtain ⟨i,j,_,he⟩ := root_descent ha
        exact ⟨i,j,by omega⟩
      obtain ⟨i,j,he⟩ := choose
      have hm (l : Fin k) : mark base l ∈ marks base := mem_image_of_mem _ (mem_univ _)
      exact mem_sub.mpr ⟨_, mem_add.mpr ⟨_, (ih _).mpr he, _, hm i, rfl⟩, _, hm j,
        by rw [add_sub_assoc, mark_sub_mark, sub_add_cancel]⟩

/-- Distinct quotient elements are counted here, including for non-root-avoiding K. -/
noncomputable def layer (base : Fin k) (K : AddSubgroup (Gamma k)) (t : ℕ) :
    Finset (Gamma k ⧸ K) := by
  classical
  exact (words base t).image (QuotientAddGroup.mk' K)

noncomputable def volume (base : Fin k) (K : AddSubgroup (Gamma k)) (t : ℕ) :=
  (layer base K t).card

theorem mem_layer (base : Fin k) (K : AddSubgroup (Gamma k)) (t : ℕ) (q : Gamma k ⧸ K) :
    q ∈ layer base K t ↔ ∃ a ∈ rootBall k t, QuotientAddGroup.mk' K a = q := by
  classical
  simp only [layer, mem_image, mem_words]

end CoveringTheory
