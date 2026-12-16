import CoveringTheory.Multiplicity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Weighted deletion for downsets in finite-coordinate natural vectors.
Each direction acts separately. No group or quotient data enter the argument. -/

namespace CoveringTheory
open Finset

variable {I : Type*} [Fintype I]

/-- One unit is reserved for each active direction. -/
theorem sent_weight (u : I → ℕ) :
    (∑ i, if 0 < u i then u i - 1 else 0) + (supp u).card = degree u := by
  rw [supp, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> omega

omit [Fintype I] in
/-- Deleting one copy from a positive coordinate has an explicit inverse. -/
theorem delete_restore [DecidableEq I] (u : I → ℕ) (i : I) (hi : 0 < u i) :
    (u - atom i) + atom i = u := by
  funext j
  by_cases h : j = i
  · subst j
    simp [atom, Nat.sub_add_cancel hi]
  · simp [atom, h]

theorem delete_degree [DecidableEq I] (u : I → ℕ) (i : I) (hi : 0 < u i) :
    degree (u - atom i) + 1 = degree u := by
  rw [← degree_atom i, ← degree_add, delete_restore u i hi]

/-- For a fixed direction i, the image of the deletion map is a subset of the
smaller cut, and every image vector w receives exactly w i along that direction. -/
theorem received_direction (P : (I → ℕ) → Prop) (t : ℕ)
    (hd : ∀ u v, P u → v ≤ u → P v) (i : I) :
    (∑ u ∈ cut P t, if 0 < u i then u i - 1 else 0) ≤
      ∑ w ∈ cut P (t - 1), w i := by
  classical
  let senders := (cut P t).filter (fun u => 0 < u i)
  let del := fun u : I → ℕ => u - atom i
  have inj : Set.InjOn del ↑senders := by
    intro u hu v hv h
    exact (delete_restore u i (mem_filter.mp hu).2).symm.trans
      ((congrArg (fun w => w + atom i) h).trans (delete_restore v i (mem_filter.mp hv).2))
  have sub : senders.image del ⊆ cut P (t - 1) := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
    obtain ⟨hu, hi⟩ := mem_filter.mp hu
    obtain ⟨hp, ht⟩ := mem_cut.mp hu
    refine mem_cut.mpr ⟨hd u _ hp (fun j => Nat.sub_le _ _), ?_⟩
    have h := delete_degree u i hi
    unfold del
    omega
  rw [← sum_filter]
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  rw [sum_image inj]
  simp [senders, del, atom]

theorem degree_mass_le (P : (I → ℕ) → Prop) (t : ℕ)
    (hd : ∀ u v, P u → v ≤ u → P v) :
    (∑ u ∈ cut P t, degree u) ≤
      (∑ w ∈ cut P (t - 1), degree w) + ∑ u ∈ cut P t, (supp u).card := by
  calc
    _ = (∑ u ∈ cut P t, ∑ i, if 0 < u i then u i - 1 else 0) +
        ∑ u ∈ cut P t, (supp u).card := by
          rw [← sum_add_distrib]
          exact sum_congr rfl (fun u _ => (sent_weight u).symm)
    _ ≤ _ := by
      apply Nat.add_le_add_right
      rw [sum_comm]
      unfold degree
      rw [sum_comm (s := cut P (t - 1))]
      exact sum_le_sum fun i _ => received_direction P t hd i

/-- The zero vector costs no support, leaving the extra m on the left. -/
theorem support_mass_le (P : (I → ℕ) → Prop) (m t : ℕ)
    (hz : P 0) (hs : ∀ u, P u → (supp u).card ≤ m) :
    (∑ u ∈ cut P t, (supp u).card) + m ≤ m * (cut P t).card := by
  classical
  have hz' : (0 : I → ℕ) ∈ cut P t := mem_cut.mpr ⟨hz, by simp [degree]⟩
  have h (u : I → ℕ) (hu : u ∈ cut P t) :
      (supp u).card + (if u = 0 then m else 0) ≤ m := by
    by_cases he : u = 0
    · simp [he, supp]
    · simpa [he] using hs u (mem_cut.mp hu).1
  simpa [sum_add_distrib, hz', Nat.mul_comm] using sum_le_sum h

theorem cut_mono (P : (I → ℕ) → Prop) {r t : ℕ} (h : r ≤ t) : cut P r ⊆ cut P t := by
  intro u hu
  obtain ⟨hp, hr⟩ := mem_cut.mp hu
  exact mem_cut.mpr ⟨hp, hr.trans h⟩

/-- Exact layer identity, with all arithmetic in additive form. -/
theorem cut_mass (P : (I → ℕ) → Prop) (t : ℕ) :
    (∑ u ∈ cut P t, degree u) + t * (cut P (t - 1)).card =
      (∑ u ∈ cut P (t - 1), degree u) + t * (cut P t).card := by
  classical
  have sub := cut_mono P (Nat.sub_le t 1)
  have h (u : I → ℕ) (hu : u ∈ cut P t \ cut P (t - 1)) : degree u = t := by
    obtain ⟨hu, hn⟩ := mem_sdiff.mp hu
    obtain ⟨hp, hd⟩ := mem_cut.mp hu
    have hn' : ¬degree u ≤ t - 1 := fun h => hn (mem_cut.mpr ⟨hp,h⟩)
    omega
  have he : (∑ u ∈ cut P t \ cut P (t - 1), degree u) =
      t * (cut P t \ cut P (t - 1)).card := by
    rw [sum_congr rfl h, sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
  rw [← sum_sdiff sub, he, ← card_sdiff_add_card_eq_card sub, Nat.mul_add]
  omega

theorem downset_growth (P : (I → ℕ) → Prop) (m t : ℕ) (_ht : 1 ≤ t) (hz : P 0)
    (hd : ∀ u v, P u → v ≤ u → P v) (hs : ∀ u, P u → (supp u).card ≤ m) :
    t * (cut P t).card + m ≤ t * (cut P (t - 1)).card + m * (cut P t).card := by
  have := degree_mass_le P t hd
  have := support_mass_le P m t hz hs
  have := cut_mass P t
  omega

end CoveringTheory
