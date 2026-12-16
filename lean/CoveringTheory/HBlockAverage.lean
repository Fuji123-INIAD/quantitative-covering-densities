import CoveringTheory.Transport
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith

/-! Periodic averaging from a local block condition. A maximum of the
potential on eligible endpoints suffices, with no choice of a disjoint
periodic partition into blocks. -/
namespace CoveringTheory
open Finset

variable {Q : Type*} [AddCommGroup Q]

theorem hblock_representative [Fintype Q] (p : ℤ →+ Q) (hp : Function.Surjective p)
    (x : Q) : ∃ n : ℕ, p n = x := by
  obtain ⟨z,rfl⟩ := hp x
  have hn : (Fintype.card Q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  refine ⟨(z % Fintype.card Q).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg z hn), Int.emod_def, map_sub,
    ← nsmul_eq_mul, map_nsmul, card_nsmul_eq_zero, sub_zero]

theorem hblock_shift (p : ℤ →+ Q) (g : Q → ℝ) (x : Q) (m : ℕ) :
    (∑ j ∈ range m, g (x+p 1+p j)) - (∑ j ∈ range m, g (x+p j)) =
      g (x+p m) - g x := by
  let f := fun j : ℕ => g (x+p j)
  have h := (sum_range_succ' f m).symm.trans (sum_range_succ f m)
  have he (j : ℕ) : f (j+1) = g (x+p 1+p j) := by
    unfold f
    rw [Nat.cast_add, Nat.cast_one, map_add, add_comm (p _), add_assoc]
  have h0 : f 0 = g x := by simp [f]
  simp only [he, h0] at h
  change _ - (∑ j ∈ range m, f j) = f m - g x
  linarith only [h]

theorem hblock_potential [Fintype Q] (p : ℤ →+ Q) (hp : Function.Surjective p) (g : Q → ℝ) :
    ∃ V : Q → ℝ, ∀ x, V (x+p 1) - V x = (∑ y, g y) - Fintype.card Q * g x := by
  choose r hr using hblock_representative p hp
  refine ⟨fun x => ∑ y, ∑ j ∈ range (r y), g (x+p j), ?_⟩
  intro x
  rw [← sum_sub_distrib]
  simp only [hblock_shift, hr, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [show (∑ y, g (x+y)) = ∑ y, g y from Equiv.sum_comp (Equiv.addLeft x) g]

theorem hblock_telescope (f : ℤ → ℝ) {u v : ℤ} (huv : u ≤ v) :
    (∑ i ∈ Ico u v, (f (i+1) - f i)) = f v - f u := by
  refine Int.le_induction (P := fun j => (∑ i ∈ Ico u j, (f (i+1) - f i)) = f j - f u)
    (by simp) ?_ v huv
  intro j hj h
  have hs : Ico u (j+1) = insert j (Ico u j) := by
    ext i
    simp only [mem_Ico, mem_insert]
    omega
  rw [hs, sum_insert (by simp), h, sub_add_sub_cancel]

theorem hblock_average {Q : Type*} [AddCommGroup Q] [Fintype Q] (p : ℤ →+ Q)
    (hp : Function.Surjective p) (b : Q → ℕ) (g : Q → ℝ) (hb : ∃ x, 0 < b x)
    (h : ∀ v : ℤ, 0 < b (p v) → ∃ u : ℤ, u < v ∧ 0 < b (p u) ∧
      0 ≤ ∑ i ∈ Ico u v, g (p i)) : 0 ≤ ∑ x, g x := by
  obtain ⟨V,hV⟩ := hblock_potential p hp g
  let E := univ.filter (fun x => 0 < b x)
  have he : E.Nonempty := by
    obtain ⟨x,hx⟩ := hb
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨y,hy,hmax⟩ := exists_max_image E V he
  obtain ⟨v,rfl⟩ := hp y
  obtain ⟨u,huv,hu,hs⟩ := h v (mem_filter.mp hy).2
  have hdiff : 0 ≤ V (p v) - V (p u) :=
    sub_nonneg.mpr (hmax _ (mem_filter.mpr ⟨mem_univ _,hu⟩))
  rw [← hblock_telescope (fun i => V (p i)) huv.le] at hdiff
  simp only [map_add, hV, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hdiff
  have hpos : (0 : ℝ) < (Ico u v).card := Nat.cast_pos.mpr (card_pos.mpr (nonempty_Ico.mpr huv))
  exact nonneg_of_mul_nonneg_right
    ((mul_nonneg (Nat.cast_nonneg _) hs).trans (sub_nonneg.mp hdiff)) hpos

end CoveringTheory
