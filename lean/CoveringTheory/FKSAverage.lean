import CoveringTheory.TripleInput

namespace CoveringTheory
open Finset

variable {Q : Type*} [AddCommGroup Q] [Fintype Q]

theorem fks_round (w : Q → ℤ) (c : Q) (L : ℕ) (hr : L % 3 = 2)
    (h : ∀ x, (L:ℤ) ≤ 2*w x + w (x-c)) :
    (ceilDiv3 L:ℤ) * Fintype.card Q ≤ ∑ x, w x := by
  let m : ℤ := ceilDiv3 L
  have hm : 3*m = L+1 := by unfold m ceilDiv3; omega
  let u := fun x => max (w x - m) 0
  have he (x : Q) : m + u x ≤ w x + u (x-c) := by
    have := h x
    unfold u
    omega
  have hh := sum_le_sum (s := univ) (fun x _ => he x)
  have hc : (∑ x, u (x-c)) = ∑ x, u x := Equiv.sum_comp (Equiv.subRight c) u
  rw [sum_add_distrib,sum_add_distrib,hc,sum_const,card_univ,nsmul_eq_mul,mul_comm] at hh
  exact le_of_add_le_add_right hh

theorem fks_sum (p : ℤ →+ Q) (x : Q → ℤ) (L : ℕ) :
    (∑ t, ∑ i ∈ range L, x (t - p i)) = L * ∑ t, x t := by
  have h (i : ℕ) : (∑ t, x (t - p i)) = ∑ t, x t := Equiv.sum_comp (Equiv.subRight (p i)) x
  rw [sum_comm]
  simp [h]

theorem fks_average (p : ℤ →+ Q) (C : Finset Q) {a b : ℕ} (hr : (2*a+b)%3 = 2)
    (hc : QuotCover p (tripleSet a b) C)
    (hlocal : ∀ x : ℕ → ℤ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      (∀ i, 1 ≤ x i + x (i+a) + x (i+(a+b))) →
      ((2*a+b : ℕ) : ℤ) ≤ 2 * (∑ i ∈ range (2*a+b), x i) +
        ∑ i ∈ range (2*a+b), x (i+(a+b))) :
    (ceilDiv3 (2*a+b) : ℤ) * Fintype.card Q ≤ ((2*a+b:ℕ):ℤ) * C.card := by
  classical
  let x := fun t => if t ∈ C then (1:ℤ) else 0
  let w := fun t => ∑ i ∈ range (2*a+b), x (t - p i)
  have hx (t) : 0 ≤ x t ∧ x t ≤ 1 := by unfold x; split <;> simp
  have hsum : (∑ t, x t) = C.card := by
    unfold x
    simp
  rw [← hsum,← fks_sum p x]
  apply fks_round w (p ((a+b:ℕ):ℤ)) _ hr
  intro t
  have he (i j : ℕ) : t - p ((i+j:ℕ):ℤ) = t - p i - p j := by
    rw [Nat.cast_add,map_add,sub_add_eq_sub_sub]
  have hcov (i : ℕ) : 1 ≤ x (t - p i) + x (t - p ((i+a:ℕ):ℤ)) +
      x (t - p ((i+(a+b):ℕ):ℤ)) := by
    rw [he,he,Nat.cast_add]
    obtain ⟨s,hs,ht⟩ := hc (t - p i)
    simp only [tripleSet,mem_insert,mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · rw [map_zero,sub_zero] at ht
      unfold x
      rw [if_pos ht]
      split_ifs <;> omega
    · unfold x
      rw [if_pos ht]
      split_ifs <;> omega
    · unfold x
      rw [if_pos ht]
      split_ifs <;> omega
  have h := hlocal (fun i => x (t - p i)) (fun i => hx _) hcov
  have hh (i : ℕ) : t - p ((i+(a+b):ℕ):ℤ) = t - p ((a+b:ℕ):ℤ) - p i := by
    rw [he,sub_right_comm]
  simpa only [w,hh] using h

end CoveringTheory
