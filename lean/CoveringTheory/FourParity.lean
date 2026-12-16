import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int

/-! REV3 §5. The two residuals force an odd-length interval to have even
total coverage if all the local tests vanish. Coordinates are integers
throughout, so the tests also apply to pullbacks from any period quotient. -/
namespace CoveringTheory
open Finset

def fourH (n : ℕ) (x : ℤ → ℤ → ℤ) (t j : ℤ) :=
  x t j + x (t - (↑n + 1)) j + x t (j - 1) + x (t - ↑n) (j - 1) - 1

def fourG (n : ℕ) (x : ℤ → ℤ → ℤ) (t j : ℤ) :=
  x t j + x (t + (↑n + 1)) j + x t (j + 1) + x (t + ↑n) (j + 1) - 1

/-- Pointwise Laurent identity, with D = 2n+1. -/
theorem four_eliminate (n : ℕ) (x : ℤ → ℤ → ℤ) (t j : ℤ) :
    (x (t - 1 - (2*↑n+1)) j - x (t-1) j) - (x (t - (2*↑n+1)) j - x t j) =
      fourH n x t j + fourH n x (t - (↑n+1)) j -
      (fourG n x (t - (↑n+1)) (j-1) + fourG n x (t - (2*↑n+1)) (j-1)) := by
  simp only [fourH, fourG, sub_add_cancel,
    show t - (↑n+1) - (↑n+1) = t - 1 - (2*↑n+1) by omega,
    show t - (↑n+1) - ↑n = t - (2*↑n+1) by omega,
    show t - (↑n+1) + ↑n = t - 1 by omega,
    show t - (2*↑n+1) + (↑n+1) = t - ↑n by omega,
    show t - (2*↑n+1) + ↑n = t - (↑n+1) by omega]
  omega

/-- Vanishing inputs give the local horizontal period on one row. -/
theorem four_period (n : ℕ) (x : ℤ → ℤ → ℤ) (j : ℤ)
    (hx : ∀ t, 0 ≤ x t j ∧ x t j ≤ 1)
    (hh : ∀ t : ℤ, -↑n ≤ t → t ≤ 2*↑n+1 → fourH n x t j = 0)
    (hg : ∀ t : ℤ, -2*↑n ≤ t → t ≤ ↑n → fourG n x t (j-1) = 0)
    (t : ℕ) (ht : t ≤ 2*n+1) : x (↑t - (2*↑n+1)) j = x t j := by
  let d (i : ℤ) := x (i - (2*↑n+1)) j - x i j
  have hconst (i : ℕ) (hi : i ≤ 2*n+1) : d i = d 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      let z : ℤ := ↑(i+1 : ℕ)
      have he := four_eliminate n x z j
      rw [hh z (by omega) (by omega), hh (z-(↑n+1)) (by omega) (by omega),
        hg (z-(↑n+1)) (by omega) (by omega), hg (z-(2*↑n+1)) (by omega) (by omega),
        show z - 1 = (i : ℤ) by omega] at he
      have hprec := ih (by omega)
      change d z = d 0
      unfold d at hprec ⊢
      omega
  have hD := hconst (2*n+1) le_rfl
  have ht' := hconst t ht
  unfold d at hD ht'
  rw [show ((2*n+1 : ℕ) : ℤ) = 2*↑n+1 by omega, sub_self] at hD
  have := hx (0 - (2*↑n+1))
  have := hx (2*↑n+1)
  omega

/-- Sliding a full row sum by c positions needs only the local period
at the c wrapped positions. -/
theorem four_slide (n : ℕ) (f : ℤ → ℤ)
    (hp : ∀ t : ℕ, t ≤ 2*n+1 → f (↑t - (2*↑n+1)) = f t)
    (c : ℕ) (hc : c ≤ 2*n+1) :
    (∑ i ∈ range (2*n+1), f (↑i - ↑c)) = ∑ i ∈ range (2*n+1), f i := by
  induction c with
  | zero => simp
  | succ c ih =>
    refine Eq.trans ?_ (ih (by omega))
    rw [sum_range_succ', sum_range_succ (fun i : ℕ => f (↑i - ↑c))]
    congr 1
    · apply sum_congr rfl
      intro i _
      congr 1
      omega
    · have he := hp (2*n-c) (by omega)
      rw [show ((2*n-c : ℕ) : ℤ) - (2*↑n+1) = (↑(0 : ℕ) : ℤ) - ↑(c+1 : ℕ) by omega,
          show ((2*n-c : ℕ) : ℤ) = ((2*n : ℕ) : ℤ) - ↑c by omega] at he
      exact he

theorem four_witness (n : ℕ) (hn : 1 ≤ n) (x : ℤ → ℤ → ℤ)
    (hx : ∀ t j, 0 ≤ x t j ∧ x t j ≤ 1) :
    (∃ i ∈ range (3*n+2), fourH n x (↑i-↑n) 0 ≠ 0 ∨ fourH n x (↑i-↑n) (-1) ≠ 0) ∨
    (∃ i ∈ range (3*n+1), fourG n x (↑i-2*↑n) (-1) ≠ 0 ∨ fourG n x (↑i-2*↑n) (-2) ≠ 0) := by
  by_contra! h
  have hh (t : ℤ) (hl : -↑n ≤ t) (hr : t ≤ 2*↑n+1) :
      fourH n x t 0 = 0 ∧ fourH n x t (-1) = 0 := by
    have h' := h.1 (t+↑n).toNat (mem_range.mpr (by omega))
    rwa [show ((t+↑n).toNat : ℤ) - ↑n = t by omega] at h'
  have hg (t : ℤ) (hl : -2*↑n ≤ t) (hr : t ≤ ↑n) :
      fourG n x t (-1) = 0 ∧ fourG n x t (-2) = 0 := by
    have h' := h.2 (t+2*↑n).toNat (mem_range.mpr (by omega))
    rwa [show ((t+2*↑n).toNat : ℤ) - 2*↑n = t by omega] at h'
  have h0 := four_period n x 0 (fun t => hx t 0)
    (fun t l r => (hh t l r).1) (fun t l r => (hg t l r).1)
  have h1 := four_period n x (-1) (fun t => hx t (-1))
    (fun t l r => (hh t l r).2) (fun t l r => (hg t l r).2)
  have hall (i : ℕ) (hi : i ∈ range (2*n+1)) :
      x i 0 + x (↑i - ↑(n+1 : ℕ)) 0 + x i (-1) + x (↑i - ↑n) (-1) = 1 := by
    have hi' := mem_range.mp hi
    have h' := (hh i (by omega) (by omega)).1
    rw [Nat.cast_succ]
    exact sub_eq_zero.mp h'
  have he := sum_congr rfl hall
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at he
  rw [four_slide n (fun z => x z 0) h0 (n+1) (by omega),
      four_slide n (fun z => x z (-1)) h1 n (by omega)] at he
  omega

end CoveringTheory
