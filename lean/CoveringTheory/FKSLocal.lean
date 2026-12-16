import CoveringTheory.TripleInput

/-! Local inequality for the lower bound in the three-mark formula
(Frankl–Kupavskii–Sagdeev, Proposition 4). The two shifted intervals
may overlap. They charge different products in the pointwise surplus. -/
namespace CoveringTheory
open Finset

theorem fks_partial {p n L : ℕ} (h : p+n ≤ L) (f : ℕ → ℤ) (hn : ∀ i, 0 ≤ f i) :
    (∑ i ∈ range n, f (i+p)) ≤ ∑ i ∈ range L, f i := by
  calc
    _ = ∑ i ∈ range n, f (p+i) := sum_congr rfl fun i _ => by rw [Nat.add_comm]
    _ ≤ ∑ i ∈ range (p+n), f i := by
      rw [sum_range_add]
      exact le_add_of_nonneg_left (sum_nonneg fun i _ => hn i)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => hn i)

theorem fks_shift (x : ℕ → ℤ) (a L : ℕ) :
    (∑ i ∈ range a, (x (i+L) - x i)) =
      (∑ i ∈ range L, x (i+a)) - ∑ i ∈ range L, x i := by
  have h := sum_range_add x a L
  rw [Nat.add_comm a L, sum_range_add] at h
  rw [sum_sub_distrib]
  simp only [Nat.add_comm L, Nat.add_comm a] at h
  linarith

theorem fks_local (a b : ℕ) (x : ℕ → ℤ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hc : ∀ i, 1 ≤ x i + x (i+a) + x (i+(a+b))) :
    (2*a+b : ℕ) ≤ (2:ℤ) * (∑ i ∈ range (2*a+b), x i) +
      ∑ i ∈ range (2*a+b), x (i+(a+b)) := by
  let L := 2*a+b
  let d := a+b
  let f (i : ℕ) := x i * x (i+d)
  let g (i : ℕ) := x i * x (i+a)
  have bits (i : ℕ) : x i = 0 ∨ x i = 1 := by have := hx i; omega
  have hsur (i : ℕ) : f i + g i ≤ x i + x (i+a) + x (i+d) - 1 := by
    have h : 1 ≤ x i + x (i+a) + x (i+d) := hc i
    unfold f g
    rcases bits i with hz | hz <;> rw [hz] <;> simp only [zero_mul, one_mul] <;> omega
  have hdiff (i : ℕ) : x (i+L) - x i ≤ f (i+a) + g (i+d) := by
    have h : 1 ≤ x i + x (i+a) + x (i+d) := hc i
    unfold f g
    rw [show i+a+d = i+L by unfold L d; omega, show i+d+a = i+L by unfold L d; omega]
    have := (hx i).1
    rcases bits (i+L) with hz | hz <;> rw [hz] <;> simp only [mul_zero, mul_one] <;> omega
  have hsum : (∑ i ∈ range a, (x (i+L) - x i)) ≤
      ∑ i ∈ range L, (x i + x (i+a) + x (i+d) - 1) := by
    refine (sum_le_sum (fun i _ => hdiff i)).trans ?_
    refine le_trans ?_ (sum_le_sum (fun i _ => hsur i))
    rw [sum_add_distrib, sum_add_distrib]
    exact add_le_add
      (fks_partial (by unfold L; omega) f (fun i => mul_nonneg (hx i).1 (hx _).1))
      (fks_partial (by unfold L d; omega) g (fun i => mul_nonneg (hx i).1 (hx _).1))
  rw [fks_shift, sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_const,
    card_range, nsmul_eq_mul, mul_one] at hsum
  change (L : ℤ) ≤ 2 * (∑ i ∈ range L, x i) + ∑ i ∈ range L, x (i+d)
  linarith only [hsum]

end CoveringTheory
