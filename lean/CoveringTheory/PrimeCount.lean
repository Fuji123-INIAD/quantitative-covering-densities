import CoveringTheory.PrimeMod

/-! REV3 §5.2. Count exceptional configurations and telescope the discrepancy
over n shifts. The two labels used in the lower bound may have the same image. -/
namespace CoveringTheory
open Finset

variable {Q : Type*} [AddCommGroup Q] {p : ℕ}

noncomputable def primeExcess (A : Fin p → Q) (x : Q → ℕ) (t : Q) : ℝ :=
  ((∑ i, x (t - A i) : ℕ) : ℝ) - 1

theorem primeExcess_nonneg {A : Fin p → Q} {x : Q → ℕ}
    (hc : ∀ t, 1 ≤ ∑ i, x (t - A i)) (t : Q) : 0 ≤ primeExcess A x t :=
  sub_nonneg.mpr (by exact_mod_cast hc t)

theorem prime_local_discrepancy [NeZero p] (hp : p.Prime) {A : Fin p → Q}
    (h0 : A 0 = 0) {x : Q → ℕ} (hb : ∀ t, x t ≤ 1)
    (hc : ∀ t, 1 ≤ ∑ i, x (t - A i)) (t : Q) :
    |(x t : ℝ) - x (t - p • A 1)| ≤
      ∑ w : Sym (Fin p) (p-1), primeExcess A x (t - primeOffset A w) := by
  by_cases h : ∀ w : Sym (Fin p) (p-1), ∑ i, x (t - primeOffset A w - A i) = 1
  · have he := primeShift_equal hp A x hb t h 0 1
    rw [h0, smul_zero, sub_zero] at he
    rw [he, sub_self, abs_zero]
    exact sum_nonneg fun _ _ => primeExcess_nonneg hc _
  push_neg at h
  obtain ⟨w,hw⟩ := h
  have he : 2 ≤ ∑ i, x (t - primeOffset A w - A i) := by
    have := hc (t - primeOffset A w)
    omega
  have hpw : 1 ≤ primeExcess A x (t - primeOffset A w) := by
    have h' : (2 : ℝ) ≤ ((∑ i, x (t - primeOffset A w - A i) : ℕ) : ℝ) := by exact_mod_cast he
    unfold primeExcess
    linarith
  have h1 (a : Q) : (x a : ℝ) ≤ 1 := by exact_mod_cast hb a
  have hd : |(x t : ℝ) - x (t - p • A 1)| ≤ 1 := by
    apply abs_sub_le_iff.mpr
    exact ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans (h1 _),
      (sub_le_self _ (Nat.cast_nonneg _)).trans (h1 _)⟩
  exact (hd.trans hpw).trans (single_le_sum
    (f := fun u => primeExcess A x (t - primeOffset A u))
    (fun _ _ => primeExcess_nonneg hc _) (mem_univ w))

theorem prime_pair_lower [NeZero p] (hp3 : 3 ≤ p) {A : Fin p → Q}
    (h0 : A 0 = 0) {x : Q → ℕ} (hb : ∀ t, x t ≤ 1)
    (hc : ∀ t, 1 ≤ ∑ i, x (t - A i)) (t : Q) :
    (x t : ℝ) + x (t - A 2) - 2 * primeExcess A x t ≤ |(x t : ℝ) - x (t - A 2)| := by
  have hd : (0 : Fin p) ≠ 2 := by
    intro h
    have hv : 0 = 2 % p := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt hp3] at hv
    omega
  have h := sum_le_sum_of_subset (f := fun i => x (t - A i))
    (subset_univ ({0, 2} : Finset (Fin p)))
  rw [sum_pair hd, h0, sub_zero] at h
  have h' := primeExcess_nonneg hc t
  by_cases ht : x t = 0
  · linarith only [h', show (x t : ℝ) = 0 by simp [ht],
      neg_le_abs ((x t : ℝ) - x (t - A 2))]
  by_cases ht' : x (t - A 2) = 0
  · linarith only [h', show (x (t - A 2) : ℝ) = 0 by simp [ht'],
      le_abs_self ((x t : ℝ) - x (t - A 2))]
  have he : (x t : ℝ) + x (t - A 2) ≤ ((∑ i, x (t - A i) : ℕ) : ℝ) := by exact_mod_cast h
  have h1 : x t = 1 := by have := hb t; omega
  have h2 : x (t - A 2) = 1 := by have := hb (t - A 2); omega
  unfold primeExcess
  rw [h1, h2] at he ⊢
  simp only [Nat.cast_one, sub_self, abs_zero] at he ⊢
  linarith

variable [Fintype Q]

theorem prime_telescope (f : Q → ℝ) (a : Q) (n : ℕ) :
    (∑ t, |f t - f (t - n • a)|) ≤ (n : ℝ) * ∑ t, |f t - f (t - a)| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (∑ t, |f (t - n • a) - f (t - n • a - a)|) =
        ∑ t, |f t - f (t - a)| :=
      Equiv.sum_comp (Equiv.subRight (n • a)) (fun t => |f t - f (t - a)|)
    simp only [succ_nsmul, sub_add_eq_sub_sub, Nat.cast_succ, add_mul, one_mul]
    refine (sum_le_sum (fun t _ => abs_sub_le (f t) (f (t - n • a))
      (f (t - n • a - a)))).trans ?_
    rw [sum_add_distrib, h]
    exact add_le_add ih le_rfl

theorem prime_global_discrepancy [NeZero p] (hp : p.Prime) {A : Fin p → Q}
    (h0 : A 0 = 0) {x : Q → ℕ} (hb : ∀ t, x t ≤ 1)
    (hc : ∀ t, 1 ≤ ∑ i, x (t - A i)) :
    (∑ t, |(x t : ℝ) - x (t - p • A 1)|) ≤
      (Nat.choose (2*p-2) (p-1) : ℝ) * ∑ t, primeExcess A x t := by
  have h (w : Sym (Fin p) (p-1)) :
      (∑ t, primeExcess A x (t - primeOffset A w)) = ∑ t, primeExcess A x t :=
    Equiv.sum_comp (Equiv.subRight (primeOffset A w)) (primeExcess A x)
  refine (sum_le_sum (s := univ) (fun t _ => prime_local_discrepancy hp h0 hb hc t)).trans ?_
  rw [sum_comm (s := univ) (t := univ)]
  simp only [h, sum_const, card_univ, nsmul_eq_mul, Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [show p + (p-1) - 1 = 2*p-2 by omega]

theorem prime_sum_excess (A : Fin p → Q) (x : Q → ℕ) :
    (∑ t, primeExcess A x t) = (p : ℝ) * (∑ t, (x t : ℝ)) - Fintype.card Q := by
  have he (i : Fin p) : (∑ t, (x (t - A i) : ℝ)) = ∑ t, (x t : ℝ) :=
    Equiv.sum_comp (Equiv.subRight (A i)) (fun t => (x t : ℝ))
  simp only [primeExcess, Nat.cast_sum, sum_sub_distrib]
  rw [sum_comm]
  simp [he]

theorem prime_count {p n : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p) (_hn : 1 ≤ n)
    {Q : Type*} [AddCommGroup Q] [Fintype Q] (A : Fin p → Q) (c : Finset Q)
    (h0 : A 0 = 0) (h2 : A 2 = (p*n) • A 1) (hc : ∀ t, ∃ i, t - A i ∈ c) :
    2 * (Fintype.card Q : ℝ) ≤ ((p : ℝ) * n * (Nat.choose (2*p-2) (p-1) : ℝ) + 2*p - 2) *
      (p * (c.card : ℝ) - Fintype.card Q) := by
  classical
  let x : Q → ℕ := fun t => if t ∈ c then 1 else 0
  have hb (t : Q) : x t ≤ 1 := by unfold x; split <;> decide
  have hv (t : Q) : 1 ≤ ∑ i, x (t - A i) := by
    obtain ⟨i,hi⟩ := hc t
    have hx : x (t - A i) = 1 := by simp [x, hi]
    exact hx.ge.trans (single_le_sum (f := fun j => x (t - A j))
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  have hcard : (∑ t, (x t : ℝ)) = (c.card : ℝ) := by
    rw [← Nat.cast_sum]
    simp [x]
  have hs : (∑ t, (x (t - A 2) : ℝ)) = ∑ t, (x t : ℝ) :=
    Equiv.sum_comp (Equiv.subRight (A 2)) (fun t => (x t : ℝ))
  have hl := sum_le_sum (s := univ) (fun t _ => prime_pair_lower hp3 h0 hb hv t)
  rw [sum_sub_distrib, sum_add_distrib, hs, ← mul_sum, h2, Nat.mul_comm p n, mul_smul] at hl
  have hu := prime_global_discrepancy hp h0 hb hv
  have h := hl.trans ((prime_telescope (fun t => (x t : ℝ)) (p • A 1) n).trans
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)))
  rw [prime_sum_excess, hcard] at h
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

end CoveringTheory
