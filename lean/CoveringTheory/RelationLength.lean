import CoveringTheory.RootGeometry
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The metric in §§1–2 is inherited from all k coordinates, including the base label. -/
namespace CoveringTheory

variable {k : ℕ}

noncomputable def rowLength (a : Gamma k) : ℝ := Real.sqrt (sqLength a : ℝ)

noncomputable def rowVec (a : Gamma k) : EuclideanSpace ℝ (Fin k) :=
  (WithLp.equiv 2 (Fin k → ℝ)).symm fun i => (a.val i : ℝ)

theorem rowVec_apply (a : Gamma k) (i : Fin k) : rowVec a i = (a.val i : ℝ) := rfl

theorem rowVec_add (a b : Gamma k) : rowVec (a + b) = rowVec a + rowVec b := by
  ext i
  change ((a.val i + b.val i : ℤ) : ℝ) = (a.val i : ℝ) + (b.val i : ℝ)
  exact Int.cast_add _ _

theorem rowLength_eq_norm (a : Gamma k) : rowLength a = ‖rowVec a‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [rowLength, sqLength, Int.cast_sum, Int.cast_pow, rowVec_apply,
    Real.norm_eq_abs, sq_abs]

theorem rowLength_add_le (a b : Gamma k) :
    rowLength (a + b) ≤ rowLength a + rowLength b := by
  simp only [rowLength_eq_norm, rowVec_add]
  exact norm_add_le _ _

theorem rowLength_zero : rowLength (0 : Gamma k) = 0 := by
  simp [rowLength, sqLength]

theorem rowLength_pos {a : Gamma k} (ha : a ≠ 0) : 0 < rowLength a := by
  rw [rowLength_eq_norm]
  apply norm_pos_iff.mpr
  intro h
  apply ha
  apply Subtype.ext
  funext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin k) => x i) h
  change (a.val i : ℝ) = 0 at hi
  exact Int.cast_eq_zero.mp hi

theorem rowLength_root {i j : Fin k} (h : i ≠ j) :
    rowLength (root i j) = Real.sqrt 2 := by
  simp [rowLength, root_sqLength h]

theorem rowLength_le {a : Gamma k} {n : ℕ} (h : a ∈ rootBall k n) :
    rowLength a ≤ (n : ℝ) * Real.sqrt 2 := by
  change l1Length a ≤ 2 * n at h
  induction n generalizing a with
  | zero =>
    have h0 : a = 0 := by
      by_contra ha
      obtain ⟨_, _, _, he⟩ := root_descent ha
      omega
    simp [h0, rowLength_zero]
  | succ n ih =>
    by_cases ha : a = 0
    · rw [ha, rowLength_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    obtain ⟨i, j, hn, he⟩ := root_descent ha
    calc
      rowLength a = rowLength ((a - root i j) + root i j) := by rw [sub_add_cancel]
      _ ≤ rowLength (a - root i j) + rowLength (root i j) := rowLength_add_le _ _
      _ ≤ (n : ℝ) * Real.sqrt 2 + Real.sqrt 2 :=
        add_le_add (ih (by omega)) (rowLength_root hn).le
      _ = ((n + 1 : ℕ) : ℝ) * Real.sqrt 2 := by rw [Nat.cast_succ, add_mul, one_mul]

theorem ball_length (t : ℕ) {a : Gamma k} (h : a ∈ rootBall k (2*t)) :
    rowLength a ≤ 2 * Real.sqrt 2 * (t : ℝ) := by
  refine (rowLength_le h).trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_comm (t : ℝ), ← mul_assoc]

end CoveringTheory
