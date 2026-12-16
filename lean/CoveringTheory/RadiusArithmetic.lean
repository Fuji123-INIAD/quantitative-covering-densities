import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! The ceiling and relative-error calculations for REV3, Theorem 2.3. -/
namespace CoveringTheory

noncomputable def elementarySteps (k : ℕ) (ε : ℝ) : ℕ :=
  ⌈((k - 1 : ℕ) : ℝ) * (1 + ε⁻¹)⌉₊

noncomputable def elementaryBound (k : ℕ) (ε : ℝ) : ℝ :=
  2 * Real.sqrt 2 * (elementarySteps k ε : ℝ)

theorem bound_nonneg (k : ℕ) (ε : ℝ) : 0 ≤ elementaryBound k ε :=
  mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg 2)) (Nat.cast_nonneg _)

theorem steps_gap (k : ℕ) (ε : ℝ) :
    ((k - 1 : ℕ) : ℝ) / ε ≤ (elementarySteps k ε : ℝ) - ((k - 1 : ℕ) : ℝ) := by
  rw [le_sub_iff_add_le, div_eq_mul_inv, add_comm]
  simpa only [elementarySteps, mul_add, mul_one] using
    Nat.le_ceil (((k - 1 : ℕ) : ℝ) * (1 + ε⁻¹))

theorem steps_gt {k : ℕ} {ε : ℝ} (hk : 2 ≤ k) (he : 0 < ε) :
    k - 1 < elementarySteps k ε := by
  have hm : 0 < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact Nat.cast_lt.mp (sub_pos.mp ((div_pos hm he).trans_le (steps_gap k ε)))

theorem steps_ratio {k : ℕ} {ε : ℝ} (hk : 2 ≤ k) (he : 0 < ε) :
    (elementarySteps k ε : ℝ) / ((elementarySteps k ε : ℝ) - ((k - 1 : ℕ) : ℝ)) ≤
      1 + ε := by
  apply (div_le_iff₀ (sub_pos.mpr (Nat.cast_lt.mpr (steps_gt hk he)))).mpr
  linarith only [(div_le_iff₀ he).mp (steps_gap k ε)]

/-- Transfer a common interval to a relative error, even when its numerator is zero. -/
theorem interval_compare {b u v : ℕ} {x y ε : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hl : (b : ℝ) / u ≤ y) (hr : x ≤ (b : ℝ) / v) (h : (u : ℝ) / v ≤ 1 + ε) :
    x ≤ (1 + ε) * y := by
  have hu' : 0 < (u : ℝ) := Nat.cast_pos.mpr hu
  have hv' : 0 < (v : ℝ) := Nat.cast_pos.mpr hv
  have hy : 0 ≤ y := (div_nonneg (Nat.cast_nonneg _) hu'.le).trans hl
  calc
    x ≤ (b : ℝ) / v := hr
    _ = (u : ℝ) / v * ((b : ℝ) / u) := by
      rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hu'.ne']
    _ ≤ (u : ℝ) / v * y := mul_le_mul_of_nonneg_left hl (div_pos hu' hv').le
    _ ≤ (1 + ε) * y := mul_le_mul_of_nonneg_right h hy

end CoveringTheory
