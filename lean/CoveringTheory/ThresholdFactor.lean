import CoveringTheory.Threshold

/-! REV3 §4. Exact stopping factors and strict comparison with the linear
schedule. Strict Bernoulli at exponent q/s gives the comparison directly. -/

namespace CoveringTheory

variable {ε : ℝ} {s q : ℕ}

theorem threshold_denom_pos (he : 0 < ε) (hs : 1 ≤ s) :
    0 < (1 + ε) ^ (s : ℝ)⁻¹ - 1 :=
  sub_pos.mpr (Real.one_lt_rpow (lt_add_of_pos_right 1 he)
    (inv_pos.mpr (Nat.cast_pos.mpr hs)))

theorem threshold_pos (he : 0 < ε) (hs : 1 ≤ s) : 0 < threshold ε s :=
  div_pos (Real.sqrt_pos.mpr zero_lt_two) (threshold_denom_pos he hs)

theorem threshold_factor (he : 0 < ε) (hs : 1 ≤ s) :
    (1 + Real.sqrt 2 / threshold ε s) ^ s = 1 + ε := by
  rw [threshold, div_div_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne',
    add_sub_cancel, Real.rpow_inv_natCast_pow (by positivity) (by omega)]

theorem factor_le_of_threshold (he : 0 < ε) (hs : 1 ≤ s)
    {a : ℝ} (h : threshold ε s ≤ a) : (1 + Real.sqrt 2 / a) ^ s ≤ 1 + ε := by
  have hpos := threshold_pos he hs
  have ha := hpos.trans_le h
  exact (pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hpos h)) s).trans_eq
      (threshold_factor he hs)

theorem threshold_lt_linear (he : 0 < ε) (hs : 1 ≤ s) (hlt : s < q) :
    threshold ε s < linearThreshold q ε s := by
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 1 < (q : ℝ) / s := (one_lt_div hs').mpr (Nat.cast_lt.mpr hlt)
  have hq := threshold_denom_pos he (show 1 ≤ q by omega)
  have h := one_add_mul_self_lt_rpow_one_add (by linarith : (-1 : ℝ) ≤
    (1 + ε) ^ (q : ℝ)⁻¹ - 1) hq.ne' hp
  rw [add_sub_cancel, ← Real.rpow_mul (by positivity : 0 ≤ 1 + ε),
    show (q : ℝ)⁻¹ * ((q : ℝ) / s) = (s : ℝ)⁻¹ by
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hq'.ne', one_mul]] at h
  have hlt' : (q : ℝ) / s * ((1 + ε) ^ (q : ℝ)⁻¹ - 1) < (1 + ε) ^ (s : ℝ)⁻¹ - 1 :=
    lt_sub_iff_add_lt'.mpr h
  calc
    threshold ε s < Real.sqrt 2 / ((q : ℝ) / s * ((1+ε) ^ (q : ℝ)⁻¹ - 1)) :=
      div_lt_div_of_pos_left (Real.sqrt_pos.mpr zero_lt_two)
        (mul_pos (div_pos hq' hs') hq) hlt'
    _ = linearThreshold q ε s := by
      unfold linearThreshold threshold
      field_simp
      ring

theorem threshold_le_linear (he : 0 < ε) (hs : 1 ≤ s) (hle : s ≤ q) :
    threshold ε s ≤ linearThreshold q ε s := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_of_eq (mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega))).symm
  · exact (threshold_lt_linear he hs hlt).le

end CoveringTheory
