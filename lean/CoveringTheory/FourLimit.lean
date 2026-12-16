import CoveringTheory.ElementaryRadius

/-! The analytic step in REV3 Theorem 5.1, starting from the finite
obstruction for every n. The error inequality for that obstruction is strict. -/
namespace CoveringTheory
open Filter Topology

theorem four_small : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1/100 := by
  exact Eventually.and (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin)
    ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/100)).filter_mono nhdsWithin_le_nhds)

theorem four_inv_large {ε : ℝ} (he : 0 < ε) (hs : ε < 1/100) : 100 < ε⁻¹ := by
  apply (lt_inv_comm₀ (by norm_num) he).mpr
  rwa [← one_div]

theorem four_radius_upper {ε : ℝ} (he : 0 < ε) (hs : ε < 1/100) :
    radius 4 1 ε ≤ 14 * Real.sqrt 2 * ε⁻¹ := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ 3 * (1 + ε⁻¹) by positivity)
  have ht : (elementarySteps 4 ε : ℝ) ≤ 7 * ε⁻¹ := by
    norm_num [elementarySteps]
    linarith only [h, four_inv_large he hs]
  calc
    radius 4 1 ε ≤ elementaryBound 4 ε := (radius_bounds 4 1 ε (by decide) he).2
    _ ≤ 2 * Real.sqrt 2 * (7 * ε⁻¹) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

variable (hlow : ∀ (n : ℕ), 1 ≤ n → ∀ ε : ℝ, 0 < ε →
  ε < 1 / (24 * (n : ℝ) + 10) → 2 * (n : ℝ) ≤ radius 4 1 ε)

include hlow

/-- Subtracting one from the ceiling also works at integral thresholds. -/
theorem four_radius_lower {ε : ℝ} (he : 0 < ε) (hs : ε < 1/100) :
    ε⁻¹ ≤ 12 * radius 4 1 ε + 34 := by
  let a := (ε⁻¹ - 10) / 24
  have ha : 1 < ⌈a⌉₊ := by
    rw [Nat.lt_ceil, Nat.cast_one]
    unfold a
    linarith only [four_inv_large he hs]
  let n := ⌈a⌉₊ - 1
  have hn : 1 ≤ n := by omega
  have hn' : n + 1 = ⌈a⌉₊ := by omega
  have hstrict : (n : ℝ) < a := Nat.lt_ceil.mp (by omega)
  have hupper : a ≤ (n : ℝ) + 1 := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, hn']
    exact Nat.le_ceil a
  have hε : ε < 1 / (24 * (n : ℝ) + 10) := by
    rw [one_div, lt_inv_comm₀ he (by positivity)]
    unfold a at hstrict
    linarith only [hstrict]
  unfold a at hupper
  linarith only [hlow n hn ε he hε, hupper]

theorem four_liminf_of :
    1/12 ≤ Filter.liminf (fun ε => ε * radius 4 1 ε) (𝓝[>] 0) := by
  have hi : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun ε => ε * radius 4 1 ε) := by
    refine ⟨14 * Real.sqrt 2, ?_⟩
    change ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * radius 4 1 ε ≤ 14 * Real.sqrt 2
    filter_upwards [four_small] with ε h
    calc
      ε * radius 4 1 ε ≤ ε * (14 * Real.sqrt 2 * ε⁻¹) :=
        mul_le_mul_of_nonneg_left (four_radius_upper h.1 h.2) h.1.le
      _ = 14 * Real.sqrt 2 := by rw [mul_left_comm, mul_inv_cancel₀ h.1.ne', mul_one]
  have lo : IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (fun ε => ε * radius 4 1 ε) := by
    refine ⟨0, ?_⟩
    change ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ ε * radius 4 1 ε
    filter_upwards [four_small] with ε h
    exact mul_nonneg h.1.le (radius_bounds 4 1 ε (by decide) h.1).1
  apply (le_liminf_iff hi.isCoboundedUnder_ge lo).mpr
  intro y hy
  have hδ : 0 < (1 - 12*y) / 34 := by linarith
  filter_upwards [four_small, (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with ε h h'
  have hε := mul_le_mul_of_nonneg_left (four_radius_lower hlow h.1 h.2) h.1.le
  rw [mul_inv_cancel₀ h.1.ne'] at hε
  linarith only [hε, h']

theorem four_theta_of :
    Asymptotics.IsTheta (𝓝[>] 0) (radius 4 1) (fun ε => ε⁻¹) := by
  constructor
  · refine Asymptotics.isBigO_iff.mpr ⟨14 * Real.sqrt 2, ?_⟩
    filter_upwards [four_small] with ε h
    rw [Real.norm_of_nonneg (radius_bounds 4 1 ε (by decide) h.1).1,
      Real.norm_of_nonneg (inv_pos.mpr h.1).le]
    exact four_radius_upper h.1 h.2
  · refine Asymptotics.isBigO_iff.mpr ⟨24, ?_⟩
    filter_upwards [four_small] with ε h
    rw [Real.norm_of_nonneg (radius_bounds 4 1 ε (by decide) h.1).1,
      Real.norm_of_nonneg (inv_pos.mpr h.1).le]
    linarith only [four_radius_lower hlow h.1 h.2, four_inv_large h.1 h.2]

end CoveringTheory
