import CoveringTheory.ProductTest
import CoveringTheory.FamilyLimit
import CoveringTheory.FourDensity

namespace CoveringTheory
open Filter Topology

theorem radius_theta_of_pos {k q : ℕ} [NeZero k] (hk : 2 ≤ k)
    (h : 0 < liminf (fun ε => ε * radius k q ε) (𝓝[>] 0)) :
    Asymptotics.IsTheta (𝓝[>] 0) (radius k q) (fun ε => ε⁻¹) := by
  obtain ⟨hi,lo⟩ := radius_scaled_bounded hk q
  obtain ⟨c,hc,hc'⟩ := exists_between h
  have hh := (le_liminf_iff hi.isCoboundedUnder_ge lo).mp le_rfl c hc'
  constructor
  · obtain ⟨C,hC⟩ := hi
    change ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * radius k q ε ≤ C at hC
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [four_small,hC] with ε he hb
    rw [Real.norm_of_nonneg (radius_bounds k q ε hk he.1).1,
      Real.norm_of_nonneg (inv_pos.mpr he.1).le, ← div_eq_mul_inv, le_div_iff₀ he.1, mul_comm]
    exact hb
  · refine Asymptotics.isBigO_iff.mpr ⟨c⁻¹, ?_⟩
    filter_upwards [four_small,hh] with ε he hb
    rw [Real.norm_of_nonneg (radius_bounds k q ε hk he.1).1,
      Real.norm_of_nonneg (inv_pos.mpr he.1).le, inv_mul_eq_div, le_div_iff₀ hc,
      inv_mul_eq_div, div_le_iff₀ he.1, mul_comm]
    exact hb.le

variable {l q : ℕ} [NeZero l] [NeZero (4*l)]

theorem product_four_linear (hq : 4*l+2-4-l ≤ q)
    (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (he : 0 < ε) (hlt : ε < 1 / (24 * (n:ℝ) + 10)) :
    2 / Real.sqrt l * n - 0 ≤ radius (4*l) q ε := by
  have hlen : 2 * (n:ℝ) ≤ fourLength n :=
    Real.le_sqrt_of_sq_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  rw [sub_zero, div_mul_eq_mul_div]
  refine product_test (p := 4) (l := l) (by decide) hq (fourKer_saturated n)
    (fourKer_avoiding hn) (fourKer_rank n) he
    (fun _ ha hne => hlen.trans (fourLength_le n ha hne)) ?_
  rw [four_freq]
  norm_num
  exact hlt.trans_le (four_density n hn)

theorem product_four_liminf (hq : 4*l+2-4-l ≤ q) :
    1 / Real.sqrt l * (1/12) ≤ liminf (fun ε => ε * radius (4*l) q ε) (𝓝[>] 0) := by
  have hk : 2 ≤ 4*l := by have := NeZero.pos l; omega
  refine le_trans (le_of_eq ?_) (family_liminf hk (M := 24) (N := 10)
    (D := 1) (a := 2 / Real.sqrt l) (b := 0) (by norm_num) (by norm_num) (by norm_num)
    (by positivity) (product_four_linear hq))
  ring

theorem product_four_theta (hq : 4*l+2-4-l ≤ q) :
    Asymptotics.IsTheta (𝓝[>] 0) (radius (4*l) q) (fun ε => ε⁻¹) := by
  have hk : 2 ≤ 4*l := by have := NeZero.pos l; omega
  have hl := NeZero.pos l
  exact radius_theta_of_pos hk (lt_of_lt_of_le (by positivity) (product_four_liminf hq))

end CoveringTheory
