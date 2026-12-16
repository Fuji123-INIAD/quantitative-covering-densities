import CoveringTheory.ScheduleDefs
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Ring

/-! REV3 §4. Round the newest Gram–Schmidt coordinate first. The earlier
rounding invariant then preserves the entire residual vector in that step. -/
namespace CoveringTheory
open scoped RealInnerProductSpace

variable {k : ℕ}

theorem row_inner_rat {x g : RowSpace k} (hx : RatVec x) (hg : RatVec g) :
    ∃ q : ℚ, ⟪x,g⟫ = (q : ℝ) := by
  choose a ha using hx
  choose b hb using hg
  refine ⟨∑ i, b i * a i, ?_⟩
  rw [PiLp.inner_apply, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ha i, hb i, Rat.cast_mul]
  rfl

theorem gsCoeff_rat {x g : RowSpace k} (hx : RatVec x) (hg : RatVec g) :
    ∃ q : ℚ, gsCoeff x g = (q : ℝ) := by
  obtain ⟨a, ha⟩ := row_inner_rat hx hg
  obtain ⟨b, hb⟩ := row_inner_rat hg hg
  exact ⟨a / b, by rw [gsCoeff, ← real_inner_self_eq_norm_sq, ha, hb, Rat.cast_div]⟩

theorem gsStep_apply (Q : Gamma k →+ RowSpace k) (g : RowSpace k) (x : Gamma k) :
    gsStep Q g x = Q x - gsCoeff (Q x) g • g := rfl

theorem gsStep_rat {Q : Gamma k →+ RowSpace k} (hQ : ∀ x, RatVec (Q x))
    (z x : Gamma k) : RatVec (gsStep Q (Q z) x) := by
  intro i
  obtain ⟨a, ha⟩ := hQ x i
  obtain ⟨b, hb⟩ := hQ z i
  obtain ⟨c, hc⟩ := gsCoeff_rat (hQ x) (hQ z)
  exact ⟨a - c * b, by rw [gsStep_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, ha, hb, hc, Rat.cast_sub, Rat.cast_mul]⟩

theorem gsStep_orthogonal (Q : Gamma k →+ RowSpace k) (g : RowSpace k) (x : Gamma k) :
    ⟪gsStep Q g x, g⟫ = 0 := by
  by_cases hg : g = 0
  · simp [hg]
  rw [gsStep_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    gsCoeff, div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hg)), sub_self]

theorem gsStep_energy (Q : Gamma k →+ RowSpace k) (g : RowSpace k) (x : Gamma k) (r : ℝ) :
    ‖gsStep Q g x + r • g‖ ^ 2 = ‖gsStep Q g x‖ ^ 2 + r ^ 2 * ‖g‖ ^ 2 := by
  have h : ⟪gsStep Q g x, r • g⟫ = 0 := by
    rw [real_inner_smul_right, gsStep_orthogonal, mul_zero]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_real h, ← sq, ← sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem gsStep_le (Q : Gamma k →+ RowSpace k) (g : RowSpace k) (x : Gamma k) :
    ‖gsStep Q g x‖ ≤ ‖Q x‖ := by
  have h := gsStep_energy Q g x (gsCoeff (Q x) g)
  rw [show gsStep Q g x + gsCoeff (Q x) g • g = Q x from sub_add_cancel _ _] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [h]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem gsStep_pivot {Q : Gamma k →+ RowSpace k} {z : Gamma k} (hne : Q z ≠ 0) :
    gsStep Q (Q z) z = 0 := by
  rw [gsStep_apply, gsCoeff, real_inner_self_eq_norm_sq,
    div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hne)), one_smul, sub_self]

theorem round_energy (Q : Gamma k →+ RowSpace k) (z x : Gamma k) :
    let n := round (gsCoeff (Q x) (Q z))
    ‖Q (x - n • z)‖ ^ 2 ≤ ‖gsStep Q (Q z) x‖ ^ 2 + ‖Q z‖ ^ 2 / 4 := by
  let r := gsCoeff (Q x) (Q z)
  intro n
  have h : Q (x - n • z) = gsStep Q (Q z) x + (r - (n : ℝ)) • Q z := by
    rw [map_sub, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, sub_smul, gsStep_apply]
    unfold r
    abel
  have hsq : (r - (n : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs (r - (n : ℝ))]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round r) 2
  rw [h, gsStep_energy]
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖Q z‖)).trans_eq (by ring)

theorem rounded_step {K : AddSubgroup (Gamma k)} {Q : Gamma k →+ RowSpace k}
    {c : ℝ} {z : Gamma k} (hz : z ∈ K) (hne : Q z ≠ 0) (hc : Rounded K Q c) :
    Rounded K (gsStep Q (Q z)) (c + ‖Q z‖ ^ 2 / 4) := by
  intro x hx
  let n := round (gsCoeff (Q x) (Q z))
  obtain ⟨y, hy, he, hlen⟩ := hc (x - n • z) (K.sub_mem hx (K.zsmul_mem hz n))
  refine ⟨y, hy, ?_, ?_⟩
  · calc
      gsStep Q (Q z) y = gsStep Q (Q z) (x - n • z) := by
        rw [gsStep_apply, gsStep_apply, he]
      _ = gsStep Q (Q z) x := by rw [map_sub, map_zsmul, gsStep_pivot hne, smul_zero, sub_zero]
  · calc
      _ ≤ ‖Q (x - n • z)‖ ^ 2 + c := hlen
      _ ≤ (‖gsStep Q (Q z) x‖ ^ 2 + ‖Q z‖ ^ 2 / 4) + c :=
        add_le_add (round_energy Q z x) le_rfl
      _ = _ := by ring

end CoveringTheory
