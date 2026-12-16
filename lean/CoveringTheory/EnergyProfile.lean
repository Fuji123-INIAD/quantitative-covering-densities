import CoveringTheory.Threshold

/-! Exact maximum of the energy profile for the linear schedule. -/
namespace CoveringTheory
open Finset

theorem profile_last (q : ℕ) : profile q q = (q:ℝ)^2 := by
  simp [profile, energy, correction]

theorem profile_formula {q s : ℕ} (h : s ≤ q) :
    profile q s = (s:ℝ)^2 +
      ((q:ℝ)*(q+1)*(2*q+1) - (s:ℝ)*(s+1)*(2*s+1)) / 24 := by
  induction d : q - s generalizing s with
  | zero =>
    have he : s = q := by omega
    rw [he, profile_last]
    ring
  | succ n ih =>
    have hi := ih (s := s+1) (by omega) (by omega)
    unfold profile energy at hi ⊢
    rw [correction_step _ (show s < q by omega)]
    push_cast at hi ⊢
    linarith only [hi]

theorem profile_rises {q s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ 7)
    (htq : t ≤ q) : profile q s ≤ profile q t := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t hst ih =>
    refine (ih (by omega) (by omega)).trans ?_
    have h₀ : 1 ≤ (t : ℝ) := by exact_mod_cast hs.trans hst
    have h₁ : (t : ℝ) ≤ 6 := by exact_mod_cast (show t ≤ 6 by omega)
    unfold profile energy
    rw [correction_step _ (show t < q by omega)]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show (0:ℝ) ≤ t by positivity)]

theorem profile_after_peak {q s : ℕ} (hs : 8 ≤ s) (hsq : s ≤ q) :
    profile q s < profile q 7 := by
  rw [profile_formula hsq, profile_formula (show 7 ≤ q by omega)]
  have h : 8 ≤ (s:ℝ) := by exact_mod_cast hs
  have hpos : 0 < 2*(s:ℝ)^2 - 7*s - 48 := by nlinarith
  norm_num
  linarith only [mul_pos (show 0 < (s:ℝ) - 7 by linarith) hpos]

theorem profile_le_peak {s q : ℕ} (hs : 1 ≤ s) (hsq : s ≤ q) :
    profile q s ≤ profile q (min q 7) := by
  by_cases h : s ≤ 7
  · exact profile_rises hs (le_min hsq h) (min_le_right _ _) (min_le_left _ _)
  rw [min_eq_right (show 7 ≤ q by omega)]
  exact (profile_after_peak (by omega) hsq).le

theorem profile_max {q : ℕ} (hq : 1 ≤ q) :
    (Icc 1 q).sup' (nonempty_Icc.mpr hq) (profile q) = profile q (min q 7) := by
  apply le_antisymm
  · apply sup'_le
    intro s hs
    exact profile_le_peak (mem_Icc.mp hs).1 (mem_Icc.mp hs).2
  · exact le_sup' (f := profile q) (mem_Icc.mpr ⟨le_min hq (by decide), min_le_left _ _⟩)

theorem profile_last_lt {q : ℕ} (hq : 8 ≤ q) :
    profile q q < profile q (min q 7) := by
  rw [min_eq_right (show 7 ≤ q by omega)]
  exact profile_after_peak hq le_rfl

theorem comparisonC_small {q : ℕ} (hq : 1 ≤ q) (h : q ≤ 7) : comparisonC q = 1 := by
  rw [comparisonC, min_eq_left h, profile_last, div_self (by positivity)]

theorem comparisonC_large {q : ℕ} (hq : 8 ≤ q) :
    comparisonC q = ((q:ℝ)+1)*(2*q+1)/(24*q) + 14/(q:ℝ)^2 := by
  have h : 7 ≤ q := by omega
  rw [comparisonC, min_eq_right h, profile_formula h]
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  push_cast
  field_simp
  ring

end CoveringTheory
