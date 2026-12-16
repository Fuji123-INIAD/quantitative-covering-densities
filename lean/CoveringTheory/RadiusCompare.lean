import CoveringTheory.EnergyProfile
import CoveringTheory.EnergyCompare
import CoveringTheory.ThresholdFactor

namespace CoveringTheory

variable {q : ℕ} {ε : ℝ}

theorem linear_sq (hq : 1 ≤ q) (ε : ℝ) :
    linearBound q ε ^ 2 = comparisonC q * threshold ε q ^ 2 := by
  apply le_antisymm
  · obtain ⟨s,hs,hl,h⟩ := energy_attained (linearThreshold q ε) hq
    rw [linearBound,h,energy_linear,comparisonC]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (profile_le_peak hs hl) (sq_nonneg _)) (sq_nonneg _)
  · rw [comparisonC,← energy_linear]
    exact energy_upper _ (by omega : 1 ≤ min q 7) (min_le_left _ _)

theorem nonlinear_le_linear (hq : 1 ≤ q) (he : 0 < ε) :
    nonlinearBound q ε ≤ linearBound q ε :=
  schedule_mono hq (fun _ hs hl => ⟨(threshold_pos he hs).le, threshold_le_linear he hs hl⟩)

theorem compare_small (he : 0 < ε) (hq : 1 ≤ q) (h : q ≤ 7) :
    nonlinearBound q ε = linearBound q ε ∧ linearBound q ε = threshold ε q := by
  have hsq := linear_sq hq ε
  rw [comparisonC_small hq h, one_mul] at hsq
  have hn : 0 ≤ linearBound q ε := schedule_nonneg _ _
  have ht := threshold_pos he hq
  have hl : linearBound q ε = threshold ε q := by nlinarith
  refine ⟨le_antisymm (nonlinear_le_linear hq he) ?_,hl⟩
  have hf := energy_upper (threshold ε) hq le_rfl
  rw [energy_last] at hf
  rw [hl,nonlinearBound]
  nlinarith [schedule_nonneg (threshold ε) q]

theorem compare_large (he : 0 < ε) (hq : 8 ≤ q) :
    nonlinearBound q ε < linearBound q ε := by
  have hp : 1 ≤ q := by omega
  obtain ⟨s,hs,hl,h⟩ := energy_attained (threshold ε) hp
  have hu : nonlinearBound q ε ^ 2 < linearBound q ε ^ 2 := by
    rw [nonlinearBound,h]
    rcases hl.eq_or_lt with rfl | hlt
    · rw [energy_last,linear_sq hp,comparisonC]
      have ha : 1 < profile s (min s 7) / (s:ℝ)^2 := by
        rw [one_lt_div (by positivity), ← profile_last s]
        exact profile_last_lt hq
      exact lt_mul_of_one_lt_left (sq_pos_of_pos (threshold_pos he hp)) ha
    · refine lt_of_lt_of_le ?_ (energy_upper (linearThreshold q ε) hs hl)
      exact add_lt_add_of_lt_of_le
        (pow_lt_pow_left₀ (threshold_lt_linear he hs hlt) (threshold_pos he hs).le (by decide))
        (correction_mono hs (fun i hi hq' =>
          ⟨(threshold_pos he hi).le,threshold_le_linear he hi hq'⟩))
  have hl' : 0 ≤ linearBound q ε := schedule_nonneg _ _
  nlinarith

end CoveringTheory
