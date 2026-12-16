import CoveringTheory.Threshold

namespace CoveringTheory
open Finset

variable {s q : ℕ} {ε : ℝ}

theorem energy_upper (a : ℕ → ℝ) (hs : 1 ≤ s) (hsq : s ≤ q) :
    energy a q s ≤ scheduleBound a q ^ 2 := by
  rw [schedule_sq a (hs.trans hsq)]
  exact le_sup' (f := fun i => a i^2 + correction a q i) (mem_Icc.mpr ⟨hs,hsq⟩)

theorem energy_attained (a : ℕ → ℝ) (hq : 1 ≤ q) :
    ∃ s, 1 ≤ s ∧ s ≤ q ∧ scheduleBound a q ^ 2 = energy a q s := by
  rw [schedule_sq a hq]
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' (nonempty_Icc.mpr hq) (fun i => energy a q i)
  exact ⟨i,(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,he⟩

theorem correction_mono {a b : ℕ → ℝ} (hs : 1 ≤ s)
    (h : ∀ i, 1 ≤ i → i ≤ q → 0 ≤ a i ∧ a i ≤ b i) :
    correction a q s ≤ correction b q s := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum ?_
  intro i hi
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hi
  obtain ⟨hp,hle⟩ := h i (hs.trans hl.le) hr
  exact pow_le_pow_left₀ hp hle 2

theorem schedule_mono {a b : ℕ → ℝ} (hq : 1 ≤ q)
    (h : ∀ i, 1 ≤ i → i ≤ q → 0 ≤ a i ∧ a i ≤ b i) :
    scheduleBound a q ≤ scheduleBound b q := by
  obtain ⟨s,hs,hsq,he⟩ := energy_attained a hq
  obtain ⟨hp,hle⟩ := h s hs hsq
  have hc : energy a q s ≤ energy b q s :=
    add_le_add (pow_le_pow_left₀ hp hle 2) (correction_mono hs h)
  have hu := energy_upper b hs hsq
  nlinarith [schedule_nonneg b q]

theorem energy_last (a : ℕ → ℝ) (q : ℕ) : energy a q q = a q ^ 2 := by
  simp [energy,correction]

theorem linear_last (hq : 1 ≤ q) (ε : ℝ) : linearThreshold q ε q = threshold ε q := by
  rw [linearThreshold,mul_div_cancel_right₀ _ (by positivity : (q:ℝ) ≠ 0)]

theorem energy_linear (q s : ℕ) (ε : ℝ) :
    energy (linearThreshold q ε) q s =
      profile q s / (q:ℝ)^2 * threshold ε q ^ 2 := by
  have h (i : ℕ) : linearThreshold q ε i ^ 2 =
      (i : ℝ)^2 * (threshold ε q ^ 2 / (q:ℝ)^2) := by
    rw [linearThreshold,div_pow,mul_pow]
    ring
  unfold profile energy correction
  simp only [h, ← sum_mul]
  ring

end CoveringTheory
