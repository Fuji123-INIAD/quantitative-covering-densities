import CoveringTheory.RadiusTest

/-! REV3 Corollary 5.4. Arithmetic of the two candidates in the
three-mark density formula. This section needs no density assumption. -/
namespace CoveringTheory

def ceilDiv3 (d : ℕ) := (d+2)/3

noncomputable def tripleRatio (a b : ℕ) : ℝ :=
  min ((ceilDiv3 (2*a+b) : ℝ) / ((2*a+b : ℕ) : ℝ))
    ((ceilDiv3 (a+2*b) : ℝ) / ((a+2*b : ℕ) : ℝ))

noncomputable def tripleLength (L : ℕ) := Real.sqrt (2*(L:ℝ)^2 - 6*L + 6)

def tripleOffenders (ε : ℝ) : Set ℕ :=
  {L | 5 ≤ L ∧ L % 3 = 2 ∧ (L:ℝ) < 1/ε}

theorem triple_symm (a b : ℕ) : tripleRatio a b = tripleRatio b a := by
  rw [tripleRatio, tripleRatio, add_comm (2*a) b, add_comm a (2*b), min_comm]

theorem triple_ceil {d r : ℕ} (hd : 0 < d) (hr : 3 * ceilDiv3 d = d + r) :
    3 * ((ceilDiv3 d : ℝ) / d) - 1 = (r : ℝ) / d := by
  have h : 3 * (ceilDiv3 d : ℝ) = d + (r : ℝ) := by exact_mod_cast hr
  rw [← mul_div_assoc, h, add_div, div_self (by positivity)]
  ring

variable {a b : ℕ}

theorem triple_ratio_zero (ha : 0 < a) (hb : 0 < b) (hr : (2*a+b)%3 = 0) :
    3*tripleRatio a b - 1 = 0 := by
  have h := triple_ceil (d := 2*a+b) (r := 0) (by omega) (by unfold ceilDiv3; omega)
  have h' := triple_ceil (d := a+2*b) (r := 0) (by omega) (by unfold ceilDiv3; omega)
  simp only [Nat.cast_zero, zero_div] at h h'
  unfold tripleRatio
  rcases min_choice ((ceilDiv3 (2*a+b) : ℝ) / ((2*a+b : ℕ) : ℝ))
      ((ceilDiv3 (a+2*b) : ℝ) / ((a+2*b : ℕ) : ℝ)) with he | he
  · rwa [he]
  · rwa [he]

theorem triple_ratio_two (ha : 0 < a) (hb : 0 < b) (hr : (2*a+b)%3 = 2) :
    3*tripleRatio a b - 1 = 1 / ((2*a+b : ℕ) : ℝ) := by
  have h := triple_ceil (d := 2*a+b) (r := 1) (by omega) (by unfold ceilDiv3; omega)
  have h' := triple_ceil (d := a+2*b) (r := 2) (by omega) (by unfold ceilDiv3; omega)
  rw [Nat.cast_one] at h
  rw [Nat.cast_ofNat] at h'
  have hle : 1 / ((2*a+b : ℕ) : ℝ) ≤ 2 / ((a+2*b : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (show a+2*b ≤ 2*(2*a+b) by omega)
  rw [tripleRatio, min_eq_left (by linarith only [h,h',hle])]
  exact h

theorem triple_extreme {L : ℕ} (hl : 5 ≤ L) (hr : L%3=2) :
    3*tripleRatio 1 (L-2) - 1 = 1/(L:ℝ) := by
  have h : 2*1+(L-2) = L := by omega
  rw [triple_ratio_two (by decide) (by omega) (by rwa [h]), h]

theorem triple_length_le (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (2*((a:ℝ)^2 + a*b + (b:ℝ)^2)) ≤ tripleLength (2*a+b) := by
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  apply Real.sqrt_le_sqrt
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr ha') (show (0:ℝ) ≤ a+b-1 by linarith)]

theorem triple_length_extreme {L : ℕ} (hl : 5 ≤ L) :
    Real.sqrt (2*((1:ℝ)^2 + 1*((L-2 : ℕ):ℝ) + ((L-2 : ℕ):ℝ)^2)) = tripleLength L := by
  rw [tripleLength, Nat.cast_sub (by omega : 2 ≤ L), Nat.cast_ofNat]
  congr 1
  ring

theorem triple_offender_two (ha : 0 < a) (hb : 0 < b) (hr : (2*a+b)%3 = 2)
    {ε : ℝ} (he : 0 < ε) (h : ε < 3*tripleRatio a b - 1) :
    2*a+b ∈ tripleOffenders ε := by
  rw [triple_ratio_two ha hb hr, one_div, lt_inv_comm₀ he (by positivity)] at h
  exact ⟨by omega,hr,by rwa [one_div]⟩

theorem triple_offender (ha : 0 < a) (hb : 0 < b) (_hc : Nat.Coprime a b)
    {ε : ℝ} (he : 0 < ε) (h : ε < 3*tripleRatio a b - 1) :
    ∃ L ∈ tripleOffenders ε,
      Real.sqrt (2*((a:ℝ)^2 + a*b + (b:ℝ)^2)) ≤ tripleLength L := by
  by_cases hz : (2*a+b)%3 = 0
  · rw [triple_ratio_zero ha hb hz] at h
    exact (not_lt.mpr he.le h).elim
  by_cases hr : (2*a+b)%3 = 2
  · exact ⟨_,triple_offender_two ha hb hr he h,triple_length_le ha hb⟩
  rw [triple_symm] at h
  refine ⟨_,triple_offender_two hb ha (by omega) he h,?_⟩
  convert triple_length_le hb ha using 3
  ring

end CoveringTheory
