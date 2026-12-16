import CoveringTheory.SingleRow

namespace CoveringTheory
open Finset

variable {p : ℕ} [NeZero p]

def primeRow (p b : ℕ) [NeZero p] : Gamma p := root 2 0 - b • root 1 0

def primeKer (p b : ℕ) [NeZero p] := AddSubgroup.zmultiples (primeRow p b)

theorem first_labels (hp : 3 ≤ p) : (0 : Fin p) ≠ 1 ∧ (0 : Fin p) ≠ 2 ∧ (1 : Fin p) ≠ 2 := by
  have he : p = (p - 3) + 3 := by omega
  generalize p-3 = m at he
  subst p
  simp only [Ne,Fin.ext_iff,Fin.val_zero,Fin.val_one,Fin.val_two]
  decide

theorem primeRow_val (b : ℕ) (i : Fin p) :
    (primeRow p b).val i = unitRow 2 i - unitRow 0 i -
      (b : ℤ) * (unitRow 1 i - unitRow 0 i) := by
  change _ - b • (unitRow 1 i - unitRow 0 i) = _
  rw [nsmul_eq_mul]
  rfl

theorem primeRow_unit (hp : 3 ≤ p) (b : ℕ) : (primeRow p b).val 2 = 1 := by
  obtain ⟨_,h,h'⟩ := first_labels hp
  simp [primeRow_val,unitRow,h,h']

theorem primeRow_ne (hp : 3 ≤ p) (b : ℕ) : primeRow p b ≠ 0 := by
  intro he
  have h := primeRow_unit hp b
  rw [he] at h
  exact zero_ne_one h

theorem primeRow_length (hp : 3 ≤ p) (b : ℕ) :
    rowLength (primeRow p b) = Real.sqrt (2 * (b:ℝ)^2 - 2*b + 2) := by
  obtain ⟨h01,h02,h12⟩ := first_labels hp
  have h (i : Fin p) : ((primeRow p b).val i)^2 =
      ((b:ℤ)-1)^2 * unitRow 0 i + (b:ℤ)^2 * unitRow 1 i + unitRow 2 i := by
    rw [primeRow_val]
    by_cases h0 : 0 = i
    · subst i
      simp [unitRow,h01.symm,h02.symm]
      ring
    by_cases h1 : 1 = i
    · subst i
      simp [unitRow,h01,h12.symm]
    by_cases h2 : 2 = i <;> simp [unitRow,h0,h1,h2]
  unfold rowLength sqLength
  congr 1
  simp only [h,sum_add_distrib,← mul_sum]
  simp [unitRow]
  ring

theorem primeRow_linear (hp : 3 ≤ p) (b : ℕ) :
    Real.sqrt 2 * b - Real.sqrt 2 ≤ rowLength (primeRow p b) := by
  rw [primeRow_length hp]
  apply Real.le_sqrt_of_sq_le
  rw [← mul_sub_one,sq,mul_mul_mul_comm, ← sq (Real.sqrt 2), Real.sq_sqrt (by norm_num)]
  linarith [Nat.cast_nonneg (α := ℝ) b]

theorem primeKer_admissible (hp : 3 ≤ p) {b : ℕ} (hb : 3 ≤ b) :
    Saturated (primeKer p b) ∧ RootAvoiding (primeKer p b) ∧ relationRank (primeKer p b) = 1 := by
  refine ⟨single_saturated (primeRow_unit hp b),single_avoiding ?_,single_rank (primeRow_ne hp b)⟩
  apply lt_of_lt_of_le _ (primeRow_linear hp b)
  have h : (3:ℝ) ≤ b := by exact_mod_cast hb
  nlinarith [show (0:ℝ) < Real.sqrt 2 by positivity]

theorem primeKer_relation (b : ℕ) :
    quotientMark (primeKer p b) 0 2 = b • quotientMark (primeKer p b) 0 1 := by
  apply sub_eq_zero.mp
  let f := QuotientAddGroup.mk' (primeKer p b)
  change f (root 2 0) - b • f (root 1 0) = 0
  rw [← map_nsmul,← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _)

end CoveringTheory
