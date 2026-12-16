import CoveringTheory.FamilyLimit

/-! The exact external input from Huang in REV3 §5.3 is a proposition.
All results that use the input take a proof of it explicitly. -/
namespace CoveringTheory
open Finset

def HuangFormula : Prop :=
  ∀ k n : ℕ, 3 ≤ k → 1 ≤ n →
    density (((range (k-1)).image (fun i : ℕ => (i : ℤ))) ∪ {(k : ℤ)*n}) =
      min (((n : ℝ)+1) / ((k : ℝ)*n+1))
        (min (2*(n : ℝ) / (2*(k : ℝ)*n-k+2)) (1 / ((k : ℝ)-1)))

variable {k n : ℕ}

theorem huang_branches (hf : HuangFormula) (hk : 3 ≤ k) (hn : 1 ≤ n) :
    density (((range (k-1)).image (fun i : ℕ => (i : ℤ))) ∪ {(k : ℤ)*n}) =
      if k ≤ 2*n+2 then 2*(n : ℝ) / (2*(k : ℝ)*n-k+2) else 1 / ((k : ℝ)-1) := by
  have hk' : 3 ≤ (k : ℝ) := by exact_mod_cast hk
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hkn : (k : ℝ) ≤ k*n := le_mul_of_one_le_right (by positivity) hn'
  have hd : 0 < 2*(k : ℝ)*n-k+2 := by linarith
  have he : 0 < (k : ℝ)-1 := by linarith
  have h₁ : 2*(n : ℝ) / (2*(k : ℝ)*n-k+2) ≤ ((n : ℝ)+1) / ((k : ℝ)*n+1) := by
    rw [div_le_div_iff₀ hd (by positivity)]
    linarith
  rw [hf k n hk hn, min_eq_right ((min_le_left _ _).trans h₁)]
  split
  · rename_i h
    have h' : (k : ℝ) ≤ 2*n+2 := by exact_mod_cast h
    rw [min_eq_left ((div_le_div_iff₀ hd he).mpr (by linarith))]
  · rename_i h
    have h' : 2*(n : ℝ)+2 < k := by exact_mod_cast (lt_of_not_ge h)
    rw [min_eq_right ((div_le_div_iff₀ he hd).mpr (by linarith))]

theorem huang_gap (hf : HuangFormula) (hk : 3 ≤ k) (hn : 1 ≤ n) :
    ((k : ℝ)-2) / (2*(k : ℝ)*n+(k : ℝ)^2) ≤
      k * density (((range (k-1)).image (fun i : ℕ => (i : ℤ))) ∪ {(k : ℤ)*n}) - 1 := by
  have hk' : 3 ≤ (k : ℝ) := by exact_mod_cast hk
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hkn : (k : ℝ) ≤ k*n := le_mul_of_one_le_right (by positivity) hn'
  have hd : 0 < 2*(k : ℝ)*n-k+2 := by linarith
  have he : 0 < (k : ℝ)-1 := by linarith
  have hden : 0 < 2*(k : ℝ)*n+(k : ℝ)^2 := by positivity
  rw [huang_branches hf hk hn]
  split
  · rw [← mul_div_assoc, div_sub_one hd.ne', div_le_div_iff₀ hden hd]
    have h : 2*(k : ℝ)*n-k+2 ≤ 2*k*n+(k : ℝ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (k : ℝ)-2 by linarith)]
  · rw [← mul_div_assoc, div_sub_one he.ne', div_le_div_iff₀ hden he]
    linarith

end CoveringTheory
