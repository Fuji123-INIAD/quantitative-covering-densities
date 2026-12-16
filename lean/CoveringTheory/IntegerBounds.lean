import CoveringTheory.Huang
import CoveringTheory.Triple

namespace CoveringTheory
open Finset

theorem huang_domination {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    dominationRatio ((((range (k-1)).image (fun i : ℕ => (i:ℤ))) ∪ {(k:ℤ)*n}).erase 0) =
      if k ≤ 2*n+2 then 2*(n:ℝ) / (2*(k:ℝ)*n-k+2) else 1 / ((k:ℝ)-1) := by
  rw [domination_density (mem_union_left _
    (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩))]
  exact huang_branches huang_formula hk hn

theorem huang_strict {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : 1 ≤ n)
    (hb : k ≤ 2*n+2) {ε : ℝ} (he : 0 < ε) :
    ε < k * freq 0 (huangK k n) - 1 ↔ (n:ℝ) < ((k:ℝ)-2)*(1+ε⁻¹)/(2*k) := by
  rw [huang_freq,huang_branches huang_formula hk hn,if_pos hb]
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : (k:ℝ) ≤ k*n := le_mul_of_one_le_right (by positivity) hn'
  have hd : 0 < 2*(k:ℝ)*n-k+2 := by linarith
  rw [← mul_div_assoc,div_sub_one hd.ne',lt_div_iff₀ hd,lt_div_iff₀ (by positivity : (0:ℝ)<2*k)]
  have ha : ε * (((k:ℝ)-2)*(1+ε⁻¹)) = ((k:ℝ)-2)*(ε+1) := by
    rw [mul_left_comm,mul_add ε,mul_one,mul_inv_cancel₀ he.ne']
  constructor
  · intro h
    apply lt_of_mul_lt_mul_left _ he.le
    rw [ha]
    linarith
  · intro h
    have h' := mul_lt_mul_of_pos_left h he
    rw [ha] at h'
    linarith

theorem huang_triple {m : ℕ} (hm : 1 ≤ m) :
    dominationRatio ({1,3*(m:ℤ)+1} : Finset ℤ) = ((m:ℝ)+1)/(3*m+2) := by
  have he : (tripleSet 1 (3*m)).erase 0 = {1,3*(m:ℤ)+1} := by
    ext z
    simp only [tripleSet,mem_erase,mem_insert,mem_singleton]
    omega
  rw [← he,domination_density (by simp [tripleSet]),fks_formula _ _ (by decide)
    (by omega) (by simp)]
  have h := triple_ratio_two (a := 1) (b := 3*m) (by decide) (by omega) (by omega)
  rw [show 2*1+3*m = 3*m+2 by omega] at h
  push_cast at h
  have hd : (0:ℝ) < 3*m+2 := by positivity
  rw [eq_div_iff hd.ne'] at h ⊢
  linarith

end CoveringTheory
