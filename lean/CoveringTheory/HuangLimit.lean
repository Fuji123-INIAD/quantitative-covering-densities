import CoveringTheory.HuangKernel
import CoveringTheory.HuangGap

/-! REV3 §5.3. Every relation outside the auxiliary kernel must have a
nonzero final coordinate. Cauchy–Schwarz gives the length obstruction. -/
namespace CoveringTheory
open Finset Filter Topology

noncomputable def huangL (k : ℕ) := Real.sqrt (∑ i ∈ range (k-1), (i : ℝ)^2)

variable {k n : ℕ}

theorem huangL_pos (hk : 3 ≤ k) : 0 < huangL k := by
  apply Real.sqrt_pos.mpr
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨1, mem_range.mpr (by omega), by norm_num⟩

theorem huangL_eq (hk : 3 ≤ k) :
    huangL k = Real.sqrt (∑ i : Fin k, ((huangSplit k i).1 : ℝ)^2) := by
  let f := fun j : ℕ => if j = k-1 then (0 : ℝ) else (j : ℝ)^2
  have hf (i : Fin k) : ((huangSplit k i).1 : ℝ)^2 = f i.val := by
    unfold huangSplit f
    split <;> simp
  simp only [huangL, hf, Fin.sum_univ_eq_sum_range]
  congr 1
  have h : ∑ j ∈ range k, f j = ∑ j ∈ range (k-1), f j := by
    have e := sum_range_succ f (k-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k), show f (k-1) = 0 by simp [f], add_zero] at e
    exact e
  rw [h]
  exact sum_congr rfl (fun j hj => (if_neg (mem_range.mp hj).ne).symm)

theorem huang_first_coord (a : Gamma k) :
    ((configMap (huangSplit k) a).1 : ℝ) =
      ∑ i, ((huangSplit k i).1 : ℝ) * (a.val i : ℝ) := by
  change ((∑ i, a.val i • huangSplit k i).1 : ℝ) = _
  simp only [Prod.fst_sum, Prod.smul_fst]
  simp only [zsmul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem huang_cauchy (hk : 3 ≤ k) (a : Gamma k) :
    |((configMap (huangSplit k) a).1 : ℝ)| ≤ huangL k * rowLength a := by
  rw [huang_first_coord, huangL_eq hk, rowLength, sqLength, Int.cast_sum]
  simp only [Int.cast_pow]
  rw [← Real.sqrt_mul (sum_nonneg (fun _ _ => sq_nonneg _)), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq _ _ _)

theorem huang_length (hk : 3 ≤ k) {a : Gamma k} (ha : a ∈ huangK k n) (hj : a ∉ huangJ k) :
    (k : ℝ) / huangL k * n ≤ rowLength a := by
  let z := configMap (huangSplit k) a
  change configMap (huangA k n) a = 0 at ha
  rw [huang_specialize] at ha
  change z.1 + (k : ℤ)*n*z.2 = 0 at ha
  change z ≠ 0 at hj
  have hz : z.2 ≠ 0 := by
    intro h
    rw [h, mul_zero, add_zero] at ha
    exact hj (Prod.ext ha h)
  have hz' : 1 ≤ |(z.2 : ℝ)| := by
    have h := abs_pos.mpr hz
    exact_mod_cast (show (1 : ℤ) ≤ |z.2| by omega)
  rw [div_mul_eq_mul_div, div_le_iff₀ (huangL_pos hk), mul_comm (rowLength a)]
  refine le_trans ?_ (huang_cauchy hk a)
  change (k : ℝ)*n ≤ |(z.1 : ℝ)|
  rw [eq_neg_of_add_eq_zero_left ha, Int.cast_neg, abs_neg, Int.cast_mul, Int.cast_mul,
    Int.cast_natCast, Int.cast_natCast, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ)*n)]
  exact le_mul_of_one_le_right (by positivity) hz'

theorem huang_radius (hf : HuangFormula) {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (hn : 1 ≤ n) {ε : ℝ} (he : 0 < ε)
    (hg : ε < ((k : ℝ)-2) / (2*(k : ℝ)*n+(k : ℝ)^2)) :
    (k : ℝ) / huangL k * n ≤ radius k (k-2) ε := by
  refine radius_test (by omega) he (huang_family hk hn) (config_saturated (huangSplit k))
    (huangJ_freq k) (fun _ ha hj => huang_length hk ha hj) ?_
  rw [huang_freq]
  exact hg.trans_le (huang_gap hf hk hn)

theorem huang_liminf (hf : HuangFormula) {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    ((k : ℝ)-2) / (2*huangL k) ≤ liminf (fun ε => ε * radius k (k-2) ε) (𝓝[>] 0) := by
  have hk' : 3 ≤ (k : ℝ) := by exact_mod_cast hk
  have hL := huangL_pos hk
  refine le_trans (le_of_eq ?_) (family_liminf (k := k) (q := k-2) (by omega)
    (M := 2*(k : ℝ)) (N := (k : ℝ)^2) (D := (k : ℝ)-2) (a := (k : ℝ) / huangL k)
    (b := 0) (by positivity) (sq_nonneg _) (by linarith) (by positivity) ?_)
  · field_simp
    ring
  · intro n hn ε he hg
    rw [sub_zero]
    exact huang_radius hf hk hn he hg

end CoveringTheory
