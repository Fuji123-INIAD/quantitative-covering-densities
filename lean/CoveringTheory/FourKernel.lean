import CoveringTheory.RelationLength
import CoveringTheory.RationalHull
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! REV3 Theorem 5.1. The difference between coordinates 2 and 1
recovers the multiplier of the primitive relation over both ℤ and ℚ. -/
namespace CoveringTheory

def fourMarks (n : ℕ) : Fin 4 → ℤ × ℤ :=
  ![(0,0),((n : ℤ)+1,0),(0,1),((n : ℤ),1)]

def fourMap (n : ℕ) : Gamma 4 →+ ℤ × ℤ where
  toFun a := ∑ i, a.val i • fourMarks n i
  map_zero' := by simp
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]

def fourKer (n : ℕ) := (fourMap n).ker

def fourRow (n : ℕ) : Gamma 4 :=
  ⟨![-(n : ℤ), (n : ℤ), (n : ℤ)+1, -(n : ℤ)-1], by
    change (∑ i : Fin 4, (![-(n : ℤ), (n : ℤ), (n : ℤ)+1, -(n : ℤ)-1] : Fin 4 → ℤ) i) = 0
    simp [Fin.sum_univ_succ]⟩

noncomputable def fourLength (n : ℕ) : ℝ := Real.sqrt (4 * (n : ℝ)^2 + 4 * (n : ℝ) + 2)

theorem fourMap_mark (n : ℕ) (i : Fin 4) : fourMap n (mark 0 i) = fourMarks n i := by
  change (∑ j, (unitRow i j - unitRow 0 j) • fourMarks n j) = _
  simp [sub_smul, Finset.sum_sub_distrib, unitRow, ite_smul, fourMarks]

theorem fourMarks_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (fourMarks n) := by
  intro i j
  intro h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  fin_cases i <;> fin_cases j <;> simp [fourMarks] at hx hy <;> first | rfl | omega

theorem fourKer_avoiding {n : ℕ} (hn : 1 ≤ n) : RootAvoiding (fourKer n) := by
  intro i j h he
  change fourMap n (root i j) = 0 at he
  rw [← mark_sub_mark 0, map_sub, fourMap_mark, fourMap_mark, sub_eq_zero] at he
  exact h (fourMarks_injective hn he)

theorem fourMap_surjective (n : ℕ) : Function.Surjective (fourMap n) := by
  rintro ⟨x,y⟩
  refine ⟨x • (mark 0 1 - mark 0 3 + mark 0 2) + y • mark 0 2, ?_⟩
  rw [map_add, map_zsmul, map_zsmul, map_add, map_sub, fourMap_mark, fourMap_mark, fourMap_mark]
  ext <;> simp [fourMarks]

theorem fourMap_apply (n : ℕ) (a : Gamma 4) :
    fourMap n a = (a.val 1 * ((n : ℤ)+1) + a.val 3 * n, a.val 2 + a.val 3) := by
  change (∑ i, a.val i • fourMarks n i) = _
  ext <;> simp [Fin.sum_univ_succ, fourMarks]

theorem fourRow_mem (n : ℕ) : fourRow n ∈ fourKer n := by
  change fourMap n (fourRow n) = 0
  rw [fourMap_apply]
  ext <;> simp [fourRow]
  ring

theorem fourRow_ne (n : ℕ) : fourRow n ≠ 0 := by
  intro h
  have h' := congrArg (fun a : Gamma 4 => a.val 2) h
  simp [fourRow] at h'
  omega

theorem mem_fourKer (n : ℕ) (a : Gamma 4) :
    a ∈ fourKer n ↔ ∃ z : ℤ, a = z • fourRow n := by
  constructor
  · intro h
    change fourMap n a = 0 at h
    rw [fourMap_apply] at h
    have hx : a.val 1 * ((n : ℤ) + 1) + a.val 3 * n = 0 := congrArg Prod.fst h
    have hy : a.val 2 + a.val 3 = 0 := congrArg Prod.snd h
    have hs : ∑ i, a.val i = 0 := a.property
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = (3 : Fin 4) from rfl] at hs
    have hb : a.val 1 = (a.val 2 - a.val 1) * (n : ℤ) := by
      linear_combination hx - (n : ℤ) * hy
    refine ⟨a.val 2 - a.val 1, ?_⟩
    apply Subtype.ext
    funext i
    change a.val i = (a.val 2 - a.val 1) * (fourRow n).val i
    fin_cases i <;> simp [fourRow]
    · linear_combination hs - hy - hb
    · exact hb
    · linear_combination hb
    · linear_combination hy - hb
  · rintro ⟨z,rfl⟩
    exact (fourKer n).zsmul_mem (fourRow_mem n) z

theorem fourKer_span (n : ℕ) :
    rationalSpan (fourKer n : Set (Gamma 4)) =
      Submodule.span ℚ {ratRow (fourRow n)} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨z,rfl⟩ := (mem_fourKer n a).mp ha
    refine Submodule.mem_span_singleton.mpr ⟨(z : ℚ), ?_⟩
    change (z : ℚ) • ratRowHom 4 (fourRow n) = ratRowHom 4 (z • fourRow n)
    rw [map_zsmul, Int.cast_smul_eq_zsmul]
  · apply Submodule.span_le.mpr
    rintro _ rfl
    exact Submodule.subset_span ⟨fourRow n, fourRow_mem n, rfl⟩

theorem fourKer_saturated (n : ℕ) : Saturated (fourKer n) := by
  intro a ha
  rw [mem_hull, fourKer_span, Submodule.mem_span_singleton] at ha
  obtain ⟨q, hq⟩ := ha
  have h1 := congrFun hq 1
  have h2 := congrFun hq 2
  simp [ratRow, fourRow] at h1 h2
  have hm : ((a.val 2 - a.val 1 : ℤ) : ℚ) = q := by
    rw [Int.cast_sub]
    linear_combination h1 - h2
  apply (mem_fourKer n a).mpr
  refine ⟨a.val 2 - a.val 1, ratRow_injective ?_⟩
  change ratRow a = ratRowHom 4 ((a.val 2 - a.val 1) • fourRow n)
  rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, hm]
  exact hq.symm

theorem fourKer_rank (n : ℕ) : relationRank (fourKer n) = 1 := by
  rw [relationRank, fourKer_span]
  exact finrank_span_singleton (fun h => fourRow_ne n (ratRow_injective (h.trans ratRow_zero.symm)))

theorem fourRow_length (n : ℕ) : rowLength (fourRow n) = fourLength n := by
  unfold rowLength fourLength
  congr 1
  simp [sqLength, fourRow, Fin.sum_univ_succ]
  ring

theorem fourLength_pos (n : ℕ) : 0 < fourLength n := by
  rw [← fourRow_length]
  exact rowLength_pos (fourRow_ne n)

theorem fourLength_le (n : ℕ) {a : Gamma 4} (ha : a ∈ fourKer n) (hne : a ≠ 0) :
    fourLength n ≤ rowLength a := by
  obtain ⟨z,rfl⟩ := (mem_fourKer n a).mp ha
  have hz : z ≠ 0 := by
    rintro rfl
    exact hne (zero_smul _ _)
  have hz' : (1 : ℝ) ≤ |(z : ℝ)| := by
    have hpos : 0 < |z| := abs_pos.mpr hz
    exact_mod_cast (show (1 : ℤ) ≤ |z| by omega)
  have hm : rowVec (z • fourRow n) = (z : ℝ) • rowVec (fourRow n) := by
    ext i
    rw [rowVec_apply, PiLp.smul_apply, rowVec_apply]
    change ((z * (fourRow n).val i : ℤ) : ℝ) = (z : ℝ) * ((fourRow n).val i : ℝ)
    rw [Int.cast_mul]
  rw [← fourRow_length, rowLength_eq_norm, rowLength_eq_norm, hm, norm_smul, Real.norm_eq_abs]
  exact le_mul_of_one_le_left (norm_nonneg _) hz'

end CoveringTheory
