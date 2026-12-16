import CoveringTheory.WeightedDensity
import CoveringTheory.WeightedPeriod

namespace CoveringTheory
open Finset
open scoped Pointwise

variable {I G Q : Type*} [Fintype I] [AddCommGroup G] [DecidableEq G]
  [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
  {w : I → ℝ} {S : I → Finset G} {p : G →+ Q} {C : I → Finset Q}

theorem weighted_offsets (F : Finset G) (hw : ∀ i, 0 ≤ w i) (hc : typedQuot p S C) :
    (Fintype.card Q : ℝ) * typedWindow F S w ≤
      ∑ i, w i * (((F - S i).card : ℝ) * (C i).card) := by
  let A := fun x i => hits (F - S i) p (C i) x
  have ht (x : Q) : typedCover F S (A x) := by
    intro f hf
    obtain ⟨i,s,hs,hy⟩ := hc (x + p f)
    exact ⟨i,s,hs,mem_filter.mpr ⟨mem_sub.mpr ⟨f,hf,s,hs,rfl⟩,
      by rwa [map_sub,← add_sub_assoc]⟩⟩
  have hh := sum_le_sum (s := univ) (fun x _ => typed_window_le hw (ht x))
  simp only [sum_const,card_univ,nsmul_eq_mul] at hh
  refine hh.trans_eq ?_
  unfold weightCost A
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,← Nat.cast_sum,sum_hits,Nat.cast_mul]

theorem weighted_zero_type (hw : ∀ i, 0 ≤ w i) {i : I} (hi : (S i).Nonempty)
    (hz : w i = 0) : typedDensity S w = 0 := by
  classical
  obtain ⟨s,hs⟩ := hi
  let P := (⊤ : AddSubgroup G)
  letI : Fintype (G ⧸ P) := Fintype.ofFinite _
  let C : I → Finset (G ⧸ P) := fun j => if j = i then univ else ∅
  have hc : typedQuot (QuotientAddGroup.mk' P) S C :=
    fun q => ⟨i,s,hs,by simp [C]⟩
  have he : weightCost w C = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases hj : j = i <;> simp [C,hj,hz]
  refine le_antisymm ?_ (weighted_nonneg hw ⟨s,shapeUnion_mem.mpr ⟨i,hs⟩⟩)
  exact csInf_le (typed_bdd S hw) ⟨P,inferInstance,C,hc,by rw [he,zero_div]⟩

theorem weighted_separate_window [AddGroup.FG G] (hw : ∀ i, 0 ≤ w i)
    (hs : (shapeUnion S).Nonempty) {E : Finset G} (he : E.Nonempty) :
    typedWindow (E + shapeUnion S) S w / (E + shapeUnion S - shapeUnion S).card ≤
      sInf (separateTypedFractions S w) ∧
    sInf (separateTypedFractions S w) ≤ typedWindow (E + shapeUnion S) S w / E.card := by
  rw [weighted_period]
  exact weighted_window hw hs he

end CoveringTheory
