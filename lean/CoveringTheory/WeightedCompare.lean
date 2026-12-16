import CoveringTheory.WeightedTable
import CoveringTheory.WeightedDensity

namespace CoveringTheory
open Finset
open scoped Pointwise Classical
variable {I : Type*} [Fintype I] {k t : ℕ} {K J : AddSubgroup (Gamma k)}
  {S : I → Finset (Gamma k)} {w : I → ℝ}

theorem weighted_interval (b : Fin k) (K : AddSubgroup (Gamma k)) (ht : 1 ≤ t)
    (hs : shapeUnion S = marks b) (hw : ∀ i, 0 ≤ w i) :
    typedWindow (demands b K t) (mappedShapes K S) w / volume b K t ≤
      typedDensity (mappedShapes K S) w ∧
    typedDensity (mappedShapes K S) w ≤
      typedWindow (demands b K t) (mappedShapes K S) w / volume b K (t-1) := by
  letI := gamma_quotient_fg K
  have he : (layer b K (t-1)).Nonempty := card_pos.mp (volume_pos b K (t-1))
  have hn : (shapeUnion (mappedShapes K S)).Nonempty := by
    rw [mapped_union K hs]
    exact shape_nonempty b K
  have h := weighted_window hw hn he
  rw [mapped_union K hs] at h
  unfold volume
  rw [← demand_sub_shape b K t ht]
  exact h

theorem weighted_transfer (b : Fin k) (ht : k-1 < t) (h : SameTable t K J)
    (hs : shapeUnion S = marks b) (hw : ∀ i, 0 ≤ w i) :
    typedDensity (mappedShapes K S) w ≤ (t : ℝ) / ((t:ℝ) - ((k-1:ℕ):ℝ)) *
      typedDensity (mappedShapes J S) w := by
  have ht' : 1 ≤ t := by omega
  have hu := (weighted_interval b K ht' hs hw).2
  have hl := (weighted_interval b J ht' hs hw).1
  obtain ⟨_,hv,_⟩ := table_data b ht' h
  rw [← typed_table_window b ht' h hs hw, ← hv] at hl
  have hd := growth_ratio b K t ht
  have hp : 0 < (volume b K t : ℝ) := Nat.cast_pos.mpr (volume_pos b K t)
  have hq : 0 < (volume b K (t-1) : ℝ) := Nat.cast_pos.mpr (volume_pos b K (t-1))
  have hn : (shapeUnion (mappedShapes J S)).Nonempty := by
    rw [mapped_union J hs]
    exact shape_nonempty b J
  let c := typedWindow (demands b K t) (mappedShapes K S) w
  refine hu.trans ?_
  calc
    c / volume b K (t-1) = (volume b K t : ℝ) / volume b K (t-1) * (c / volume b K t) := by
      rw [div_mul_eq_mul_div,mul_div_cancel₀ _ hp.ne']
    _ ≤ (volume b K t : ℝ) / volume b K (t-1) * typedDensity (mappedShapes J S) w :=
      mul_le_mul_of_nonneg_left hl (div_pos hp hq).le
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (weighted_nonneg hw hn)

theorem weighted_compare (b : Fin k) (ht : k-1 < t) (h : SameTable t K J)
    (hs : shapeUnion S = marks b) (hw : ∀ i, 0 ≤ w i) :
    typedDensity (mappedShapes K S) w ≤ (t : ℝ) / ((t:ℝ) - ((k-1:ℕ):ℝ)) *
      typedDensity (mappedShapes J S) w ∧
    typedDensity (mappedShapes J S) w ≤ (t : ℝ) / ((t:ℝ) - ((k-1:ℕ):ℝ)) *
      typedDensity (mappedShapes K S) w ∧
    (typedDensity (mappedShapes K S) w = 0 ↔ typedDensity (mappedShapes J S) w = 0) := by
  have hl := weighted_transfer b ht h hs hw
  have hr := weighted_transfer b ht (K := J) (J := K) (fun a ha => (h a ha).symm) hs hw
  have hn (L : AddSubgroup (Gamma k)) : 0 ≤ typedDensity (mappedShapes L S) w := by
    apply weighted_nonneg hw
    rw [mapped_union L hs]
    exact shape_nonempty b L
  refine ⟨hl,hr,fun hK => le_antisymm ?_ (hn J),fun hJ => le_antisymm ?_ (hn K)⟩
  · simpa only [hK,mul_zero] using hr
  · simpa only [hJ,mul_zero] using hl

end CoveringTheory
