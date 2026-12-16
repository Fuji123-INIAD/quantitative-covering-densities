import CoveringTheory.HBlockEnergy
import CoveringTheory.HBlockArith
import CoveringTheory.HBlockSegment

/-! Clusters of consecutive gaps. The counts and segment lengths remain
integral until the weighted cluster inequalities are applied. -/
namespace CoveringTheory
open Finset

variable {B : ℤ → ℕ} {k n : ℕ} {σ w : ℝ} {u v : ℤ}

theorem h_score_rewrite (huv : u ≤ v) :
    (0 ≤ ∑ z ∈ Ico u v, hEnergy k σ w (B z)) ↔
      σ * ((v-u : ℤ) : ℝ) ≤ ((∑ z ∈ Ico u v, hStart (B z) : ℤ) : ℝ) +
        w * (((∑ z ∈ Ico u v, hExtra k (B z) : ℤ) : ℝ) -
          ((∑ z ∈ Ico u v, hOne (B z) : ℤ) : ℝ)) := by
  have he : ((Ico u v).card : ℝ) = ((v-u : ℤ) : ℝ) := by
    rw [Int.card_Ico, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr huv)]
  simp only [hEnergy, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul, he, Int.cast_sum, sub_nonneg, mul_comm σ]

theorem h_score_one (h : HGap B k n) (hr : HRate k n σ w)
    (hu : 0 < B u) (hv : 0 < B v) (huv : u ≤ v)
    (t : ℤ) (ht : 0 ≤ t) (hlen : v-u = (k:ℤ)*n+1+t)
    (hj : t ≤ ∑ z ∈ Ico u v, hOne (B z))
    (hx : t ≤ ∑ z ∈ Ico u v, hExtra k (B z))
    (hp : 1 ≤ ∑ z ∈ Ico u v, hDef k (B z)) :
    0 ≤ ∑ z ∈ Ico u v, hEnergy k σ w (B z) := by
  have hs := h_sum_bound k B (Ico u v)
  rw [h_segment_def h hu hv huv, hlen] at hs hp
  rw [h_score_rewrite huv, hlen, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_one,
    Int.cast_natCast, Int.cast_natCast]
  apply h_cluster_one hr
  · exact_mod_cast ht
  · exact_mod_cast hj
  · exact_mod_cast hx
  · exact_mod_cast hs
  · exact_mod_cast hp
  · exact_mod_cast (show (∑ z ∈ Ico u v, hStart (B z)) ≤ (n:ℤ) ∨
      (n:ℤ)+1 ≤ ∑ z ∈ Ico u v, hStart (B z) by omega)
  · exact_mod_cast (show (∑ z ∈ Ico u v, hOne (B z)) = 0 ∨
      1 ≤ ∑ z ∈ Ico u v, hOne (B z) by omega)

theorem h_score_two (h : HGap B k n) (hr : HRate k n σ w)
    (hu : 0 < B u) (hv : 0 < B v) (huv : u ≤ v)
    (hlen : v-u = 2*(k:ℤ)*n-k+2)
    (hj : 1 ≤ ∑ z ∈ Ico u v, hOne (B z))
    (hx : 1 ≤ ∑ z ∈ Ico u v, hExtra k (B z)) :
    0 ≤ ∑ z ∈ Ico u v, hEnergy k σ w (B z) := by
  have hs := h_sum_bound k B (Ico u v)
  rw [h_segment_def h hu hv huv, hlen] at hs
  rw [h_score_rewrite huv, hlen, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast, Int.cast_natCast]
  apply h_cluster_two hr
  · exact_mod_cast hj
  · exact_mod_cast hx
  · exact_mod_cast hs
  · exact_mod_cast (show (∑ z ∈ Ico u v, hStart (B z)) ≤ 2*(n:ℤ)-1 ∨
      2*(n:ℤ) ≤ ∑ z ∈ Ico u v, hStart (B z) by omega)

end CoveringTheory
