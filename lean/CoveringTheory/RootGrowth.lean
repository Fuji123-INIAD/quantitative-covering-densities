import CoveringTheory.ForestSupport
import CoveringTheory.DownsetCounting
import Mathlib.Data.Real.Archimedean

namespace CoveringTheory
open Finset

variable {k : ℕ} (base : Fin k) (K : AddSubgroup (Gamma k))

/-- One global normal form per coset, restricted to the ball. -/
theorem normal_bij (t : ℕ) :
    Set.BijOn (qSum K) ↑(cut (Normal (qSum K)) t) ↑(layer base K t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    exact (layer_iff_sum base K t _).mpr ⟨u,(mem_cut.mp hu).2,rfl⟩
  · intro u hu v hv he
    exact normal_unique (mem_cut.mp hu).1 (mem_cut.mp hv).1 he
  · intro q hq
    obtain ⟨v,hv,rfl⟩ := (layer_iff_sum base K t q).mp hq
    obtain ⟨u,hu,he⟩ := normal_exists _ (qSum_surjective K) (qSum K v)
    exact ⟨u,mem_cut.mpr ⟨hu,(normal_min hu he).trans hv⟩,he⟩

theorem normal_card (t : ℕ) : (cut (Normal (qSum K)) t).card = volume base K t := by
  classical
  have hb := normal_bij base K t
  have he : (cut (Normal (qSum K)) t).image (qSum K) = layer base K t := by
    apply Finset.coe_injective
    rw [coe_image]
    exact hb.image_eq
  rw [volume, ← he, card_image_of_injOn hb.injOn]

theorem volume_mono {s t : ℕ} (h : s ≤ t) : volume base K s ≤ volume base K t := by
  rw [← normal_card, ← normal_card]
  exact card_le_card (cut_mono _ h)

theorem volume_pos (t : ℕ) : 0 < volume base K t := by
  rw [← normal_card]
  exact card_pos.mpr ⟨0, mem_cut.mpr ⟨normal_zero _, by simp [degree]⟩⟩

theorem growth_add (t : ℕ) (ht : 1 ≤ t) :
    t * volume base K t + (k - 1) ≤ t * volume base K (t - 1) + (k - 1) * volume base K t := by
  rw [← normal_card, ← normal_card]
  exact downset_growth _ _ _ ht (normal_zero _)
    (normal_down (qSum K) (qSum_add K)) (normal_support K)

/-- REV3, loc:growth-strong. Both natural differences are exact. -/
theorem growth_strong (t : ℕ) (ht : 1 ≤ t) :
    t * (volume base K t - volume base K (t - 1)) ≤ (k - 1) * (volume base K t - 1) := by
  have hm := volume_mono base K (Nat.sub_le t 1)
  have hp := volume_pos base K t
  have a := congrArg (t * ·) (Nat.sub_add_cancel hm)
  have b := congrArg ((k - 1) * ·) (Nat.sub_add_cancel (show 1 ≤ volume base K t from hp))
  simp only [Nat.mul_add, Nat.mul_one] at a b
  have h := growth_add base K t ht
  omega

/-- REV3, loc:growth. The denominator uses the number of formal marks. -/
theorem growth_ratio (t : ℕ) (ht : k - 1 < t) :
    (volume base K t : ℝ) / volume base K (t - 1) ≤
      (t : ℝ) / ((t : ℝ) - ((k - 1 : ℕ) : ℝ)) := by
  rw [← Nat.cast_sub ht.le]
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr (volume_pos base K (t - 1)))
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht))).mpr
  have h := growth_add base K t (by omega)
  have h' : volume base K t * (t - (k - 1)) ≤ t * volume base K (t - 1) := by
    rw [Nat.mul_comm, Nat.sub_mul]
    omega
  exact_mod_cast h'

end CoveringTheory
