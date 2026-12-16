import CoveringTheory.TwoKernel
import CoveringTheory.FourDensity

namespace CoveringTheory
open Finset

variable (m : ℕ) [NeZero m]

def twoCenters : Finset (ZMod m) :=
  (range ((m + 1) / 2)).image fun n => ((2*n : ℕ) : ZMod m)

theorem two_cover : LocalCover univ ({0,1} : Finset (ZMod m)) (twoCenters m) := by
  intro z _
  have hl := z.val_lt
  have hc : ((2 * (z.val / 2) : ℕ) : ZMod m) ∈ twoCenters m :=
    mem_image_of_mem (fun n => ((2*n : ℕ) : ZMod m)) (mem_range.mpr (by omega))
  by_cases h : z.val = 2 * (z.val / 2)
  · refine ⟨0, by simp, ?_⟩
    rw [← h, ZMod.natCast_zmod_val] at hc
    rwa [sub_zero]
  · refine ⟨1, by simp, ?_⟩
    have h' : z = ((2 * (z.val / 2) : ℕ) : ZMod m) + 1 := by
      rw [← Nat.cast_succ, show (2 * (z.val / 2)).succ = z.val by omega,
        ZMod.natCast_zmod_val]
    rwa [h', add_sub_cancel_right]

theorem two_count {c : Finset (ZMod m)} (hc : LocalCover univ ({0,1} : Finset (ZMod m)) c) :
    (m+1)/2 ≤ c.card := by
  have h : (univ : Finset (ZMod m)).card ≤ (({0,1} : Finset (ZMod m)) ×ˢ c).card := by
    apply card_le_card_of_surjOn (fun w => w.1 + w.2)
    intro z hz
    obtain ⟨a,ha,he⟩ := hc z hz
    exact ⟨(a,_), mem_product.mpr ⟨ha,he⟩, add_sub_cancel _ _⟩
  rw [card_univ, ZMod.card, card_product] at h
  have h' : ({0,1} : Finset (ZMod m)).card ≤ 2 :=
    (card_insert_le _ _).trans_eq (by simp)
  have := h.trans (Nat.mul_le_mul_right _ h')
  omega

theorem two_window :
    window univ ({0,1} : Finset (ZMod m)) = (m+1)/2 ∧ (twoCenters m).card = (m+1)/2 := by
  have hs : ({0,1} : Finset (ZMod m)).Nonempty := ⟨0,by simp⟩
  obtain ⟨c,_,hc,he⟩ := window_attained univ hs
  have hl := two_count m hc
  have hu := window_le (two_cover m)
  have hb : (twoCenters m).card ≤ (m+1)/2 := card_image_le.trans_eq (card_range _)
  omega

theorem two_freq : freq 0 (twoKer m) = (((m + 1) / 2 : ℕ) : ℝ) / (m : ℝ) := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective (twoMap m) (twoMap_surjective m)
  unfold twoKer
  rw [freq_equiv_image 0 e]
  have h : (univ.image fun i => e (quotientMark (twoMap m).ker 0 i)) = {0,1} := by
    have hu : (univ : Finset (Fin 2)) = {0,1} := by decide
    have h0 : e (quotientMark (twoMap m).ker 0 0) = 0 := by
      change twoMap m (root 0 0) = 0
      simp [root, twoMap]
    have h1 : e (quotientMark (twoMap m).ker 0 1) = 1 := twoMap_root m
    simp [hu,h0,h1]
  rw [h, density_finite ⟨0,by simp⟩, (two_window m).1, ZMod.card]

theorem two_even (he : Even m) : freq 0 (twoKer m) = 1/2 := by
  rw [two_freq]
  have hn : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have h : 2 * ((m+1)/2) = m := by rw [Nat.even_iff] at he; omega
  rw [div_eq_div_iff hn.ne' (by norm_num : (2:ℝ) ≠ 0), mul_comm, one_mul]
  exact_mod_cast h

theorem two_odd (ho : Odd m) : freq 0 (twoKer m) = (1 + 1 / (m : ℝ)) * (1/2) := by
  rw [two_freq]
  have hn : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have h : 2 * ((m+1)/2) = m+1 := by rw [Nat.odd_iff] at ho; omega
  have h' : 2 * (((m+1)/2 : ℕ) : ℝ) = (m : ℝ)+1 := by exact_mod_cast h
  field_simp
  rw [← h']
  ring

end CoveringTheory
