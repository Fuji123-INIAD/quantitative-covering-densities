import CoveringTheory.Schedule
import CoveringTheory.Threshold

namespace CoveringTheory
open Finset

variable {k q : ℕ} [NeZero k] {K : AddSubgroup (Gamma k)} {ε B : ℝ}

omit [NeZero k] in
theorem freq_nonneg (base : Fin k) (K : AddSubgroup (Gamma k)) : 0 ≤ freq base K :=
  (div_nonneg zero_le_one (Nat.cast_nonneg _)).trans (density_incidence (shape_nonempty base K))

omit [NeZero k] in
theorem satTrunc_mono {C : ℝ} (h : C ≤ B) (K : AddSubgroup (Gamma k)) :
    satTrunc C K ≤ satTrunc B K :=
  hull_mono (fun _ ha => ⟨ha.1, ha.2.trans h⟩)

theorem schedule_error (a : ℕ → ℝ) (hk : K ∈ familyX k q)
    (he : 0 < ε) (ha : ∀ i, 1 ≤ i → i ≤ q → 0 < a i)
    (ht : ∀ i, 1 ≤ i → i ≤ q → (1+Real.sqrt 2 / a i)^i ≤ 1+ε)
    (hB : scheduleBound a q ≤ B) :
    freq 0 (satTrunc B K) ≤ freq 0 K ∧ freq 0 K ≤ (1+ε)*freq 0 (satTrunc B K) := by
  obtain ⟨J,_,hJ,h⟩ := schedule a hk ha
  refine ⟨freq_mono 0 (satTrunc_le B hk.1), ?_⟩
  refine le_trans (b := (1+ε)*freq 0 J) ?_
    (mul_le_mul_of_nonneg_left (freq_mono 0 (hJ.trans (satTrunc_mono hB K))) (by positivity))
  rcases h with rfl | ⟨hs,hl⟩
  · exact le_mul_of_one_le_left (freq_nonneg _ _) (le_add_of_nonneg_right he.le)
  · exact hl.trans (mul_le_mul_of_nonneg_right (ht _ hs (Nat.sub_le _ _)) (freq_nonneg _ _))

omit [NeZero k] in
theorem rank_zero_eq (h : relationRank K = 0) : K = ⊥ := by
  by_contra hn
  have hh := relationRank_strict saturated_bot (bot_lt_iff_ne_bot.mpr hn)
  rw [relationRank_bot, h] at hh
  exact lt_irrefl _ hh

theorem radius_zero (k : ℕ) [NeZero k] (he : 0 < ε) : radius k 0 ε = 0 := by
  have hz : (0:ℝ) ∈ goodRadii k 0 ε := by
    refine ⟨le_rfl, ?_⟩
    intro J hJ
    have h := rank_zero_eq (Nat.eq_zero_of_le_zero hJ.2.2)
    subst J
    exact (freq_mono 0 bot_le).trans
      (le_mul_of_one_le_left (freq_nonneg _ _) (le_add_of_nonneg_right he.le))
  exact le_antisymm (csInf_le (goodRadii_bdd k 0 ε) hz) (le_csInf ⟨_,hz⟩ fun _ h => h.1)

end CoveringTheory
