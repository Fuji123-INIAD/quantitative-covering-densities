import CoveringTheory.TableIntervalSearch

namespace CoveringTheory
open Finset

theorem tableSteps_eq (k : ℕ) (e : ℚ) :
    tableSteps k e = elementarySteps k ((e:ℝ)/2) := by
  have he (q : ℚ) : ⌈q⌉₊ = ⌈(q:ℝ)⌉₊ := by
    apply le_antisymm
    · rw [Nat.ceil_le]
      exact_mod_cast Nat.le_ceil (q:ℝ)
    · rw [Nat.ceil_le]
      exact_mod_cast Nat.le_ceil q
  rw [tableSteps, elementarySteps, he]
  push_cast
  rfl

variable {k : ℕ} (b : Fin k)

theorem table_incidence (K : AddSubgroup (Gamma k)) : 1 / (k:ℝ) ≤ freq b K := by
  have h : (shape b K).card ≤ k := by
    classical
    rw [shape, marks, image_image]
    exact card_image_le.trans (by simp)
  exact (one_div_le_one_div_of_le (Nat.cast_pos.mpr (card_pos.mpr (shape_nonempty b K)))
    (Nat.cast_le.mpr h)).trans (density_incidence (shape_nonempty b K))

theorem table_width {t : ℕ} (K : AddSubgroup (Gamma k)) {δ : ℝ}
    (hk : 2 ≤ k) (hδ : 0 < δ) (ht : t = elementarySteps k δ) :
    min 1 ((winCount b K t:ℝ) / volume b K (t-1)) -
      max (1 / (k:ℝ)) ((winCount b K t:ℝ) / volume b K t) ≤ δ := by
  subst t
  have h := elementary_interval b K _ (steps_gt hk hδ)
  have hr := interval_compare (b := winCount b K (elementarySteps k δ))
    (volume_pos b K (elementarySteps k δ)) (volume_pos b K (elementarySteps k δ-1))
    le_rfl le_rfl (h.2.trans (steps_ratio hk hδ))
  refine le_trans (sub_le_sub (min_le_right _ _) (le_max_right _ _)) ?_
  have hu := mul_le_mul_of_nonneg_left (h.1.1.trans (freq_le_one b K)) hδ.le
  linarith only [hr,hu]

theorem table_common {K J : AddSubgroup (Gamma k)} {t : ℕ} (ht : 1 ≤ t)
    (h : SameTable t K J) :
    freq b K ∈ Set.Icc (max (1 / (k:ℝ)) ((winCount b J t:ℝ) / volume b J t))
      (min 1 ((winCount b J t:ℝ) / volume b J (t-1))) := by
  obtain ⟨hi,ho,hc⟩ := table_data b ht h
  rw [← hi, ← ho, ← hc]
  obtain ⟨hl,hu⟩ := marked_interval b K t ht
  exact ⟨max_le (table_incidence b K) hl, le_min (freq_le_one b K) hu⟩

theorem tableInterval_law (x : Bool) (hk : 2 ≤ k) : IntervalLaw b x (tableInterval b x) := by
  intro e he S _
  have he' : 0 < (e:ℝ)/2 := by positivity
  have ht : 1 ≤ tableSteps k e := by
    rw [tableSteps_eq]
    have := steps_gt hk he'
    omega
  rw [tableInterval_eq]
  refine ⟨le_max_left _ _,min_le_left _ _,?_,?_⟩
  · dsimp only
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact table_width b (presented x S) hk he' (tableSteps_eq k e)
  · intro K hK
    have h : SameTable (tableSteps k e) K (presented x S) := fun a ha =>
      hK _ ((mem_words b _ a).mpr ha)
    dsimp only
    push_cast
    exact table_common b ht h

end CoveringTheory
