import CoveringTheory.MenuSpec

/-! A finite list of possible next relations above a certified low point.
Adding one row gives a strict extension in either family. Saturation also
guarantees that its rank increases by exactly one. -/
namespace CoveringTheory
open Finset
attribute [local instance] presentMem presentValid

variable {k : ℕ} {b : Fin k} {x : Bool} {j : ℕ} {P : RowTests k}
  {r : IntervalData k} {α ρ ε : ℚ} {a : Gamma k}

def nextRows (b : Fin k) (x : Bool) (j : ℕ) (ε : ℚ) (P : RowTests k) : RowTests k :=
  (tableRows b ε).filter fun a =>
    a ∉ presented x P ∧ presented x (insert a P) ∈ ambientFamily k x j

theorem presented_insert_le {K : AddSubgroup (Gamma k)} (h : x = true → Saturated K) :
    presented x (insert a P) ≤ K ↔ a ∈ K ∧ presented x P ≤ K := by
  rw [presented_le h, presented_le h, forall_mem_insert]

theorem next_rows_sound (ha : a ∈ nextRows b x j ε P) :
    a ∈ tableRows b ε ∧ a ∉ presented x P ∧
      presented x (insert a P) ∈ ambientFamily k x j ∧
      presented x P < presented x (insert a P) := by
  obtain ⟨ht,hn,hv⟩ := mem_filter.mp ha
  have hs := (presented_insert_le (a := a) (P := P)
    (presented_sat x (insert a P))).mp le_rfl
  exact ⟨ht,hn,hv,lt_of_le_of_ne hs.2 (fun he => hn (he.symm ▸ hs.1))⟩

theorem next_rows_X (ha : a ∈ nextRows b true j ε P) :
    relationRank (presented true (insert a P)) = relationRank (presented true P) + 1 := by
  have hn := (next_rows_sound ha).2.1
  have hs := (presented_insert_le (a := a) (P := P)
    (presented_sat true (insert a P))).mp le_rfl
  have he : presented true (insert a P) = hull (insert a (presented true P : Set (Gamma k))) := by
    apply le_antisymm
    · exact (presented_insert_le (fun _ => hull_saturated _)).mpr
        ⟨subset_hull _ (Or.inl rfl), fun _ h => subset_hull _ (Or.inr h)⟩
    · exact (hull_mono (Set.insert_subset hs.1 hs.2)).trans
        (presented_sat true (insert a P) rfl)
  rw [he]
  exact rank_insert_hull (presented_sat true P rfl) hn

theorem next_rows_cover (hl : IntervalLaw b x r) (he : 0 < ε) (hd : ε < α - ρ)
    (hP : presented x P ∈ ambientFamily k x j) (hρ : freq b (presented x P) ≤ (ρ : ℝ))
    {K : AddSubgroup (Gamma k)} (hK : K ∈ ambientFamily k x j) (hle : presented x P ≤ K)
    (hh : (α : ℝ) ≤ freq b K) :
    ∃ a ∈ nextRows b x j ε P, presented x (insert a P) ≤ K := by
  have hdiff : ∃ a ∈ tableRows b ε, a ∈ K ∧ a ∉ presented x P := by
    by_contra! h
    have hr := (ambient_iff.mp hP).2.1
    have hw := (hl ε he P hr).2.2
    have hu := (hw.2 K (fun a ha => ⟨h a ha,fun h' => hle h'⟩)).2
    have hlo := (interval_self hl he hr).1
    have hq := hw.1
    have hs := (Rat.cast_lt (K := ℝ)).mpr hd
    have hw' := (Rat.cast_le (K := ℝ)).mpr hq
    rw [Rat.cast_sub] at hs
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] at hw'
    linarith only [hh,hρ,hu,hlo,hs,hw',Rat.cast_pos (K := ℝ) |>.mpr he]
  obtain ⟨a,ha,hak,han⟩ := hdiff
  obtain ⟨hs,hr,hj⟩ := ambient_iff.mp hK
  have h := (presented_insert_le (P := P) hs).mpr ⟨hak,hle⟩
  refine ⟨a,mem_filter.mpr ⟨ha,han,ambient_iff.mpr ?_⟩,h⟩
  exact ⟨presented_sat _ _,fun i l hil hi => hr i l hil (h hi),
    (membership_rank_mono h).trans hj⟩

end CoveringTheory
