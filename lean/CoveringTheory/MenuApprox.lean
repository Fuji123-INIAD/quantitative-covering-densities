import CoveringTheory.MenuSpec
import CoveringTheory.IndependentPatterns

/-! Threshold menus from all patterns on one table. Compare subgroups by
generator membership and keep only the inclusion-minimal representatives. -/
namespace CoveringTheory
open Finset
attribute [local instance] presentLe
variable {k : ℕ} {b : Fin k} {x : Bool} {j : ℕ} {r : IntervalData k}
  {F : Finset (RowTests k)} {P S T : RowTests k} {α ε : ℚ}

def menuMinima (x : Bool) (F : Finset (RowTests k)) : Finset (RowTests k) :=
  F.filter fun S => ∀ T ∈ F, presented x T ≤ presented x S → T = S

theorem menu_minima_antichain (x : Bool) (F : Finset (RowTests k)) :
    IsAntichain (· ≤ ·) (presented x '' (menuMinima x F : Set (RowTests k))) := by
  rintro _ ⟨S,hS,rfl⟩ _ ⟨T,hT,rfl⟩ hne hle
  exact hne (congrArg (presented x) ((mem_filter.mp hT).2 S (mem_filter.mp hS).1 hle))

theorem menu_minima_cover (hf : F ⊆ fullPatterns x j P) (hs : S ∈ F) :
    ∃ T ∈ menuMinima x F, presented x T ≤ presented x S := by
  have hfin := F.finite_toSet.image (presented x)
  obtain ⟨K,hle,hK,hmin⟩ := hfin.exists_minimal_le (Set.mem_image_of_mem _ hs)
  obtain ⟨T,hT,rfl⟩ := hK
  refine ⟨T,mem_filter.mpr ⟨hT,?_⟩,hle⟩
  intro U hU hu
  exact full_unique (hf hU) (hf hT)
    (le_antisymm hu (hmin (Set.mem_image_of_mem _ hU) hu))

def menuCandidates (b : Fin k) (x : Bool) (j : ℕ) (r : IntervalData k) (α ε : ℚ) :=
  (enumeratePatterns x j (tableRows b ε)).filter fun S => α ≤ (r ε S).2

def approxMenu (b : Fin k) (x : Bool) (j : ℕ) (r : IntervalData k) (α ε : ℚ) :=
  menuMinima x (menuCandidates b x j r α ε)

theorem menu_candidate_valid (h : S ∈ menuCandidates b x j r α ε) :
    presented x S ∈ ambientFamily k x j :=
  by
    rw [menuCandidates,enumeratePatterns_eq] at h
    exact (full_sound (mem_filter.mp h).1).2.1

theorem menu_candidate_lower (hl : IntervalLaw b x r) (he : 0 < ε)
    (h : S ∈ menuCandidates b x j r α ε) :
    (α : ℝ) - ε < freq b (presented x S) := by
  have hr := (ambient_iff.mp (menu_candidate_valid h)).2.1
  have hw := (hl ε he S hr).2.2.1
  have hu : α - ε < (r ε S).1 := by linarith only [hw,he,(mem_filter.mp h).2]
  have hu' := (Rat.cast_lt (K := ℝ)).mpr hu
  rw [Rat.cast_sub] at hu'
  exact hu'.trans_le (interval_self hl he hr).1

theorem menu_candidate_cover (hl : IntervalLaw b x r) (he : 0 < ε)
    {K : AddSubgroup (Gamma k)} (hK : K ∈ ambientFamily k x j) (h : (α : ℝ) ≤ freq b K) :
    ∃ S ∈ menuCandidates b x j r α ε, presented x S ≤ K := by
  obtain ⟨S,hs,hm,hle⟩ := full_cover (tableRows b ε) hK
  obtain ⟨_,hv,hm'⟩ := full_sound hs
  have hr := (ambient_iff.mp hv).2.1
  have hi := (hl ε he S hr).2.2.2 K (fun a ha => (hm a ha).symm.trans (hm' a ha))
  rw [menuCandidates,enumeratePatterns_eq]
  exact ⟨S,mem_filter.mpr ⟨hs,Rat.cast_le.mp (h.trans hi.2)⟩,hle⟩

theorem approx_menu (hl : IntervalLaw b x r) (j : ℕ) (α : ℚ) (he : 0 < ε) :
    ApproxMenu b x j α ε (approxMenu b x j r α ε) := by
  refine ⟨fun _ hs => menu_candidate_valid (mem_filter.mp hs).1,
    menu_minima_antichain _ _, ?_⟩
  intro K hK
  constructor
  · intro h
    obtain ⟨S,hs,hle⟩ := menu_candidate_cover hl he hK h
    have hf : menuCandidates b x j r α ε ⊆ fullPatterns x j (tableRows b ε) := by
      rw [menuCandidates,enumeratePatterns_eq]
      exact filter_subset _ _
    obtain ⟨T,ht,hTS⟩ := menu_minima_cover hf hs
    exact ⟨T,ht,hTS.trans hle⟩
  · rintro ⟨S,hs,hle⟩
    exact (menu_candidate_lower hl he (mem_filter.mp hs).1).trans_le (freq_mono b hle)

end CoveringTheory
