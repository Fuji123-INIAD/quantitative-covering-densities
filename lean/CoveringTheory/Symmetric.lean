import CoveringTheory.Folner
import Mathlib.Analysis.SpecificLimits.Basic

namespace CoveringTheory
open Finset Filter
open scoped symmDiff

def symInterval (n : ℕ) := Icc (-(n:ℤ)) (n:ℤ)

theorem symInterval_card (n : ℕ) : (symInterval n).card = 2*n+1 := by
  rw [symInterval, Int.card_Icc]
  omega

theorem symInterval_boundary (n : ℕ) (a : ℤ) :
    ((symInterval n).image (fun x => a+x) ∆ symInterval n).card ≤ 4 * a.natAbs := by
  let E := (symInterval n).image (fun x => a+x)
  let F := symInterval n
  have hu : E ∪ F ⊆ symInterval (n+a.natAbs) := by
    intro x hx
    simp only [E,F,symInterval,mem_union,mem_Icc,mem_image] at hx ⊢
    rcases hx with ⟨y,hy,rfl⟩ | h <;> omega
  have he : E.card = 2*n+1 :=
    (card_image_of_injective _ (add_right_injective a)).trans (symInterval_card n)
  have hf : F.card = 2*n+1 := symInterval_card _
  have hc := card_le_card hu
  rw [symInterval_card] at hc
  have h := card_union_add_card_inter E F
  have h1 := card_sdiff_add_card_inter E F
  have h2 := card_sdiff_add_card_inter F E
  rw [inter_comm] at h2
  exact (card_union_le (E \ F) (F \ E)).trans (by omega)

theorem symInterval_folner : Folner symInterval := by
  refine ⟨fun n => card_pos.mp (by rw [symInterval_card]; omega),fun a => ?_⟩
  apply squeeze_zero (fun _ => by positivity) _
    ((tendsto_const_div_atTop_nhds_zero_nat ((4*a.natAbs:ℕ):ℝ)).comp
      (show Tendsto (fun n => 2*n+1) atTop atTop from
        tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id))
  intro n
  rw [symInterval_card]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (symInterval_boundary n a)) (by positivity)

def Dominates (T : Finset ℤ) (C : Set ℤ) : Prop :=
  ∀ x, x ∈ C ∨ ∃ t ∈ T, x - t ∈ C

noncomputable def dominationRatio (T : Finset ℤ) : ℝ :=
  sInf {r | ∃ C : Set ℤ, Dominates T C ∧ r = lowerDensity symInterval C}

theorem symmetric_density {S : Finset ℤ} (hs : S.Nonempty) :
    sInf {r | ∃ C : Set ℤ, SetCover S C ∧ r = lowerDensity symInterval C} = density S := by
  letI : AddGroup.FG ℤ := Module.Finite.iff_addGroup_fg.mp inferInstance
  exact folner_density symInterval_folner hs

theorem domination_density {S : Finset ℤ} (h : 0 ∈ S) :
    dominationRatio (S.erase 0) = density S := by
  rw [← symmetric_density ⟨_,h⟩]
  have he (C : Set ℤ) : Dominates (S.erase 0) C ↔ SetCover S C := by
    constructor
    · intro hc x
      rcases hc x with hx | ⟨t,ht,hx⟩
      · exact ⟨0,h,by simpa using hx⟩
      · exact ⟨t,mem_of_mem_erase ht,hx⟩
    · intro hc x
      obtain ⟨s,hs,hx⟩ := hc x
      by_cases hz : s = 0
      · exact Or.inl (by simpa [hz] using hx)
      · exact Or.inr ⟨s,mem_erase.mpr ⟨hz,hs⟩,hx⟩
  simp only [dominationRatio,he]

end CoveringTheory
