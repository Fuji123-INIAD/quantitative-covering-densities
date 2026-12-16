import CoveringTheory.ExtensionAvoid

namespace CoveringTheory
open Finset
open scoped Classical
variable {k j : ℕ} {E : Submodule ℚ (Fin k → ℚ)}

/-- Finite membership tests are further intersection constraints with lines. -/
theorem extend_rational (hE : E ≤ rowAmbient k) (hj : j < k-1)
    (he : Module.finrank ℚ E ≤ j)
    (F : Finset (Gamma k)) (S : Finset (Submodule ℚ (Fin k → ℚ)))
    (hs : ∀ B ∈ S, j + Module.finrank ℚ B ≤ k-1 + Module.finrank ℚ ↥(E ⊓ B)) :
    ∃ V ≤ rowAmbient k, E ≤ V ∧ Module.finrank ℚ V = j ∧
      (∀ a ∈ F, ratRow a ∈ V → ratRow a ∈ E) ∧ ∀ B ∈ S, V ⊓ B = E ⊓ B := by
  let line := fun a : Gamma k => Submodule.span ℚ {ratRow a}
  have hdim (a : Gamma k) : Module.finrank ℚ (line a) ≤ 1 := by
    unfold line
    by_cases h : ratRow a = 0
    · rw [h, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
      decide
    exact (finrank_span_singleton h).le
  have hh : ∀ B ∈ S ∪ F.image line,
      j + Module.finrank ℚ B ≤ k-1 + Module.finrank ℚ ↥(E ⊓ B) := by
    intro B hb
    rcases mem_union.mp hb with hb | hb
    · exact hs B hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp hb
    have := hdim a
    omega
  obtain ⟨V,hv,hle,hr,hit⟩ := extend_space hE hj.le he (S ∪ F.image line) hh
  refine ⟨V,hv,hle,hr,?_,fun B hb => hit B (mem_union_left _ hb)⟩
  intro a ha h
  have hm : ratRow a ∈ V ⊓ line a := ⟨h,Submodule.subset_span (Set.mem_singleton _)⟩
  rw [hit _ (mem_union_right _ (mem_image_of_mem line ha))] at hm
  exact hm.1

theorem extend_X {K : AddSubgroup (Gamma k)} (hj : j < k-1)
    (hk : K ∈ familyX k j) (F : Finset (Gamma k)) :
    ∃ L ∈ familyX k j, K ≤ L ∧ relationRank L = j ∧ ∀ a ∈ F, a ∈ L → a ∈ K := by
  obtain ⟨V,hv,hle,hr,ht,_⟩ := extend_rational (span_le_ambient (K : Set (Gamma k)))
    hj hk.2.2 (extensionTests F) ∅ (by simp)
  have hL : relationRank (rowLattice V) = j := by
    rw [relationRank, span_rowLattice hv, hr]
  have hback : ∀ a ∈ extensionTests F, a ∈ rowLattice V → a ∈ K := by
    intro a ha h
    exact hk.1 (mem_hull.mpr (ht a ha (mem_rowLattice.mp h)))
  have hfor : K ≤ rowLattice V := by
    intro a ha
    exact mem_rowLattice.mpr (hle (Submodule.subset_span ⟨a,ha,rfl⟩))
  exact ⟨rowLattice V, ⟨rowLattice_saturated V, extension_root hk.2.1 hback, hL.le⟩,
    hfor,hL,fun a ha => hback a (mem_union_left _ ha)⟩

end CoveringTheory
