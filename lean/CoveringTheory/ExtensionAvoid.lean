import CoveringTheory.ExtensionSpace
import Mathlib.GroupTheory.CosetCover

/-! Enlarge rational subspaces one dimension at a time preserving a finite
list of intersection constraints. -/
namespace CoveringTheory
open Finset
open scoped Classical

variable {k j : ℕ} {E : Submodule ℚ (Fin k → ℚ)}

theorem avoid_subspaces (H : Submodule ℚ (Fin k → ℚ))
    (P : Finset (Submodule ℚ (Fin k → ℚ)))
    (h : ∀ B ∈ P, Module.finrank ℚ B < Module.finrank ℚ H) :
    ∃ x ∈ H, ∀ B ∈ P, x ∉ B := by
  let s := P.image fun B => B.comap H.subtype
  have hs : ⊤ ∉ s := by
    intro ht
    obtain ⟨B,hb,he⟩ := mem_image.mp ht
    have hle : H ≤ B := by
      intro x hx
      have : (⟨x,hx⟩ : H) ∈ B.comap H.subtype := he.symm ▸ Submodule.mem_top
      exact this
    exact (not_le.mpr (h B hb)) (Submodule.finrank_mono hle)
  by_contra! hn
  apply Subspace.biUnion_ne_univ_of_top_nmem hs
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨B,hb,hx⟩ := hn x.val x.property
  exact Set.mem_iUnion₂.mpr ⟨_,mem_image_of_mem _ hb,hx⟩

theorem extend_space_step (hE : E ≤ rowAmbient k)
    (hj : j ≤ k-1) (he : Module.finrank ℚ E < j)
    (S : Finset (Submodule ℚ (Fin k → ℚ)))
    (hs : ∀ B ∈ S, j + Module.finrank ℚ B ≤ k-1 + Module.finrank ℚ ↥(E ⊓ B)) :
    ∃ V ≤ rowAmbient k, E ≤ V ∧ Module.finrank ℚ V = Module.finrank ℚ E + 1 ∧
      ∀ B ∈ S, V ⊓ B = E ⊓ B := by
  let P := insert E (S.image (fun B => E ⊔ B))
  have hP : ∀ B ∈ P, Module.finrank ℚ B < Module.finrank ℚ (rowAmbient k) := by
    rw [rowAmbient_rank (by omega)]
    intro B hb
    rcases mem_insert.mp hb with rfl | hb
    · omega
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
    have hh := Submodule.finrank_sup_add_finrank_inf_eq E A
    have := hs A ha
    omega
  obtain ⟨x,hx,hout⟩ := avoid_subspaces (rowAmbient k) P hP
  have hne := hout E (mem_insert_self _ _)
  let V := E ⊔ Submodule.span ℚ {x}
  have hr := rank_add_vector E hne
  refine ⟨V,sup_le hE ((Submodule.span_singleton_le_iff_mem _ _).mpr hx),le_sup_left,hr,?_⟩
  intro B hb
  have hn := hout (E ⊔ B) (mem_insert_of_mem (mem_image_of_mem (fun B => E ⊔ B) hb))
  have hr' := rank_add_vector (E ⊔ B) hn
  have hv : V ⊔ B = (E ⊔ B) ⊔ Submodule.span ℚ {x} := sup_right_comm _ _ _
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq E B
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq V B
  rw [hv,hr'] at h₂
  symm
  apply Submodule.eq_of_le_of_finrank_eq (inf_le_inf_right _ le_sup_left)
  unfold V at *
  omega

theorem extend_space (hE : E ≤ rowAmbient k)
    (hj : j ≤ k-1) (he : Module.finrank ℚ E ≤ j)
    (S : Finset (Submodule ℚ (Fin k → ℚ)))
    (hs : ∀ B ∈ S, j + Module.finrank ℚ B ≤ k-1 + Module.finrank ℚ ↥(E ⊓ B)) :
    ∃ V ≤ rowAmbient k, E ≤ V ∧ Module.finrank ℚ V = j ∧
      ∀ B ∈ S, V ⊓ B = E ⊓ B := by
  induction d : j - Module.finrank ℚ E generalizing E with
  | zero => exact ⟨E,hE,le_rfl,by omega,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨W,hw,hle,hr,hit⟩ := extend_space_step hE hj (by omega) S hs
    have hs' : ∀ B ∈ S, j + Module.finrank ℚ B ≤ k-1 + Module.finrank ℚ ↥(W ⊓ B) := by
      intro B hb
      rw [hit B hb]
      exact hs B hb
    obtain ⟨V,hv,hvw,hev,hv'⟩ := ih hw (by omega) hs' (by omega)
    exact ⟨V,hv,hle.trans hvw,hev,fun B hb => (hv' B hb).trans (hit B hb)⟩

end CoveringTheory
