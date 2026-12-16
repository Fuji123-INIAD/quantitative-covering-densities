import CoveringTheory.Model
import CoveringTheory.ModelRank
import CoveringTheory.Independent
import CoveringTheory.AffineModel

namespace CoveringTheory
open Finset
open scoped Classical
variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℚ V]
  {k : ℕ}

theorem config_density [AddGroup.FG G] [DecidableEq G] (s : Fin k → G) (b : Fin k) :
    freq b (configMap s).ker = density (univ.image s) := by
  letI : DecidablePred (· ∈ (configMap s).ker) := fun _ => Classical.propDecidable _
  let p := QuotientAddGroup.kerLift (configMap s)
  rw [freq, ← ambient p (QuotientAddGroup.kerLift_injective _) (shape_nonempty _ _)]
  have he : (shape b (configMap s).ker).image p =
      (univ.image s).image (fun x => x + -s b) := by
    rw [shape,marks,image_image,image_image,image_image]
    apply image_congr
    intro i _
    exact (config_root s i b).trans (sub_eq_add_neg _ _)
  rw [he,density_translate]

theorem difference_rank [DecidableEq G] (s : Fin k → G) (b : Fin k) :
    Module.finrank ℤ (diffGroup (univ.image s)) + relationRank (configMap s).ker = k - 1 := by
  rw [← config_range s b,
    ← (QuotientAddGroup.quotientKerEquivRange (configMap s)).toIntLinearEquiv.finrank_eq]
  exact model_rank b _

theorem affine_rank [Module.Free ℤ G] [Module.Finite ℤ G]
    (s : Fin k → G) (b : Fin k) {j : G →+ V} (hj : Function.Injective j) :
    Module.finrank ℚ (differenceSpan b (j ∘ s)) + relationRank (configMap s).ker = k - 1 := by
  let H := (configMap s).range
  letI := lattice_free H
  letI := lattice_finite H
  let e := Module.finBasis ℤ H
  let f := j.comp H.subtype
  have hf : Function.Injective f := hj.comp H.subtype_injective
  have hspan : differenceSpan b (j ∘ s) =
      Submodule.span ℚ (Set.range fun i => f (e i)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      let y : H := ⟨s i - s b, _,config_root s i b⟩
      simp only [Function.comp_apply,← map_sub]
      change f y ∈ _
      rw [← e.sum_repr y,map_sum]
      apply Submodule.sum_mem
      intro l _
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change j (e i).val ∈ _
      obtain ⟨x,hx⟩ := (e i).property
      rw [← hx,← root_expansion b x,map_sum,map_sum]
      apply Submodule.sum_mem
      intro l _
      rw [map_zsmul,config_root,map_zsmul,map_sub,← Int.cast_smul_eq_zsmul ℚ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l))
  rw [hspan,finrank_span_eq_card (basis_rat_independent e f hf),Fintype.card_fin]
  have h := difference_rank s b
  rw [← config_range s b] at h
  exact h

theorem normalized_bounds [DecidableEq G] [AddGroup.FG G] {S : Finset G}
    [Module.Free ℤ (diffGroup S)] (hs : S.Nonempty) :
    1 / (S.card : ℝ) ≤ density S ∧
    density S ≤ 1 / ((Module.finrank ℤ (diffGroup S) : ℝ) + 1) := by
  refine ⟨density_incidence hs,?_⟩
  letI : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  letI : AddGroup.FG (diffGroup S) := Module.Finite.iff_addGroup_fg.mp (lattice_finite _)
  obtain ⟨a,ha⟩ := hs
  rw [ambient_difference ha]
  exact independent_bound (normalized_zero ha) (normalized_generates ha)

end CoveringTheory
