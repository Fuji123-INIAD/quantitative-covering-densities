import CoveringTheory.ResidualRank
import CoveringTheory.Anisotropic

namespace CoveringTheory
open Finset
open scoped Classical

variable {k : ℕ}

theorem residual_marks (base : Fin k) {J K : AddSubgroup (Gamma k)} (h : J ≤ K)
    [DecidableEq ((Gamma k ⧸ J) ⧸ K.map (QuotientAddGroup.mk' J))] :
    density ((shape base J).image (QuotientAddGroup.mk' (K.map (QuotientAddGroup.mk' J)))) =
      freq base K := by
  let e := QuotientAddGroup.quotientQuotientEquivQuotient J K h
  rw [density_equiv e ((shape_nonempty base J).image _),freq,shape,shape,
    image_image,image_image]
  rfl

theorem shape_rep (base : Fin k) (J : AddSubgroup (Gamma k)) {x : Gamma k ⧸ J}
    (hx : x ∈ shape base J) : ∃ i, QuotientAddGroup.mk' J (mark base i) = x := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact ⟨i,rfl⟩

theorem shape_diameter (base : Fin k) (Q : Gamma k →+ RowSpace k)
    (hc : ∀ x, ‖Q x‖ ≤ rowLength x)
    {x y : Gamma k ⧸ Q.ker} (hx : x ∈ shape base Q.ker) (hy : y ∈ shape base Q.ker) :
    ‖QuotientAddGroup.kerLift Q (x-y)‖ ≤ Real.sqrt 2 := by
  obtain ⟨i,rfl⟩ := shape_rep _ _ hx
  obtain ⟨j,rfl⟩ := shape_rep _ _ hy
  rw [← map_sub,mark_sub_mark]
  change ‖Q (root i j)‖ ≤ _
  by_cases hij : i = j
  · subst j
    rw [← mark_sub_mark base,sub_self,map_zero,norm_zero]
    exact Real.sqrt_nonneg _
  exact (hc _).trans (by simp [rowLength,root_sqLength hij])

/-- The metric estimate needed when the residual test fails. The real
space for the last projection is the span of the residual lattice basis. -/
theorem residual_estimate {G ι : Type*} [AddCommGroup G] [Module.Free ℤ G] [Module.Finite ℤ G]
    {L : AddSubgroup G} [DecidableEq (G ⧸ L)] {T : Finset G} (hs : T.Nonempty)
    (f : G →+ RowSpace k) (hf : Function.Injective f) [Fintype ι] (e : Basis ι ℤ L)
    (hl : LinearIndependent ℝ (fun i => f (e i).val))
    (hd : ∀ x ∈ T, ∀ y ∈ T, ‖f (x-y)‖ ≤ Real.sqrt 2)
    {a : ℝ} (ha : 0 < a) (hm : ∀ t : L, t ≠ 0 → a ≤ ‖f t.val‖) :
    density (T.image (QuotientAddGroup.mk' L)) ≤
      (1+Real.sqrt 2/a)^Module.finrank ℤ L * density T := by
  let S := Submodule.span ℝ (Set.range (fun i => f (e i).val))
  let b : Basis ι ℝ S := Basis.span hl
  let g := f.comp L.subtype
  have hg (t : L) : g t ∈ S := by
    rw [← e.sum_repr t, map_sum]
    apply S.toAddSubgroup.sum_mem
    intro i _
    rw [map_zsmul]
    exact S.toAddSubgroup.zsmul_mem (Submodule.subset_span ⟨i,rfl⟩) _
  let j : L →+ S := { toFun t := ⟨g t,hg t⟩,
                       map_zero' := Subtype.ext (map_zero g),
                       map_add' := fun x y => Subtype.ext (map_add g x y) }
  have hj : Function.Injective j := by
    intro x y he
    exact Subtype.ext (hf (congrArg (fun v : S => v.val) he))
  have hjb (i : ι) : j (e i) = b i := Subtype.ext (Basis.span_apply hl i).symm
  let P := S.orthogonalProjection.toLinearMap.toAddMonoidHom.comp f
  have hp : Projects L j P :=
    fun t => Submodule.orthogonalProjection_mem_subspace_eq_self (j t)
  apply projection_scalar b e hj hjb hp hs
  intro t ht
  apply width_le_of_pairs _ hs
  intro x hx y hy
  have hδ : ‖P (x-y)‖ ≤ Real.sqrt 2 := by
    refine (S.orthogonalProjection.le_opNorm (f (x-y))).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) S.orthogonalProjection_norm_le).trans (hd x hx y hy)
  have hμ : a ≤ ‖j t‖ := hm t ht
  calc
    _ ≤ ‖P (x-y)‖ * ‖j t‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ (Real.sqrt 2 / a * ‖j t‖) * ‖j t‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact hδ.trans ((div_mul_cancel₀ (Real.sqrt 2) ha.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left hμ (by positivity)))
    _ = _ := by ring

end CoveringTheory
