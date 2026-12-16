import CoveringTheory.ScheduleDefs
import CoveringTheory.Transfer

namespace CoveringTheory
variable {k : ℕ} {K J : AddSubgroup (Gamma k)}

theorem gamma_finite (k : ℕ) : Module.Finite ℤ (Gamma k) :=
  Module.Finite.iff_addGroup_fg.mpr (gamma_fg k)

theorem gamma_free (k : ℕ) : Module.Free ℤ (Gamma k) := by
  change Module.Free ℤ (zeroSum k).toIntSubmodule
  infer_instance

theorem quotient_rank (h : J ≤ K) :
    Module.finrank ℤ (K.map (QuotientAddGroup.mk' J)) + Module.finrank ℤ J =
      Module.finrank ℤ K := by
  letI := gamma_finite k
  letI := lattice_finite K
  let p := QuotientAddGroup.mk' J
  let f := (p.comp K.subtype).toIntLinearMap
  have he : Module.finrank ℤ (K.map p) = Module.finrank ℤ (LinearMap.range f) := by
    have hr : K.map p = (LinearMap.range f).toAddSubgroup := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,hx⟩,rfl⟩
      · rintro ⟨x,rfl⟩
        exact ⟨x.val,x.property,rfl⟩
    rw [hr]
    rfl
  have hk : Module.finrank ℤ J = Module.finrank ℤ (LinearMap.ker f) := by
    let u : J →+ LinearMap.ker f :=
      { toFun := fun x => ⟨⟨x.val,h x.property⟩,QuotientAddGroup.eq_zero_iff _ |>.mpr x.property⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hu : Function.Bijective u := by
      constructor
      · intro x y hxy
        exact Subtype.ext (congrArg (fun z : LinearMap.ker f => z.val.val) hxy)
      · intro x
        exact ⟨⟨x.val.val, (QuotientAddGroup.eq_zero_iff _).mp x.property⟩, rfl⟩
    exact (AddEquiv.ofBijective u hu).toIntLinearEquiv.finrank_eq
  rw [he, hk, ← f.quotKerEquivRange.finrank_eq]
  exact (LinearMap.ker f).finrank_quotient_add_finrank

theorem quotient_free_of_kernel (Q : Gamma k →+ RowSpace k) :
    Module.Free ℤ (Gamma k ⧸ Q.ker) := by
  letI := gamma_finite k
  letI : Module.Finite ℤ (Gamma k ⧸ Q.ker) := by
    exact Module.Finite.of_surjective (QuotientAddGroup.mk' Q.ker).toIntLinearMap
      (QuotientAddGroup.mk'_surjective Q.ker)
  let p := QuotientAddGroup.kerLift Q
  letI : NoZeroSMulDivisors ℤ (Gamma k ⧸ Q.ker) := by
    constructor
    intro z x h
    by_cases hz : z = 0
    · exact Or.inl hz
    right
    apply QuotientAddGroup.kerLift_injective Q
    rw [map_zero]
    exact (smul_eq_zero.mp (show z • p x = 0 by rw [← map_zsmul, h, map_zero])).resolve_left hz
  infer_instance

end CoveringTheory
