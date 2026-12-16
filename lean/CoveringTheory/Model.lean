import CoveringTheory.Difference

namespace CoveringTheory
open Finset
open scoped Pointwise Classical
variable {G : Type*} [AddCommGroup G] {k : ℕ}

theorem root_expansion (b : Fin k) (x : Gamma k) :
    ∑ i, x.val i • root i b = x := by
  apply Subtype.ext
  change (zeroSum k).subtype (∑ i, x.val i • root i b) = x.val
  rw [map_sum]
  have he : ∑ i, x.val i = 0 := x.property
  simp only [map_zsmul, AddSubgroup.subtype_apply, root, smul_sub, sum_sub_distrib,
    ← sum_smul, he, zero_smul, sub_zero]
  funext j
  simp [sum_apply, Pi.smul_apply, unitRow,smul_ite]

theorem config_range [DecidableEq G] (s : Fin k → G) (b : Fin k) :
    (configMap s).range = diffGroup (univ.image s) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [← root_expansion b x,map_sum]
    apply AddSubgroup.sum_mem
    intro i _
    rw [map_zsmul,config_root]
    apply AddSubgroup.zsmul_mem
    apply AddSubgroup.subset_closure
    exact mem_sub.mpr ⟨_,mem_image_of_mem _ (mem_univ _),_,mem_image_of_mem _ (mem_univ _),rfl⟩
  · apply (AddSubgroup.closure_le _).mpr
    intro z hz
    obtain ⟨a,ha,c,hc,rfl⟩ := mem_sub.mp hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hc
    exact ⟨_,config_root s i j⟩

theorem config_injective (s : Fin k → G) :
    Function.Injective s ↔ RootAvoiding (configMap s).ker := by
  simp only [Function.Injective,RootAvoiding,AddMonoidHom.mem_ker,config_root,sub_eq_zero]
  exact ⟨fun h i j hn he => hn (h he),fun h i j he => by_contra fun hn => h i j hn he⟩

theorem config_saturated [Module.Free ℤ G] (s : Fin k → G) :
    Saturated (configMap s).ker := by
  rw [saturated_iff_nsmul]
  intro x n hn hx
  rw [AddMonoidHom.mem_ker,map_nsmul,← Nat.cast_smul_eq_nsmul ℤ] at hx
  exact (smul_eq_zero.mp hx).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

theorem model_map (K : AddSubgroup (Gamma k)) (b : Fin k) :
    configMap (quotientMark K b) = QuotientAddGroup.mk' K := by
  apply AddMonoidHom.ext
  intro x
  change (∑ i, x.val i • QuotientAddGroup.mk' K (root i b)) = _
  have h := congrArg (QuotientAddGroup.mk' K) (root_expansion b x)
  rw [map_sum] at h
  simpa only [map_zsmul] using h

theorem model_kernel (K : AddSubgroup (Gamma k)) (b : Fin k) :
    (configMap (quotientMark K b)).ker = K := by
  rw [model_map,QuotientAddGroup.ker_mk']

theorem model_generates (K : AddSubgroup (Gamma k)) (b : Fin k) :
    diffGroup (shape b K) = ⊤ := by
  classical
  have he : shape b K = univ.image (quotientMark K b) := by
    rw [shape,marks,image_image]; rfl
  rw [he,← config_range _ b, model_map]
  exact AddMonoidHom.range_eq_top.mpr (QuotientAddGroup.mk'_surjective _)

end CoveringTheory
