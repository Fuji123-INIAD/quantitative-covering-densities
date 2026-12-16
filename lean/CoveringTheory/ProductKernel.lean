import CoveringTheory.ProductRows

namespace CoveringTheory
open Finset
open scoped Classical

variable {p : ℕ} [NeZero p] (l : ℕ) [NeZero l] (K : AddSubgroup (Gamma p))

def productMarks (a : Fin (p*l)) : (Gamma p ⧸ K) × Gamma l :=
  (quotientMark K 0 (finProdFinEquiv.symm a).1, mark 0 (finProdFinEquiv.symm a).2)

def productKernel : AddSubgroup (Gamma (p*l)) := (configMap (productMarks l K)).ker

theorem productMarks_pair (i : Fin p) (j : Fin l) :
    productMarks l K (finProdFinEquiv (i,j)) = (quotientMark K 0 i, mark 0 j) := by
  simp only [productMarks, Equiv.symm_apply_apply]

theorem productMarks_image :
    univ.image (productMarks l K) = shape 0 K ×ˢ marks (0 : Fin l) := by
  have he : shape 0 K = univ.image (quotientMark K 0) := by
    rw [shape, marks, image_image]
    rfl
  rw [he, marks]
  ext z
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
  · intro h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨i,_,hi⟩ := mem_image.mp ha
    obtain ⟨j,_,hj⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨_, mem_univ _, (productMarks_pair l K i j).trans (Prod.ext hi hj)⟩

theorem productKernel_avoiding (ha : RootAvoiding K) : RootAvoiding (productKernel l K) := by
  apply (config_injective _).mp
  intro a b he
  apply finProdFinEquiv.symm.injective
  apply Prod.ext
  · exact ((quotientMark_injective_iff K 0).mpr ha) (congrArg Prod.fst he)
  · have hm : Function.Injective (mark (0 : Fin l)) := by
      intro i j h
      by_contra hn
      have hr : root i j = 0 := by rw [← mark_sub_mark 0, h, sub_self]
      have := root_sqLength hn
      rw [hr] at this
      simp [sqLength] at this
    exact hm (congrArg Prod.snd he)

theorem productMap_apply (w : Gamma (p*l)) :
    configMap (productMarks l K) w =
      (QuotientAddGroup.mk' K (productRows w), productCols w) := by
  change (∑ a, w.val a • productMarks l K a) = _
  rw [product_sum]
  simp only [productMarks_pair]
  apply Prod.ext
  · rw [← model_map K 0]
    change (∑ i, ∑ j, w.val (finProdFinEquiv (i,j)) •
      (quotientMark K 0 i, mark 0 j)).1 = ∑ i, (productRows w).val i • quotientMark K 0 i
    simp only [Prod.fst_sum, Prod.smul_fst, productRows]
    apply sum_congr rfl
    intro i _
    exact Finset.sum_smul.symm
  · simp only [Prod.snd_sum, Prod.smul_snd]
    rw [sum_comm]
    simpa only [productCols, sum_smul, mark] using root_expansion 0 (productCols w)

theorem productKernel_mem {w : Gamma (p*l)} :
    w ∈ productKernel l K ↔ productRows w ∈ K ∧ productCols w = 0 := by
  rw [productKernel, AddMonoidHom.mem_ker, productMap_apply, Prod.mk_eq_zero]
  exact and_congr_left' (QuotientAddGroup.eq_zero_iff _)

theorem productMap_surjective : Function.Surjective (configMap (productMarks l K)) := by
  rintro ⟨a,y⟩
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective K a
  obtain ⟨w,hx,hy⟩ := product_lift x y
  exact ⟨w, by rw [productMap_apply, hx, hy]⟩

theorem productKernel_saturated (hs : Saturated K) : Saturated (productKernel l K) := by
  letI := (model_free_iff K).mpr hs
  letI := gamma_free l
  exact config_saturated _

theorem productKernel_rank [NeZero (p*l)] (hs : Saturated K) :
    relationRank (productKernel l K) + p + l = p*l + 1 + relationRank K := by
  letI := (model_free_iff K).mpr hs
  letI := gamma_free l
  letI := gamma_finite l
  letI := gamma_quotient_fg K
  letI : Module.Finite ℤ (Gamma p ⧸ K) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have h := model_rank (0 : Fin (p*l)) (productKernel l K)
  let e := QuotientAddGroup.quotientKerEquivOfSurjective _ (productMap_surjective l K)
  unfold productKernel at h ⊢
  rw [e.toIntLinearEquiv.finrank_eq, Module.finrank_prod, gamma_rank (0 : Fin l)] at h
  have hp := model_rank (0 : Fin p) K
  have : 0 < p := NeZero.pos _
  have : 0 < l := NeZero.pos _
  have : 0 < p*l := NeZero.pos _
  omega

end CoveringTheory
