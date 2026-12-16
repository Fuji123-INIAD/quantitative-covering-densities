import CoveringTheory.Tiling
import CoveringTheory.Independent

namespace CoveringTheory
open Finset

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {A : Finset G} {T : Finset H}

theorem fraction_product {x y : ℝ} (hx : x ∈ fractions A) (hy : y ∈ fractions T) :
    x * y ∈ fractions (A ×ˢ T) := by
  classical
  obtain ⟨P,fi,c,hc,rfl⟩ := hx
  obtain ⟨L,fj,d,hd,rfl⟩ := hy
  let p := (QuotientAddGroup.mk' P).prodMap (QuotientAddGroup.mk' L)
  have hp : Function.Surjective p := by
    rintro ⟨a,b⟩
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective P a
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective L b
    exact ⟨(a,b),rfl⟩
  have h : QuotCover p (A ×ˢ T) (c ×ˢ d) := by
    rintro ⟨u,v⟩
    obtain ⟨a,ha,hu⟩ := hc u
    obtain ⟨t,ht,hv⟩ := hd v
    exact ⟨(a,t),mem_product.mpr ⟨ha,ht⟩,mem_product.mpr ⟨hu,hv⟩⟩
  simpa only [card_product, Fintype.card_prod, Nat.cast_mul,mul_div_mul_comm] using
    fraction_of_surjective hp h

theorem density_positive (ha : A.Nonempty) : 0 < density A :=
  (div_pos one_pos (Nat.cast_pos.mpr (card_pos.mpr ha))).trans_le (density_incidence ha)

theorem density_product_upper (ha : A.Nonempty) (ht : T.Nonempty) :
    density (A ×ˢ T) ≤ density A * density T := by
  apply (div_le_iff₀ (density_positive ht)).mp
  apply le_csInf (fractions_nonempty ha)
  intro x hx
  have hx' := (density_positive ha).trans_le (csInf_le (fractions_bdd A) hx)
  rw [div_le_iff₀ (density_positive ht),mul_comm x, ← div_le_iff₀ hx']
  exact le_csInf (fractions_nonempty ht) fun y hy =>
    (div_le_iff₀ hx').mpr ((csInf_le (fractions_bdd _) (fraction_product hx hy)).trans_eq
      (mul_comm x y))

theorem density_product_lower (ha : A.Nonempty) (ht : T.Nonempty) :
    density A / T.card ≤ density (A ×ˢ T) := by
  classical
  apply le_csInf (fractions_nonempty (ha.product ht))
  rintro _ ⟨P,fi,c,hc,rfl⟩
  let p := QuotientAddGroup.mk' P
  let f := p.comp (AddMonoidHom.inl G H)
  let b := T.biUnion fun t => c.image (fun x => x + p (0,t))
  have hb : b.card ≤ T.card * c.card :=
    card_biUnion_le_card_mul _ _ _ (fun _ _ => card_image_le)
  have hw : LocalCover univ (A.image f) b := by
    intro x _
    obtain ⟨⟨a,t⟩,hat,hx⟩ := hc x
    obtain ⟨ha,ht⟩ := mem_product.mp hat
    refine ⟨f a,mem_image_of_mem _ ha,mem_biUnion.mpr ⟨t,ht,mem_image.mpr ⟨_,hx,?_⟩⟩⟩
    change x - p (a,t) + p (0,t) = x - p (a,0)
    rw [sub_add, ← map_sub]
    simp
  apply (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ht))).mpr
  apply (restrict_cosets f ha).trans
  rw [density_finite (ha.image f),div_mul_eq_mul_div,mul_comm (c.card : ℝ)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (window_le hw).trans hb

theorem tile_product (ha : A.Nonempty) (ht : T.Nonempty) (he : density T = 1 / T.card) :
    density (A ×ˢ T) = density A / T.card := by
  apply le_antisymm _ (density_product_lower ha ht)
  simpa only [he,mul_one_div] using density_product_upper ha ht

theorem simplex_product (ha : A.Nonempty) (l : ℕ) [NeZero l] :
    density (A ×ˢ marks (0 : Fin l)) = density A / (l : ℝ) := by
  classical
  have ht : (marks (0 : Fin l)).Nonempty := univ_nonempty.image _
  have he : (marks (0 : Fin l)).card = l := by
    have h := shape_card (0 : Fin l) ⊥ (by
      intro i j hij hz
      have h : root i j = 0 := hz
      have := rowLength_root hij
      rw [h,rowLength_zero] at this
      exact (by positivity : (0:ℝ) < Real.sqrt 2).ne this)
    rw [shape,card_image_of_injective _ (by
      intro i j e
      exact sub_eq_zero.mp ((quotient_eq _ _ _).mp e))] at h
    exact h
  simpa only [he] using tile_product ha ht (by rw [he,independent_marks])

end CoveringTheory
