import CoveringTheory.Coset

namespace CoveringTheory
open Finset

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
  (f : H →+ G) (hf : Function.Injective f) {S : Finset H}

include hf in
omit [DecidableEq G] in
theorem period_embedding (J : AddSubgroup H) :
    ∃ a : H ⧸ J →+ G ⧸ J.map f, Function.Injective a ∧
      ∀ x, a (QuotientAddGroup.mk' J x) = QuotientAddGroup.mk' (J.map f) (f x) := by
  let p := (QuotientAddGroup.mk' (J.map f)).comp f
  have h (x : H) : p x = 0 ↔ x ∈ J := by
    change (↑(f x) : G ⧸ J.map f) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨y,hy,he⟩
      exact hf he ▸ hy
    · exact fun hx => ⟨_,hx,rfl⟩
  refine ⟨QuotientAddGroup.lift J p (fun x hx => (h x).mpr hx), ?_,fun _ => rfl⟩
  intro x y
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective J x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective J y
  change p x = p y → _
  rw [quotient_eq,← h,map_sub,sub_eq_zero]
  exact id

include hf in
theorem copy_period [AddGroup.FG G] : fractions S ⊆ fractions (S.image f) := by
  classical
  rintro _ ⟨J,fi,c,hc,rfl⟩
  obtain ⟨a,ha,ha'⟩ := period_embedding f hf J
  obtain ⟨P,hP,hp⟩ := separate_finite (univ.image a)
  letI : P.FiniteIndex := hP
  letI : Fintype ((G ⧸ J.map f) ⧸ P) := AddSubgroup.fintypeQuotientOfFiniteIndex
  let p := QuotientAddGroup.mk' P
  let q := p.comp (QuotientAddGroup.mk' (J.map f))
  have hq : Function.Surjective q := (QuotientAddGroup.mk'_surjective P).comp
    (QuotientAddGroup.mk'_surjective (J.map f))
  have hi : Function.Injective (p.comp a) :=
    fun x y e => ha (hp (mem_image_of_mem _ (mem_univ x)) (mem_image_of_mem _ (mem_univ y)) e)
  obtain ⟨u,hu⟩ := coset_coord (p.comp a) hi
  let b := univ.filter (fun x => u x ∈ c)
  have hb (x) : x ∈ b ↔ u x ∈ c := by simp [b]
  rw [← copy_count _ u hu c b hb]
  apply fraction_of_surjective hq
  intro x
  obtain ⟨s,hs,hx⟩ := hc (u x)
  refine ⟨_,mem_image_of_mem f hs,(hb _).mpr ?_⟩
  have he : q (f s) = p.comp a (QuotientAddGroup.mk' J s) := by
    exact congrArg p (ha' s).symm
  rwa [he,sub_eq_add_neg,← map_neg,hu,← sub_eq_add_neg]

include hf in
theorem ambient [AddGroup.FG G] (hs : S.Nonempty) : density (S.image f) = density S :=
  le_antisymm (le_csInf (fractions_nonempty hs) fun _ h =>
    csInf_le (fractions_bdd _) (copy_period f hf h)) (restrict_cosets f hs)

omit [DecidableEq G] in
theorem density_deletion {S T : Finset G} (ht : T.Nonempty) (h : T ⊆ S) :
    density S ≤ density T := by
  apply le_csInf (fractions_nonempty ht)
  rintro _ ⟨P,fi,c,hc,rfl⟩
  apply csInf_le (fractions_bdd _)
  refine ⟨P,fi,c,?_,rfl⟩
  intro x
  obtain ⟨s,hs,hx⟩ := hc x
  exact ⟨s,h hs,hx⟩

end CoveringTheory
