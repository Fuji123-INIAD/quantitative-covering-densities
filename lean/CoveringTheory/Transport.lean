import CoveringTheory.Density

namespace CoveringTheory
open Finset

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {S : Finset G}

/-- Any surjective finite model gives a fraction for the kernel period. -/
theorem fraction_of_surjective [Fintype H] {p : G →+ H}
    (hp : Function.Surjective p) {c : Finset H} (hc : QuotCover p S c) :
    (c.card : ℝ) / Fintype.card H ∈ fractions S := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective p hp
  letI : Fintype (G ⧸ p.ker) := Fintype.ofEquiv H e.symm.toEquiv
  refine ⟨p.ker, inferInstance, c.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
  · intro q
    obtain ⟨s, hs, hy⟩ := hc (e q)
    refine ⟨s, hs, mem_map_equiv.mpr ?_⟩
    change e (q - QuotientAddGroup.mk' p.ker s) ∈ c
    rw [map_sub]
    exact hy
  · rw [card_map, Fintype.card_congr e.toEquiv]

theorem density_quotient [DecidableEq H] (p : G →+ H) (hp : Function.Surjective p)
    (hs : S.Nonempty) : density S ≤ density (S.image p) := by
  apply le_csInf (fractions_nonempty (hs.image p))
  rintro _ ⟨P, fi, c, hc, rfl⟩
  apply csInf_le (fractions_bdd S)
  apply fraction_of_surjective (p := (QuotientAddGroup.mk' P).comp p)
    ((QuotientAddGroup.mk'_surjective P).comp hp) (c := c)
  intro q
  obtain ⟨y,hy,h⟩ := hc q
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  exact ⟨s,hs,h⟩

theorem fractions_translate_subset [DecidableEq G] (S : Finset G) (t : G) :
    fractions S ⊆ fractions (S.image (fun s => s + t)) := by
  rintro _ ⟨P, fi, c, hc, rfl⟩
  let p := QuotientAddGroup.mk' P
  refine ⟨P, fi, c.map (Equiv.addRight (p t)).symm.toEmbedding, ?_, by rw [card_map]⟩
  intro q
  obtain ⟨s,hs,hy⟩ := hc q
  refine ⟨s+t, mem_image_of_mem _ hs, mem_map_equiv.mpr ?_⟩
  change q - p (s + t) + p t ∈ c
  rw [map_add, ← sub_sub, sub_add_cancel]
  exact hy

theorem density_translate [DecidableEq G] (S : Finset G) (t : G) :
    density (S.image (fun s => s + t)) = density S := by
  unfold density
  apply congrArg sInf
  apply Set.Subset.antisymm _ (fractions_translate_subset S t)
  simpa only [image_image, Function.comp_def, add_neg_cancel_right, image_id'] using fractions_translate_subset (S.image (fun s => s+t)) (-t)

end CoveringTheory
