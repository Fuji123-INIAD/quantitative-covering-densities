import CoveringTheory.RadiusTest

namespace CoveringTheory
open Finset

variable {G H Q : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]

theorem restrict_cosets [DecidableEq G] (f : H →+ G) {S : Finset H} (hs : S.Nonempty) :
    density S ≤ density (S.image f) := by
  classical
  apply le_csInf (fractions_nonempty (hs.image f))
  rintro _ ⟨P,fi,c,hc,rfl⟩
  let p := (QuotientAddGroup.mk' P).comp f
  letI : Fintype p.range := Fintype.ofFinite _
  let a := p.range.subtype
  have h (x : G ⧸ P) : density S * Fintype.card p.range ≤ (hits univ a c x).card := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < _)).mp
    apply csInf_le (fractions_bdd _)
    apply fraction_of_surjective p.rangeRestrict_surjective
    intro y
    obtain ⟨z,hz,hy⟩ := hc (x + a y)
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
    refine ⟨s,hs,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [map_sub, ← add_sub_assoc]
    exact hy
  have hh := sum_le_sum (s := univ) (fun x _ => h x)
  rw [← Nat.cast_sum, sum_hits, sum_const, card_univ, card_univ, nsmul_eq_mul,
    Nat.cast_mul] at hh
  apply (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α := p.range)))
  exact le_trans (le_of_eq (by ring)) hh

theorem coset_coord (a : H →+ Q) (ha : Function.Injective a) :
    ∃ u : Q → H, ∀ x y, u (x + a y) = u x + y := by
  let p := QuotientAddGroup.mk' a.range
  obtain ⟨v,hv⟩ := (QuotientAddGroup.mk'_surjective a.range).hasRightInverse
  have hex (x : Q) : ∃ y, a y = x - v (p x) := by
    apply AddMonoidHom.mem_range.mp
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change p _ = 0
    rw [map_sub, show p (v (p x)) = p x from hv _, sub_self]
  choose u hu using hex
  refine ⟨u,fun x y => ha ?_⟩
  have hy : p (a y) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
  rw [hu,map_add a,hu,map_add p,hy,add_zero]
  abel

theorem copy_count [Fintype H] [Fintype Q] (a : H →+ Q) (u : Q → H)
    (hu : ∀ x y, u (x + a y) = u x + y) (c : Finset H) (b : Finset Q)
    (hb : ∀ x, x ∈ b ↔ u x ∈ c) :
    (b.card : ℝ) / Fintype.card Q = (c.card : ℝ) / Fintype.card H := by
  classical
  have each (x : Q) : (hits univ a b x).card = c.card := by
    unfold hits
    rw [card_filter]
    simp only [hb,hu]
    exact (Equiv.sum_comp (Equiv.addLeft (u x)) (fun y => if y ∈ c then (1 : ℕ) else 0)).trans (by rw [← card_filter]; simp)
  have h := sum_hits univ a b
  simp only [each, sum_const, card_univ, smul_eq_mul] at h
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mpr
  rw [mul_comm,mul_comm (c.card : ℝ)]
  exact_mod_cast h.symm

end CoveringTheory
