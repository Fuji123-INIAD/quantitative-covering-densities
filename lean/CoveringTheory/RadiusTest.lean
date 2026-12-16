import CoveringTheory.ElementaryRadius

namespace CoveringTheory
open Finset
open scoped Classical

theorem density_equiv {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq H]
    (e : G ≃+ H) {S : Finset G} (hs : S.Nonempty) :
    density S = density (S.image e) := by
  apply le_antisymm (density_quotient e.toAddMonoidHom e.surjective hs)
  simpa [image_image, Function.comp_def] using
    density_quotient e.symm.toAddMonoidHom e.symm.surjective (hs.image e)

theorem density_incidence {G : Type*} [AddCommGroup G] {S : Finset G} (hs : S.Nonempty) :
    1 / (S.card : ℝ) ≤ density S := by
  apply le_csInf (fractions_nonempty hs)
  rintro _ ⟨P, fi, c, hc, rfl⟩
  have h : (univ : Finset (G ⧸ P)).card ≤ (S ×ˢ c).card := by
    apply card_le_card_of_surjOn (fun w => QuotientAddGroup.mk' P w.1 + w.2)
    intro z _
    obtain ⟨s, h, hz⟩ := hc z
    exact ⟨(s,_), mem_product.mpr ⟨h,hz⟩, add_sub_cancel _ _⟩
  rw [card_univ, card_product] at h
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hs))
    (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  rw [one_mul, mul_comm (c.card : ℝ)]
  exact_mod_cast h

variable {k : ℕ} [NeZero k]

def residueMap (k : ℕ) : Gamma k →+ ZMod k where
  toFun a := ∑ i : Fin k, (a.val i : ZMod k) * i.val
  map_zero' := by simp
  map_add' := by
    intro a b
    change (∑ i : Fin k, ((a.val i + b.val i : ℤ) : ZMod k) * i.val) = _
    simp [add_mul, sum_add_distrib]

theorem residue_mark (i : Fin k) : residueMap k (mark 0 i) = i.val := by
  change (∑ j : Fin k, ((unitRow i j - unitRow 0 j : ℤ) : ZMod k) * j.val) = _
  simp [unitRow, sub_mul, sum_sub_distrib, ite_mul]

theorem residue_onto (z : ZMod k) : ∃ s ∈ marks (0 : Fin k), residueMap k s = z :=
  ⟨_, mem_image_of_mem _ (mem_univ (⟨z.val,z.val_lt⟩ : Fin k)),
    (residue_mark _).trans (ZMod.natCast_zmod_val z)⟩

theorem freq_bot (k : ℕ) [NeZero k] : freq (0 : Fin k) ⊥ = 1 / (k : ℝ) := by
  have h := density_equiv (QuotientAddGroup.quotientBot (G := Gamma k))
    (shape_nonempty 0 ⊥)
  have he : (shape (0 : Fin k) ⊥).image QuotientAddGroup.quotientBot = marks 0 := by
    rw [shape, image_image]
    exact image_id'
  rw [he] at h
  rw [freq, h]
  obtain ⟨s,hs,_⟩ := residue_onto (0 : ZMod k)
  apply le_antisymm
  · have hp : Function.Surjective (residueMap k) := fun z => by
      obtain ⟨a,_,ha⟩ := residue_onto z
      exact ⟨a,ha⟩
    have hc : QuotCover (residueMap k) (marks 0) {0} := by
      intro z
      obtain ⟨a,ha,e⟩ := residue_onto z
      exact ⟨a,ha,by simp [e]⟩
    simpa [ZMod.card] using csInf_le (fractions_bdd _) (fraction_of_surjective hp hc)
  · have hc : (marks (0 : Fin k)).card ≤ k := by
      simpa only [card_univ,Fintype.card_fin] using
        (card_image_le (s := univ) (f := mark (0 : Fin k)))
    exact le_trans (one_div_le_one_div_of_le (Nat.cast_pos.mpr (card_pos.mpr ⟨s,hs⟩))
      (Nat.cast_le.mpr hc)) (density_incidence ⟨s,hs⟩)

/-- Strict error threshold in REV3 low:test. -/
theorem radius_test {q : ℕ} {K J : AddSubgroup (Gamma k)} {D ε : ℝ}
    (hk : 2 ≤ k) (he : 0 < ε) (hK : K ∈ familyX k q)
    (hJ : Saturated J) (hf : freq 0 J = 1 / (k : ℝ))
    (hd : ∀ a ∈ K, a ∉ J → D ≤ rowLength a)
    (hgap : ε < k * freq 0 K - 1) : D ≤ radius k q ε := by
  apply radius_lower k q ε hk he
  intro B hb
  by_contra! h
  have ht : satTrunc B K ≤ J := by
    apply satTrunc_le_of_short hJ
    intro a ha
    by_contra hn
    exact not_lt.mpr (hd a ha.1 hn) (ha.2.trans_lt h)
  have hu := (hb.2 K hK).trans (mul_le_mul_of_nonneg_left (freq_mono 0 ht) (by linarith))
  rw [hf, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity : (0:ℝ) < k)] at hu
  linarith

end CoveringTheory
