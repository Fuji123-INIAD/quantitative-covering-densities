import CoveringTheory.ExtensionSpace

/-! Extend a possibly nonsaturated subgroup, retaining all specified nonmembers
by separating their classes in a finite quotient. -/
namespace CoveringTheory
open Finset
variable {k j : ℕ} {K : AddSubgroup (Gamma k)}

theorem outside_span (h : relationRank K < k-1) :
    ∃ z : Gamma k, ratRow z ∉ rationalSpan (K : Set (Gamma k)) := by
  by_contra! hn
  have he : rowAmbient k ≤ rationalSpan (K : Set (Gamma k)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,_,rfl⟩
    exact hn x
  have hr := Submodule.finrank_mono he
  rw [rowAmbient_rank (by omega)] at hr
  exact (not_le.mpr h) hr

theorem extend_Y_step (h : relationRank K < k-1) (F : Finset (Gamma k)) :
    ∃ L : AddSubgroup (Gamma k), K ≤ L ∧ relationRank L = relationRank K + 1 ∧
      ∀ a ∈ F, a ∈ L → a ∈ K := by
  classical
  letI := gamma_quotient_fg K
  let p := QuotientAddGroup.mk' K
  obtain ⟨P,hP,hi⟩ := separate_finite (insert 0 (F.image p))
  letI : P.FiniteIndex := hP
  obtain ⟨z,hz⟩ := outside_span h
  let x := P.index • z
  have hx : ratRow x ∉ rationalSpan (K : Set (Gamma k)) := by
    intro hm
    change ratRowHom k (P.index • z) ∈ rationalSpan (K : Set (Gamma k)) at hm
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at hm
    have ht := (rationalSpan (K : Set (Gamma k))).smul_mem (P.index:ℚ)⁻¹ hm
    rw [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hP.index_ne_zero)] at ht
    exact hz ht
  let L := AddSubgroup.closure (insert x (K : Set (Gamma k)))
  have hl : L ≤ P.comap p := by
    apply (AddSubgroup.closure_le _).mpr
    rintro a (rfl|ha)
    · change p (P.index • z) ∈ P
      rw [map_nsmul]
      exact P.nsmul_index_mem _
    · change p a ∈ P
      rw [show p a = 0 from (QuotientAddGroup.eq_zero_iff _).mpr ha]
      exact P.zero_mem
  refine ⟨L, fun _ ha => AddSubgroup.subset_closure (Or.inr ha),rank_add_row hx,?_⟩
  intro a ha hL
  apply (QuotientAddGroup.eq_zero_iff a).mp
  apply hi (mem_insert_of_mem (mem_image_of_mem p ha)) (mem_insert_self _ _)
  rw [map_zero]
  exact (QuotientAddGroup.eq_zero_iff (p a)).mpr (hl hL)

theorem extend_Y (hj : j ≤ k-1) (hk : K ∈ familyY k j) (F : Finset (Gamma k)) :
    ∃ L ∈ familyY k j, K ≤ L ∧ relationRank L = j ∧ ∀ a ∈ F, a ∈ L → a ∈ K := by
  induction d : j - relationRank K generalizing K with
  | zero =>
    have := hk.2
    exact ⟨K,hk,le_rfl,by omega,fun _ _ ha => ha⟩
  | succ n ih =>
    obtain ⟨J,hj',hr,ht⟩ := extend_Y_step (K := K) (by omega) (extensionTests F)
    obtain ⟨L,hl,hle,he,hf⟩ := ih
      (show J ∈ familyY k j from ⟨extension_root hk.1 ht,by omega⟩) (by omega)
    exact ⟨L,hl,hj'.trans hle,he,fun a ha h => ht a (mem_union_left _ ha) (hf a ha h)⟩

end CoveringTheory
