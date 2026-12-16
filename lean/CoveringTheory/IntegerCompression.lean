import CoveringTheory.Presentation

/-! REV3 Appendix C. Extra generators after a full-rank starting list.
The relative index is positive, and each further strict step reduces it
by a factor of at least two. -/
namespace CoveringTheory
open Finset
variable {k : ℕ}

theorem presentation_index_ne_zero (A : RowTests k) :
    (presented false A).relindex (presented true A) ≠ 0 := by
  let K := presented false A
  let J := presented true A
  let p := QuotientAddGroup.mk' K
  letI := gamma_quotient_fg K
  have h : K ≤ J := (AddSubgroup.closure_le _).mpr (subset_hull _)
  have hr : relationRank J ≤ relationRank K := by
    unfold J K
    rw [presented_rank, presented_rank]
  letI := fg_torsion_finite (Gamma k ⧸ K)
  have ht := torsion_image h hr
  letI : Finite (J.map p) :=
    Finite.of_injective (AddSubgroup.inclusion ht) (AddSubgroup.inclusion_injective ht)
  have he : p.ker.relindex J = Nat.card (J.map p) := AddSubgroup.relindex_ker _ _
  rw [show p.ker = K from QuotientAddGroup.ker_mk' _] at he
  exact he.symm ▸ Nat.card_pos.ne'

theorem presentation_finiteIndex (A : RowTests k) :
    (presented false A).IsFiniteRelIndex (hull (A : Set (Gamma k))) :=
  ⟨presentation_index_ne_zero A⟩

theorem compress_index_step {K L J : AddSubgroup (Gamma k)}
    (h : K < L) (hl : L ≤ J) (hd : K.relindex J ≠ 0) :
    L.relindex J ≠ 0 ∧ L.relindex J < K.relindex J ∧ 2 * L.relindex J ≤ K.relindex J := by
  have he := AddSubgroup.relindex_mul_relindex K L J h.le hl
  have hn : K.relindex L ≠ 1 := fun h₁ => h.2 (AddSubgroup.relindex_eq_one.mp h₁)
  have hp : K.relindex L ≠ 0 ∧ L.relindex J ≠ 0 := mul_ne_zero_iff.mp (he.symm ▸ hd)
  have hb := (Nat.mul_le_mul_right (L.relindex J) (show 2 ≤ K.relindex L by omega)).trans_eq he
  exact ⟨hp.2,by omega,hb⟩

theorem compress_relative {P A : RowTests k} {J : AddSubgroup (Gamma k)}
    (ha : A ⊆ P) (hp : presented false P ≤ J) (hd : (presented false A).relindex J ≠ 0) :
    ∃ B ⊆ P \ A, presented false (A ∪ B) = presented false P ∧
      2 ^ B.card ≤ (presented false A).relindex J := by
  have mono {U V : RowTests k} (h : U ⊆ V) : presented false U ≤ presented false V :=
    AddSubgroup.closure_mono h
  induction d : (presented false A).relindex J using Nat.strong_induction_on generalizing A with
  | h d ih =>
    by_cases hall : ∀ x ∈ P, x ∈ presented false A
    · have he := le_antisymm (mono ha)
        ((presented_le (x := false) (fun h => by cases h)).mpr hall)
      exact ⟨∅,empty_subset _,by rw [union_empty,he],by rw [card_empty,pow_zero]; omega⟩
    push_neg at hall
    obtain ⟨x,hx,hxa⟩ := hall
    have hsub : insert x A ⊆ P := insert_subset hx ha
    have hlt : presented false A < presented false (insert x A) :=
      lt_of_le_not_le (mono (subset_insert _ _)) (fun h =>
        hxa (h (presented_subset false _ (mem_insert_self _ _))))
    obtain ⟨hn,hl,hb⟩ := compress_index_step hlt ((mono hsub).trans hp) hd
    obtain ⟨B,hB,he,hc⟩ := ih _ (hl.trans_eq d) hsub hn rfl
    have hxb : x ∉ B := fun h => (mem_sdiff.mp (hB h)).2 (mem_insert_self _ _)
    refine ⟨insert x B,?_,?_,?_⟩
    · apply insert_subset
      · exact mem_sdiff.mpr ⟨hx,fun h => hxa (presented_subset false A h)⟩
      · exact hB.trans (sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _))
    · rw [union_insert,← insert_union,he]
    · rw [card_insert_of_not_mem hxb,pow_succ',← d]
      exact (Nat.mul_le_mul_left 2 hc).trans hb

theorem integer_compression {A P : RowTests k} (ha : A ⊆ P) (he : rowSpace A = rowSpace P) :
    ∃ B ⊆ P \ A, presented false (A ∪ B) = presented false P ∧
      2 ^ B.card ≤ (presented false A).relindex (hull (A : Set (Gamma k))) := by
  apply compress_relative ha _ (presentation_index_ne_zero A)
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  change ratRow x ∈ rowSpace A
  rw [he]
  exact Submodule.subset_span ⟨x,hx,rfl⟩

end CoveringTheory
