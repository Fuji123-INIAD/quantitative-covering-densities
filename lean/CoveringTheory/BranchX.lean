import CoveringTheory.BranchXClosed

/-! Exact feasibility and finite-test approximation of a saturated branch. -/
namespace CoveringTheory
open Finset
open scoped Classical
attribute [local instance] membershipTopology
variable {k s j h : ℕ} {A : RowTests k} {R : Meets k} {K : AddSubgroup (Gamma k)}

theorem jointRows_left (A : RowTests k) (R : Meets k) :
    rowSpace A ≤ rowSpace (jointRows A R) :=
  Submodule.span_mono (Set.image_mono (fun _ hx => mem_union_left _ hx))

theorem jointRows_right (A : RowTests k) {z : RowTests k × RowTests k} (hz : z ∈ R) :
    rowSpace z.2 ≤ rowSpace (jointRows A R) :=
  Submodule.span_mono (Set.image_mono (fun _ hx =>
    mem_union_right _ (mem_biUnion.mpr ⟨z,hz,hx⟩)))

theorem jointRows_le (hk : K ∈ xBound A R h) :
    rowSpace (jointRows A R) ≤ rationalSpan (K : Set (Gamma k)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  rcases mem_union.mp ha with ha | ha
  · exact hk.2.1 (Submodule.subset_span ⟨a,ha,rfl⟩)
  · obtain ⟨z,hz,haz⟩ := mem_biUnion.mp ha
    have hc : ratRow a ∈ rowSpace z.2 := Submodule.subset_span ⟨a,haz,rfl⟩
    rw [← hk.2.2 z hz] at hc
    exact hc.1

theorem x_necessary (hj : j < k-1) (hs : s ≤ j)
    (hx : (exactBranch (xBound A R) s).Nonempty) : xCriterion A R s j := by
  obtain ⟨K,hk,hr⟩ := hx
  have hw := jointRows_le hk
  have hle := (rowSpace_le _ hk.1.1).mp hw
  refine ⟨(Submodule.finrank_mono hw).trans_eq hr,hs,
    fun i j hij hm => hk.1.2.1 i j hij (hle hm),?_⟩
  intro z hz
  have he := hk.2.2 z hz
  constructor
  · apply le_antisymm
    · exact (inf_le_inf_right _ hw).trans_eq he
    · exact le_inf (jointRows_right A hz) (he.ge.trans inf_le_right)
  · have hl : rationalSpan (K : Set (Gamma k)) ⊔ rowSpace z.1 ≤ rowAmbient k :=
      sup_le (span_le_ambient _) (span_le_ambient _)
    have hd := Submodule.finrank_mono hl
    rw [rowAmbient_rank (by omega)] at hd
    have hh := Submodule.finrank_sup_add_finrank_inf_eq
      (rationalSpan (K : Set (Gamma k))) (rowSpace z.1)
    unfold relationRank at hr
    rw [he,hr] at hh
    exact hh.ge.trans (Nat.add_le_add_right hd _)

theorem x_min (hc : xCriterion A R s j) :
    IsLeast (xBound A R s) (rowLattice (rowSpace (jointRows A R))) := by
  let W := rowSpace (jointRows A R)
  have he := span_rowLattice (show W ≤ rowAmbient k from span_le_ambient _)
  constructor
  · refine ⟨⟨rowLattice_saturated _,hc.2.2.1,?_⟩,?_,?_⟩
    · exact (congrArg (fun E : Submodule ℚ (Fin k → ℚ) => Module.finrank ℚ E) he).le.trans hc.1
    · exact (jointRows_left A R).trans_eq he.symm
    · intro z hz
      change rationalSpan (rowLattice W : Set (Gamma k)) ⊓ rowSpace z.1 = _
      rw [he]
      exact (hc.2.2.2 z hz).1
  · intro K hk
    exact (rowSpace_le _ hk.1.1).mp (jointRows_le hk)

theorem x_dim (hc : xCriterion A R s j) (hh : h ≤ s) (hJ : K ∈ xBound A R h) :
    ∀ B ∈ R.image (fun z => rowSpace z.1), h + Module.finrank ℚ B ≤ k-1 +
      Module.finrank ℚ ↥(rationalSpan (K : Set (Gamma k)) ⊓ B) := by
  intro B hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
  rw [hJ.2.2 z hz]
  exact (Nat.add_le_add_right hh _).trans (hc.2.2.2 z hz).2

theorem x_raise (hj : j < k-1) (hc : xCriterion A R s j) (hh : h ≤ s) :
    CanRaise (xBound A R h) h := by
  intro J hJ F
  let S := R.image (fun z => rowSpace z.1)
  have hs := x_dim hc hh hJ
  obtain ⟨V,hv,hle,hr,ht,hit⟩ := extend_rational (span_le_ambient (J : Set (Gamma k)))
    (lt_of_le_of_lt (hh.trans hc.2.1) hj) hJ.1.2.2 (extensionTests F) S hs
  have he := span_rowLattice hv
  have hL : relationRank (rowLattice V) = h := by rw [relationRank,he,hr]
  have hback : ∀ a ∈ extensionTests F, a ∈ rowLattice V → a ∈ J :=
    fun a ha hm => hJ.1.1 (mem_hull.mpr (ht a ha (mem_rowLattice.mp hm)))
  have hfor : J ≤ rowLattice V := fun a ha =>
    mem_rowLattice.mpr (hle (Submodule.subset_span ⟨a,ha,rfl⟩))
  refine ⟨rowLattice V,⟨⟨rowLattice_saturated V,extension_root hJ.1.2.1 hback,hL.le⟩,
    (hJ.2.1.trans hle).trans_eq he.symm,?_⟩,hfor,hL,fun a ha => hback a (mem_union_left _ ha)⟩
  intro z hz
  rw [he]
  have hm : rowSpace z.1 ∈ S := mem_image.mpr ⟨z,hz,rfl⟩
  rw [hit _ hm,hJ.2.2 z hz]

theorem x_law (hj : j < k-1) (hc : xCriterion A R s j) :
    BranchLaw (xBound A R) s (rowLattice (rowSpace (jointRows A R))) := by
  refine ⟨fun h hh => ⟨x_closed A R h,x_raise hj hc hh⟩,?_,x_min hc⟩
  intro h hh
  ext K
  constructor
  · rintro ⟨⟨hk,ha,hr⟩,ht⟩
    exact ⟨⟨⟨hk,ha,hr.trans hh⟩,ht⟩,hr⟩
  · rintro ⟨⟨⟨hk,ha,_⟩,ht⟩,hr⟩
    exact ⟨⟨hk,ha,hr⟩,ht⟩

theorem x_iff (hj : j < k-1) :
    xCriterion A R s j ↔ s ≤ j ∧ (exactBranch (xBound A R) s).Nonempty := by
  refine ⟨fun hc => ?_,fun h => x_necessary hj h.1 h.2⟩
  obtain ⟨L,hl,_,hr,_⟩ := x_raise hj hc le_rfl _ (x_min hc).1 ∅
  exact ⟨hc.2.1,L,hl,hr⟩

end CoveringTheory
