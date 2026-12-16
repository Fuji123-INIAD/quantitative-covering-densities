import CoveringTheory.Branch

/-! The intersection constraints on rational subspaces can be tested on
integral points, hence are closed on the saturated rank filtration. -/
namespace CoveringTheory
attribute [local instance] membershipTopology
variable {k : ℕ} {K : AddSubgroup (Gamma k)}

theorem rowLattice_span (h : Saturated K) :
    rowLattice (rationalSpan (K : Set (Gamma k))) = K :=
  le_antisymm h (subset_hull _)

theorem rowSpace_le (P : RowTests k) (h : Saturated K) :
    rowSpace P ≤ rationalSpan (K : Set (Gamma k)) ↔ rowLattice (rowSpace P) ≤ K := by
  constructor
  · intro hP x hx
    exact h (mem_hull.mpr (hP (mem_rowLattice.mp hx)))
  · intro hP
    have he := span_rowLattice (show rowSpace P ≤ rowAmbient k from span_le_ambient _)
    exact he.ge.trans (Submodule.span_mono (Set.image_mono hP))

theorem rowSpace_inter (B C : RowTests k) (h : Saturated K) :
    rationalSpan (K : Set (Gamma k)) ⊓ rowSpace B = rowSpace C ↔
      K ⊓ rowLattice (rowSpace B) = rowLattice (rowSpace C) := by
  have he : rowLattice (rationalSpan (K : Set (Gamma k)) ⊓ rowSpace B) =
      K ⊓ rowLattice (rowSpace B) := by
    ext a
    change (a ∈ rowLattice (rationalSpan (K : Set (Gamma k))) ∧ a ∈ rowLattice (rowSpace B)) ↔
      (a ∈ K ∧ a ∈ rowLattice (rowSpace B))
    rw [rowLattice_span h]
  rw [← he]
  constructor
  · intro heq
    rw [heq]
  intro heq
  have h₁ : rationalSpan (K : Set (Gamma k)) ⊓ rowSpace B ≤ rowAmbient k :=
    inf_le_left.trans (span_le_ambient _)
  have h₂ : rowSpace C ≤ rowAmbient k := span_le_ambient _
  have hh := span_rowLattice h₁
  rw [heq,span_rowLattice h₂] at hh
  exact hh.symm

theorem closed_intersection (B C : AddSubgroup (Gamma k)) :
    IsClosed {K : AddSubgroup (Gamma k) | K ⊓ B = C} := by
  rw [show {K : AddSubgroup (Gamma k) | K ⊓ B = C} =
      {K | ∀ a, (a ∈ K ∧ a ∈ B) ↔ a ∈ C} by
    ext K
    exact ⟨fun he a => SetLike.ext_iff.mp he a, fun hm => SetLike.ext (fun a => hm a)⟩]
  apply membership_closed_all
  intro a
  by_cases hb : a ∈ B <;> by_cases hc : a ∈ C
  · simpa only [hb,hc,and_true,iff_true] using (membership_clopen a).isClosed
  · simp only [hb,hc,and_true,iff_false]
    exact (membership_clopen a).compl.isClosed
  · simp [hb,hc]
  · simp [hb,hc]

theorem x_closed (A : RowTests k) (R : Meets k) (h : ℕ) : IsClosed (xBound A R h) := by
  have he : xBound A R h =
      familyX k h ∩ (Set.Ici (rowLattice (rowSpace A)) ∩
        {K | ∀ z ∈ R, K ⊓ rowLattice (rowSpace z.1) = rowLattice (rowSpace z.2)}) := by
    ext K
    constructor
    · rintro ⟨hk,ha,hr⟩
      exact ⟨hk,(rowSpace_le A hk.1).mp ha,fun z hz => (rowSpace_inter _ _ hk.1).mp (hr z hz)⟩
    · rintro ⟨hk,ha,hr⟩
      exact ⟨hk,(rowSpace_le A hk.1).mpr ha,fun z hz => (rowSpace_inter _ _ hk.1).mpr (hr z hz)⟩
  rw [he]
  exact (closed_X k h).inter ((cone_closed _).inter (membership_closed_all fun z =>
    membership_closed_all fun _ => closed_intersection _ _))

end CoveringTheory
