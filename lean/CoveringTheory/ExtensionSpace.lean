import CoveringTheory.ModelRank
import CoveringTheory.ElementaryRadius

/-! Rational row spaces and their integral points, for REV3 B.2 and C.1. -/
namespace CoveringTheory
open Finset
variable {k : ℕ}

def rowAmbient (k : ℕ) := rationalSpan (Set.univ : Set (Gamma k))

def rowLattice (E : Submodule ℚ (Fin k → ℚ)) : AddSubgroup (Gamma k) :=
  E.toAddSubgroup.comap (ratRowHom k)

theorem mem_rowLattice {E : Submodule ℚ (Fin k → ℚ)} {x : Gamma k} :
    x ∈ rowLattice E ↔ ratRow x ∈ E := Iff.rfl

theorem rowAmbient_rank (hk : 0 < k) :
    Module.finrank ℚ (rowAmbient k) = k-1 := by
  change relationRank (⊤ : AddSubgroup (Gamma k)) = _
  rw [relationRank_eq, (AddSubgroup.topEquiv (G := Gamma k)).toIntLinearEquiv.finrank_eq]
  exact gamma_rank ⟨0,hk⟩

theorem span_le_ambient (S : Set (Gamma k)) : rationalSpan S ≤ rowAmbient k :=
  Submodule.span_mono (Set.image_mono (Set.subset_univ _))

theorem span_rowLattice {E : Submodule ℚ (Fin k → ℚ)} (h : E ≤ rowAmbient k) :
    rationalSpan (rowLattice E : Set (Gamma k)) = E := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  · intro y hy
    obtain ⟨n,hn,x,_,hx⟩ := span_clear (⊤ : AddSubgroup (Gamma k)) (h hy)
    change ratRow x = n • y at hx
    have hmx : x ∈ rowLattice E := mem_rowLattice.mpr
      (hx.symm ▸ (show n • y ∈ E from E.toAddSubgroup.nsmul_mem hy n))
    have hr : ratRow x ∈ rationalSpan (rowLattice E : Set (Gamma k)) :=
      Submodule.subset_span ⟨x,hmx,rfl⟩
    rw [hx, ← Nat.cast_smul_eq_nsmul ℚ] at hr
    simpa only [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne' : (n:ℚ) ≠ 0)] using
      (rationalSpan (rowLattice E : Set (Gamma k))).smul_mem (n:ℚ)⁻¹ hr

theorem rowLattice_saturated (E : Submodule ℚ (Fin k → ℚ)) : Saturated (rowLattice E) := by
  have h : rationalSpan (rowLattice E : Set (Gamma k)) ≤ E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  exact fun _ ha => h (mem_hull.mp ha)

theorem span_closure_eq (S : Set (Gamma k)) :
    rationalSpan (AddSubgroup.closure S : Set (Gamma k)) = rationalSpan S := by
  refine le_antisymm ?_ (Submodule.span_mono (Set.image_mono AddSubgroup.subset_closure))
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact mem_hull.mp ((AddSubgroup.closure_le _).mpr (subset_hull S) hx)

theorem rank_add_vector (E : Submodule ℚ (Fin k → ℚ)) {x : Fin k → ℚ} (hx : x ∉ E) :
    Module.finrank ℚ ↥(E ⊔ Submodule.span ℚ {x}) = Module.finrank ℚ E + 1 := by
  have hx' : x ≠ 0 := fun h => hx (h.symm ▸ E.zero_mem)
  have hd := Submodule.disjoint_span_singleton_of_not_mem hx
  have eq := Submodule.finrank_sup_add_finrank_inf_eq E (Submodule.span ℚ {x})
  rw [hd.eq_bot,finrank_bot,add_zero,finrank_span_singleton hx'] at eq
  exact eq

theorem rank_add_row {K : AddSubgroup (Gamma k)} {x : Gamma k}
    (hx : ratRow x ∉ rationalSpan (K : Set (Gamma k))) :
    relationRank (AddSubgroup.closure (insert x (K : Set (Gamma k)))) = relationRank K + 1 := by
  rw [relationRank,span_closure_eq,rationalSpan,Set.image_insert_eq,Submodule.span_insert,sup_comm]
  exact rank_add_vector _ hx

def extensionTests (F : Finset (Gamma k)) :=
  F ∪ (univ.image fun t : Fin k × Fin k => root t.1 t.2)

theorem extension_root {F : Finset (Gamma k)} {K L : AddSubgroup (Gamma k)}
    (ha : RootAvoiding K) (h : ∀ x ∈ extensionTests F, x ∈ L → x ∈ K) : RootAvoiding L :=
  fun i j hij he => ha i j hij (h _ (mem_union_right _ (mem_image.mpr
    ⟨(i,j),mem_univ _,rfl⟩)) he)

end CoveringTheory
