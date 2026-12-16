import CoveringTheory.WeightedCore
import CoveringTheory.LocalityTable

/-! A common finite relation table transports the centres for each type
separately. Coincident marks and overlapping shapes are allowed. -/
namespace CoveringTheory
open Finset
open scoped Pointwise Classical

variable {I : Type*} [Fintype I] {w : I → ℝ}

section
variable {G Q R : Type*} [AddCommGroup G] [AddCommGroup Q] [AddCommGroup R]
  [DecidableEq G] [DecidableEq Q] [DecidableEq R] {S : I → Finset G}
  {T D : Finset G} {p : G →+ Q} {q : G →+ R}

theorem typed_image_union (p : G →+ Q) (S : I → Finset G) :
    shapeUnion (fun i => (S i).image p) = (shapeUnion S).image p := by
  ext y
  simp only [shapeUnion_mem, mem_image]
  constructor
  · rintro ⟨i,a,ha,rfl⟩
    exact ⟨a,⟨i,ha⟩,rfl⟩
  · rintro ⟨a,⟨i,ha⟩,rfl⟩
    exact ⟨i,a,ha,rfl⟩

theorem typed_recode_le (h : SameFibres T p q) (hc : D - shapeUnion S ⊆ T)
    (hs : (shapeUnion S).Nonempty) (hw : ∀ i, 0 ≤ w i) :
    typedWindow (D.image q) (fun i => (S i).image q) w ≤
      typedWindow (D.image p) (fun i => (S i).image p) w := by
  obtain ⟨f,hf⟩ := recode_exists h
  have hs' : (shapeUnion (fun i => (S i).image p)).Nonempty := by
    rw [typed_image_union]
    exact hs.image _
  obtain ⟨A,_,hcov,he⟩ := typed_window_exists (D.image p) w hs'
  rw [← he]
  refine le_trans (typed_window_le (A := fun i => (A i).image f) hw ?_) ?_
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨i,s,hs,hc'⟩ := hcov (p a) (mem_image_of_mem _ ha)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
    have ht : a-z ∈ T :=
      hc (mem_sub.mpr ⟨a,ha,z,shapeUnion_mem.mpr ⟨i,hz⟩,rfl⟩)
    refine ⟨i,_,mem_image_of_mem q hz,?_⟩
    rw [← map_sub, ← hf _ ht, map_sub]
    exact mem_image_of_mem _ hc'
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr card_image_le) (hw i)

theorem typed_recode (h : SameFibres T p q) (hc : D - shapeUnion S ⊆ T)
    (hs : (shapeUnion S).Nonempty) (hw : ∀ i, 0 ≤ w i) :
    typedWindow (D.image p) (fun i => (S i).image p) w =
      typedWindow (D.image q) (fun i => (S i).image q) w :=
  le_antisymm (typed_recode_le (fibres_symm h) hc hs hw) (typed_recode_le h hc hs hw)

end

variable {k : ℕ} {b : Fin k} {K J : AddSubgroup (Gamma k)} {S : I → Finset (Gamma k)}

noncomputable def mappedShapes (K : AddSubgroup (Gamma k)) (S : I → Finset (Gamma k))
    (i : I) : Finset (Gamma k ⧸ K) := (S i).image (QuotientAddGroup.mk' K)

theorem mapped_union (K : AddSubgroup (Gamma k)) (hs : shapeUnion S = marks b) :
    shapeUnion (mappedShapes K S) = shape b K := by
  rw [shape, ← hs]
  exact typed_image_union _ _

theorem typed_table_window (b : Fin k) {K J : AddSubgroup (Gamma k)} {t : ℕ}
    (ht : 1 ≤ t) (h : SameTable t K J) {S : I → Finset (Gamma k)}
    (hs : shapeUnion S = marks b) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) :
    typedWindow (demands b K t) (mappedShapes K S) w =
      typedWindow (demands b J t) (mappedShapes J S) w := by
  rw [← demand_image, ← demand_image]
  apply typed_recode (S := S) (fibres_of_table b h) _ _ hw
  · rw [hs, demandRows_sub b t ht]
  · rw [hs]
    exact ⟨_,mem_image_of_mem _ (mem_univ b)⟩

end CoveringTheory
