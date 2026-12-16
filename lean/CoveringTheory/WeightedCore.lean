import Mathlib.Data.Finset.Max
import CoveringTheory.Density
import CoveringTheory.Refinement

namespace CoveringTheory
open Finset
open scoped Pointwise
variable {I G Q : Type*} [Fintype I] [AddCommGroup G] [AddCommGroup Q]

def weightCost (w : I → ℝ) (A : I → Finset G) : ℝ :=
  ∑ i, w i * (A i).card

def typedCover (F : Finset G) (S A : I → Finset G) :=
  ∀ f ∈ F, ∃ i, ∃ s ∈ S i, f - s ∈ A i

def typedQuot (p : G →+ Q) (S : I → Finset G) (C : I → Finset Q) :=
  ∀ q, ∃ i, ∃ s ∈ S i, q - p s ∈ C i

def typedOptimal (p : G →+ Q) (S : I → Finset G) (w : I → ℝ) (C : I → Finset Q) :=
  typedQuot p S C ∧ ∀ B, typedQuot p S B → weightCost w C ≤ weightCost w B

def typedFractions (S : I → Finset G) (w : I → ℝ) : Set ℝ :=
  {r | ∃ (P : AddSubgroup G) (_ : Fintype (G ⧸ P)) (C : I → Finset (G ⧸ P)),
    typedQuot (QuotientAddGroup.mk' P) S C ∧
    r = weightCost w C / Fintype.card (G ⧸ P)}

noncomputable def typedDensity (S : I → Finset G) (w : I → ℝ) : ℝ :=
  sInf (typedFractions S w)

variable {F : Finset G} {S A B : I → Finset G} {w : I → ℝ}

omit [AddCommGroup G] in
theorem weight_nonneg (hw : ∀ i, 0 ≤ w i) (A : I → Finset G) : 0 ≤ weightCost w A :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)

omit [AddCommGroup G] in
theorem weight_mono (hw : ∀ i, 0 ≤ w i) (h : ∀ i, (A i).card ≤ (B i).card) :
    weightCost w A ≤ weightCost w B :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h i)) (hw i)

theorem typed_bdd (S : I → Finset G) (hw : ∀ i, 0 ≤ w i) : BddBelow (typedFractions S w) := by
  refine ⟨0,?_⟩
  rintro _ ⟨P,fi,C,_,rfl⟩
  exact div_nonneg (weight_nonneg hw C) (Nat.cast_nonneg _)

variable [DecidableEq G]

def shapeUnion (S : I → Finset G) := univ.biUnion S

def typedCosts (F : Finset G) (S : I → Finset G) (w : I → ℝ) : Set ℝ :=
  {r | ∃ A : I → Finset G, (∀ i, A i ⊆ F - S i) ∧ typedCover F S A ∧ r = weightCost w A}

noncomputable def typedWindow (F : Finset G) (S : I → Finset G) (w : I → ℝ) :=
  sInf (typedCosts F S w)

omit [AddCommGroup G] in
theorem shapeUnion_mem {s : G} : s ∈ shapeUnion S ↔ ∃ i, s ∈ S i := by
  simp [shapeUnion]

theorem typed_window_exists (F : Finset G) (w : I → ℝ) (hs : (shapeUnion S).Nonempty) :
    ∃ A : I → Finset G, (∀ i, A i ⊆ F - S i) ∧ typedCover F S A ∧
      weightCost w A = typedWindow F S w := by
  classical
  obtain ⟨s,h⟩ := hs
  obtain ⟨i,hi⟩ := shapeUnion_mem.mp h
  have hn : (typedCosts F S w).Nonempty := by
    refine ⟨_,fun l => F - S l,fun _ => Finset.Subset.refl _,?_,rfl⟩
    exact fun f hf => ⟨i,s,hi,mem_sub.mpr ⟨f,hf,s,hi,rfl⟩⟩
  let D := Fintype.piFinset (fun l => (F - S l).powerset)
  have hf : (typedCosts F S w).Finite := by
    apply (D.finite_toSet.image (weightCost w)).subset
    rintro _ ⟨A,ha,_,rfl⟩
    exact ⟨A,Fintype.mem_piFinset.mpr (fun l => mem_powerset.mpr (ha l)),rfl⟩
  have hu := hf.toFinset.isLeast_min' (hf.toFinset_nonempty.mpr hn)
  rw [hf.coe_toFinset] at hu
  obtain ⟨A,ha,hc,he⟩ := hu.1
  exact ⟨A,ha,hc,he.symm.trans hu.csInf_eq.symm⟩

theorem typed_window_le (hw : ∀ i, 0 ≤ w i) (hc : typedCover F S A) :
    typedWindow F S w ≤ weightCost w A := by
  let B := fun i => A i ∩ (F - S i)
  have hb : typedCover F S B := by
    intro f hf
    obtain ⟨i,s,hs,hy⟩ := hc f hf
    exact ⟨i,s,hs,mem_inter.mpr ⟨hy,mem_sub.mpr ⟨f,hf,s,hs,rfl⟩⟩⟩
  have hd : BddBelow (typedCosts F S w) := by
    refine ⟨0,?_⟩
    rintro _ ⟨C,_,_,rfl⟩
    exact weight_nonneg hw C
  exact (csInf_le hd ⟨B,fun _ => inter_subset_right,hb,rfl⟩).trans
    (weight_mono hw (fun _ => card_le_card inter_subset_left))

theorem typed_optimal_exists [Fintype Q] (p : G →+ Q) (w : I → ℝ)
    (hs : (shapeUnion S).Nonempty) : ∃ C, typedOptimal p S w C := by
  classical
  obtain ⟨s,h⟩ := hs
  obtain ⟨i,hi⟩ := shapeUnion_mem.mp h
  let D := {C | typedQuot p S C}
  have hn : D.Nonempty := ⟨fun _ => univ,fun q => ⟨i,s,hi,mem_univ _⟩⟩
  obtain ⟨C,hC,hm⟩ := D.toFinite.toFinset.exists_min_image (weightCost w)
    (D.toFinite.toFinset_nonempty.mpr hn)
  simp only [Set.Finite.mem_toFinset] at hC hm
  exact ⟨C,hC,fun _ h => hm _ h⟩

theorem typed_nonempty (w : I → ℝ) (hs : (shapeUnion S).Nonempty) :
    (typedFractions S w).Nonempty := by
  let P := (⊤ : AddSubgroup G)
  letI : Fintype (G ⧸ P) := Fintype.ofFinite _
  obtain ⟨C,hC⟩ := typed_optimal_exists (QuotientAddGroup.mk' P) w hs
  exact ⟨_,P,inferInstance,C,hC.1,rfl⟩

end CoveringTheory
