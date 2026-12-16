import CoveringTheory.WeightedLower
import CoveringTheory.WeightedUpper

namespace CoveringTheory
open Finset
open scoped Pointwise
variable {I G : Type*} [Fintype I] [AddCommGroup G] [DecidableEq G]
  {S : I → Finset G} {E F : Finset G} {w : I → ℝ}

theorem weighted_density_lower (hw : ∀ i, 0 ≤ w i) (hs : (shapeUnion S).Nonempty)
    (hf : F.Nonempty) :
    typedWindow F S w / (F - shapeUnion S).card ≤ typedDensity S w := by
  classical
  refine le_csInf (typed_nonempty w hs) ?_
  rintro _ ⟨P,fi,C,hc,rfl⟩
  obtain ⟨s,hs'⟩ := hs
  obtain ⟨f,hf'⟩ := hf
  have hd : 0 < (F - shapeUnion S).card :=
    card_pos.mpr ⟨_,mem_sub.mpr ⟨f,hf',s,hs',rfl⟩⟩
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  rw [mul_comm,mul_comm (weightCost w C)]
  exact weighted_lower F hw hc

theorem weighted_density_upper [AddGroup.FG G] (hw : ∀ i, 0 ≤ w i)
    (hs : (shapeUnion S).Nonempty) (he : E.Nonempty) (h : E + shapeUnion S ⊆ F) :
    typedDensity S w ≤ typedWindow F S w / E.card := by
  classical
  obtain ⟨P,hP,hp⟩ := separate_finite E
  letI : P.FiniteIndex := hP
  letI : Fintype (G ⧸ P) := AddSubgroup.fintypeQuotientOfFiniteIndex
  obtain ⟨C,ho⟩ := typed_optimal_exists (QuotientAddGroup.mk' P) w hs
  refine (csInf_le (typed_bdd S hw) ⟨P,inferInstance,C,ho.1,rfl⟩).trans ?_
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr (card_pos.mpr he))).mpr
  rw [mul_comm,mul_comm (typedWindow F S w)]
  exact weighted_upper hw h hp ho

theorem weighted_window [AddGroup.FG G] (hw : ∀ i, 0 ≤ w i) (hs : (shapeUnion S).Nonempty)
    (he : E.Nonempty) :
    typedWindow (E + shapeUnion S) S w / (E + shapeUnion S - shapeUnion S).card ≤
      typedDensity S w ∧
    typedDensity S w ≤ typedWindow (E + shapeUnion S) S w / E.card := by
  refine ⟨weighted_density_lower hw hs ?_,weighted_density_upper hw hs he (Finset.Subset.refl _)⟩
  obtain ⟨s,hs'⟩ := hs
  obtain ⟨e,he'⟩ := he
  exact ⟨_,mem_add.mpr ⟨e,he',s,hs',rfl⟩⟩

theorem weighted_nonneg (hw : ∀ i, 0 ≤ w i) (hs : (shapeUnion S).Nonempty) :
    0 ≤ typedDensity S w := by
  refine le_csInf (typed_nonempty w hs) ?_
  rintro _ ⟨P,fi,C,hc,rfl⟩
  exact div_nonneg (weight_nonneg hw C) (Nat.cast_nonneg _)

theorem weighted_free [AddGroup.FG G] (hs : (shapeUnion S).Nonempty) :
    typedDensity S (fun _ => 0) = 0 := by
  obtain ⟨A,_,_,he⟩ := typed_window_exists ({0} + shapeUnion S) (fun _ => 0) hs
  simp [weightCost] at he
  apply le_antisymm _ (weighted_nonneg (fun _ => le_rfl) hs)
  have h := (weighted_window (fun _ => le_rfl : ∀ _ : I, (0:ℝ) ≤ 0) hs
    (singleton_nonempty (0 : G))).2
  simpa [← he] using h

end CoveringTheory
