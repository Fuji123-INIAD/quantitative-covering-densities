import CoveringTheory.WeightedCore

/-! Different periods for the centre sets of different types give exactly
the same weighted fractions as a single common period. -/
namespace CoveringTheory
open Finset
variable {I G : Type*} [Fintype I] [AddCommGroup G]

def separateTypedQuot (P : I → AddSubgroup G) (S : I → Finset G)
    (C : ∀ i, Finset (G ⧸ P i)) : Prop :=
  ∀ x : G, ∃ i, ∃ s ∈ S i, QuotientAddGroup.mk' (P i) (x-s) ∈ C i

def separateTypedFractions (S : I → Finset G) (w : I → ℝ) : Set ℝ :=
  {r | ∃ (P : I → AddSubgroup G) (f : ∀ i, Fintype (G ⧸ P i))
    (C : ∀ i, Finset (G ⧸ P i)), separateTypedQuot P S C ∧
    r = ∑ i, w i * ((C i).card / (@Fintype.card (G ⧸ P i) (f i) : ℝ))}

theorem common_typed_period (P : I → AddSubgroup G) [f : ∀ i, Fintype (G ⧸ P i)]
    {S : I → Finset G} {C : ∀ i, Finset (G ⧸ P i)} (hc : separateTypedQuot P S C) :
    ∃ (fi : Fintype (G ⧸ ⨅ i, P i)) (B : I → Finset (G ⧸ ⨅ i, P i)),
      typedQuot (QuotientAddGroup.mk' (⨅ i, P i)) S B ∧
      (∀ i x, QuotientAddGroup.mk' (⨅ i, P i) x ∈ B i ↔ QuotientAddGroup.mk' (P i) x ∈ C i) ∧
      ∀ i, (B i).card / (@Fintype.card (G ⧸ ⨅ i, P i) fi : ℝ) =
        (C i).card / (Fintype.card (G ⧸ P i) : ℝ) := by
  let R := ⨅ i, P i
  letI : R.FiniteIndex := AddSubgroup.finiteIndex_iInf (f := P)
    (fun i => AddSubgroup.finiteIndex_of_finite_quotient)
  letI : Fintype (G ⧸ R) := AddSubgroup.fintypeQuotientOfFiniteIndex
  choose B hB he using fun i => refine_centres (show R ≤ P i from iInf_le P i) (C i)
  refine ⟨inferInstance,B,?_,hB,he⟩
  intro q
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective R q
  obtain ⟨i,s,hs,hx⟩ := hc x
  exact ⟨i,s,hs,by rw [← map_sub]; exact (hB i _).mpr hx⟩

omit [AddCommGroup G] in
theorem weightCost_div (C : I → Finset G) (w : I → ℝ) (d : ℝ) :
    weightCost w C / d = ∑ i, w i * ((C i).card / d) := by
  simp only [weightCost,div_eq_mul_inv,sum_mul,mul_assoc]

theorem weighted_period (S : I → Finset G) (w : I → ℝ) :
    separateTypedFractions S w = typedFractions S w := by
  apply Set.Subset.antisymm
  · rintro _ ⟨P,f,C,hc,rfl⟩
    obtain ⟨fi,B,hB,_,he⟩ := common_typed_period P hc
    refine ⟨_,fi,B,hB,?_⟩
    rw [weightCost_div]
    exact sum_congr rfl (fun i _ => by rw [he])
  · rintro _ ⟨P,fi,C,hc,rfl⟩
    refine ⟨fun _ => P,fun _ => fi,C,?_,?_⟩
    · intro x
      obtain ⟨i,s,hs,hx⟩ := hc (QuotientAddGroup.mk' P x)
      exact ⟨i,s,hs,by rw [map_sub]; exact hx⟩
    · exact weightCost_div C w _

end CoveringTheory
