import CoveringTheory.Ambient
import CoveringTheory.SmallExpansion
import CoveringTheory.RadiusTest
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.DivisionRing

namespace CoveringTheory
open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G]

/-- An integral generating set contains a family independent over the integers
of full rank. The choice is made after passing to rational coordinates. -/
theorem independent_generators [AddGroup.FG G] [Module.Free ℤ G] {S : Finset G}
    (hgen : AddSubgroup.closure (S : Set G) = ⊤) :
    ∃ b : Fin (Module.finrank ℤ G) → G, LinearIndependent ℤ b ∧ ∀ i, b i ∈ S := by
  letI : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let d := Module.finrank ℤ G
  let e := Module.finBasis ℤ G
  let j : G →+ (Fin d → ℚ) :=
    { toFun := fun x i => (e.repr x i : ℚ)
      map_zero' := by funext i; simp
      map_add' := by intro x y; funext i; simp }
  let v : S → Fin d → ℚ := fun a => j a.val
  let U := Submodule.span ℚ (Set.range v)
  have hu : (⊤ : AddSubgroup G) ≤ U.toAddSubgroup.comap j := by
    rw [← hgen]
    exact (AddSubgroup.closure_le _).mpr fun x hx => Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
  have hv : (⊤ : Submodule ℚ (Fin d → ℚ)) ≤ U := by
    rw [← (Pi.basisFun ℚ (Fin d)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h : j (e i) = Pi.basisFun ℚ (Fin d) i := by
      funext l
      simp [j, Pi.basisFun_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]
    rw [← h]
    exact hu (AddSubgroup.mem_top _)
  obtain ⟨ι,a,ha,hspan,hi⟩ := exists_linearIndependent' ℚ v
  letI : Fintype ι := Fintype.ofInjective a ha
  let B := Basis.mk hi (hspan.symm ▸ hv)
  have hcard : Fintype.card ι = d := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  let f : Fin d ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let b : Fin d → G := fun i => (a (f i)).val
  refine ⟨b, ?_, fun i => (a (f i)).property⟩
  apply LinearIndependent.of_comp j.toIntLinearMap
  exact (hi.comp f f.injective).restrict_scalars' ℤ

theorem independent_config {r : ℕ} {b : Fin r → G} (hb : LinearIndependent ℤ b) :
    Function.Injective (configMap (Fin.cons (α := fun _ => G) 0 b)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  change (∑ i, x.val i • Fin.cons (α := fun _ => G) 0 b i) = 0 at hx
  rw [Fin.sum_univ_succ] at hx
  simp only [Fin.cons_zero, Fin.cons_succ, smul_zero, zero_add] at hx
  have hk := Fintype.linearIndependent_iff.mp hb (fun i => x.val i.succ) hx
  have hz : ∑ i, x.val i = 0 := x.property
  rw [Fin.sum_univ_succ] at hz
  simp [hk] at hz
  apply Subtype.ext
  funext i
  cases i using Fin.cases with
  | zero => exact hz
  | succ i => exact hk i

theorem independent_marks (k : ℕ) [NeZero k] :
    density (marks (0 : Fin k)) = 1 / (k : ℝ) := by
  have h := density_equiv (QuotientAddGroup.quotientBot (G := Gamma k))
    (shape_nonempty 0 ⊥)
  have he : (shape (0 : Fin k) ⊥).image QuotientAddGroup.quotientBot = marks 0 := by
    rw [shape, image_image]
    exact image_id'
  rw [he] at h
  exact h.symm.trans (freq_bot k)

theorem independent_bound [AddGroup.FG G] [Module.Free ℤ G] [DecidableEq G]
    {S : Finset G} (h0 : (0 : G) ∈ S) (hgen : AddSubgroup.closure (S : Set G) = ⊤) :
    density S ≤ 1 / ((Module.finrank ℤ G : ℝ) + 1) := by
  obtain ⟨b,hb,hS⟩ := independent_generators hgen
  let d := Module.finrank ℤ G
  let s : Fin (d + 1) → G := Fin.cons (α := fun _ => G) 0 b
  have hm : (marks (0 : Fin (d + 1))).Nonempty := univ_nonempty.image _
  have hsub : (marks (0 : Fin (d + 1))).image (configMap s) ⊆ S := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    rw [mark, config_root, show s 0 = 0 from rfl, sub_zero]
    cases i using Fin.cases with
    | zero => exact h0
    | succ i => simpa [s, Fin.cons_succ] using hS i
  apply (density_deletion (hm.image _) hsub).trans
  rw [ambient (configMap s) (independent_config hb) hm, independent_marks, Nat.cast_succ]

end CoveringTheory
