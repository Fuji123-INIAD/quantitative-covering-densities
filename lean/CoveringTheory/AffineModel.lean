import CoveringTheory.SmallExpansion
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! REV3 Proposition A.3. Taking the two base marks as origins identifies
rational affine equivalence with a linear isomorphism of difference spans. -/
namespace CoveringTheory
open Finset

variable {k : ℕ} {V W : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

def differenceSpan (b : Fin k) (u : Fin k → V) : Submodule ℚ V :=
  Submodule.span ℚ (Set.range fun i => u i - u b)

def differencePoint (b : Fin k) (u : Fin k → V) (i : Fin k) : differenceSpan b u :=
  ⟨u i - u b, Submodule.subset_span (Set.mem_range_self i)⟩

def RationalAffine (b : Fin k) (u : Fin k → V) (v : Fin k → W) : Prop :=
  ∃ e : differenceSpan b u ≃ₗ[ℚ] differenceSpan b v,
    ∀ i, e (differencePoint b u i) = differencePoint b v i

noncomputable def differenceMap (b : Fin k) (u : Fin k → V) : (Fin k → ℚ) →ₗ[ℚ] V :=
  Fintype.linearCombination ℚ (fun i => u i - u b)

theorem differenceMap_apply (b : Fin k) (u : Fin k → V) (c : Fin k → ℚ) :
    differenceMap b u c = ∑ i, c i • (u i - u b) := rfl

theorem differenceMap_single (b : Fin k) (u : Fin k → V) (i : Fin k) :
    differenceMap b u (Pi.single i 1) = u i - u b := by
  simp [differenceMap_apply, Pi.single_apply, ite_smul]

noncomputable def differenceQuotient (b : Fin k) (u : Fin k → V) :
    ((Fin k → ℚ) ⧸ LinearMap.ker (differenceMap b u)) ≃ₗ[ℚ] differenceSpan b u :=
  (differenceMap b u).quotKerEquivRange.trans
    (LinearEquiv.ofEq _ _ (Fintype.range_linearCombination ℚ (fun i => u i - u b)))

theorem differenceQuotient_single (b : Fin k) (u : Fin k → V) (i : Fin k) :
    differenceQuotient b u (Submodule.Quotient.mk (Pi.single i 1)) = differencePoint b u i := by
  apply Subtype.ext
  change ((differenceMap b u).quotKerEquivRange (Submodule.Quotient.mk (Pi.single i 1))).val =
    u i - u b
  rw [LinearMap.quotKerEquivRange_apply_mk, differenceMap_single]

theorem differenceMap_zero (b : Fin k) (u : Fin k → V) (c : Fin k → ℚ) :
    differenceMap b u c = 0 ↔ (∑ i, c i • differencePoint b u i) = 0 := by
  rw [← (differenceSpan b u).subtype_injective.eq_iff, map_sum, map_zero]
  simp only [map_smul, Submodule.subtype_apply, differencePoint, differenceMap_apply]

theorem rationalAffine_iff_differenceKer (b : Fin k) (u : Fin k → V) (v : Fin k → W) :
    RationalAffine b u v ↔ LinearMap.ker (differenceMap b u) = LinearMap.ker (differenceMap b v) := by
  constructor
  · rintro ⟨e,he⟩
    ext c
    rw [LinearMap.mem_ker, LinearMap.mem_ker, differenceMap_zero, differenceMap_zero,
      ← e.injective.eq_iff]
    simp only [map_sum, map_smul, he, map_zero]
  · intro hk
    refine ⟨(differenceQuotient b u).symm.trans
      ((Submodule.quotEquivOfEq _ _ hk).trans (differenceQuotient b v)), ?_⟩
    intro i
    rw [← differenceQuotient_single b u i, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
      differenceQuotient_single]

theorem coefficients_clear (c : Fin k → ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ z : Fin k → ℤ, ∀ i, (n : ℚ) * c i = z i := by
  let d := fun i => (c i).den
  have hd (i : Fin k) : d i ∣ ∏ a, d a := dvd_prod_of_mem d (mem_univ i)
  choose r hr using hd
  refine ⟨∏ a, d a, prod_pos (fun i _ => (c i).den_pos), fun i => (r i : ℤ) * (c i).num, ?_⟩
  intro i
  rw [hr i, Nat.cast_mul, mul_comm, ← mul_assoc, mul_comm (c i), Rat.den_mul_eq_num]
  simp [d, mul_comm]

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

theorem differenceMap_int (b : Fin k) (s : Fin k → G) (j : G →+ V) (a : Gamma k) :
    differenceMap b (j ∘ s) (ratRow a) = j (configMap s a) := by
  have ha : ∑ i, a.val i = 0 := a.property
  change differenceMap b (j ∘ s) (ratRow a) = j (∑ i, a.val i • s i)
  simp only [differenceMap_apply, Function.comp_apply, ratRow, Int.cast_smul_eq_zsmul,
    smul_sub, sum_sub_distrib, map_sum, map_zsmul]
  rw [← sum_smul, ha, zero_smul, sub_zero]

/-- Clearing the denominators and subtracting at the base mark gives the
same integer row in every realization of the labelled configuration. -/
theorem differenceMap_cleared (b : Fin k) (s : Fin k → G)
    {j : G →+ V} (hj : Function.Injective j)
    {c : Fin k → ℚ} {n : ℕ} (hn : 0 < n) {z : Fin k → ℤ}
    (hz : ∀ i, (n : ℚ) * c i = z i) :
    differenceMap b (j ∘ s) c = 0 ↔ (∑ i, z i • root i b) ∈ (configMap s).ker := by
  have he : (n : ℚ) • differenceMap b (j ∘ s) c = j (configMap s (∑ i, z i • root i b)) := by
    simp only [differenceMap_apply, smul_sum, smul_smul, hz, Int.cast_smul_eq_zsmul,
      map_sum, map_zsmul, config_root, map_sub, Function.comp_apply]
  rw [AddMonoidHom.mem_ker, ← hj.eq_iff, ← he, map_zero, smul_eq_zero,
    or_iff_right (Nat.cast_ne_zero.mpr hn.ne')]

theorem rationalAffine_iff (b : Fin k) (s : Fin k → G) (t : Fin k → H)
    {j : G →+ V} {l : H →+ W} (hj : Function.Injective j) (hl : Function.Injective l) :
    RationalAffine b (j ∘ s) (l ∘ t) ↔ (configMap s).ker = (configMap t).ker := by
  rw [rationalAffine_iff_differenceKer]
  constructor
  · intro h
    ext a
    have ha := SetLike.ext_iff.mp h (ratRow a)
    rw [LinearMap.mem_ker, LinearMap.mem_ker, differenceMap_int, differenceMap_int,
      map_eq_zero_iff j hj, map_eq_zero_iff l hl] at ha
    exact ha
  · intro h
    ext c
    obtain ⟨n,hn,z,hz⟩ := coefficients_clear c
    rw [LinearMap.mem_ker, LinearMap.mem_ker, differenceMap_cleared b s hj hn hz,
      differenceMap_cleared b t hl hn hz, h]

theorem rational_realization (G : Type*) [AddCommGroup G] [Module.Free ℤ G]
    [Module.Finite ℤ G] :
    ∃ j : G →+ (Fin (Module.finrank ℤ G) → ℚ), Function.Injective j := by
  let e := Module.finBasis ℤ G
  let j : G →+ (Fin (Module.finrank ℤ G) → ℚ) :=
    { toFun := fun x i => (e.repr x i : ℚ)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
  refine ⟨j, ?_⟩
  intro x y h
  apply e.repr.injective
  ext i
  have hi : (e.repr x i : ℚ) = (e.repr y i : ℚ) := congrFun h i
  exact_mod_cast hi

end CoveringTheory
