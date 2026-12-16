import CoveringTheory.ProjectionDefs
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Topology.Algebra.Module.Determinant

/-! Residue-class counting for a rational endomorphism in a fixed lattice basis.
The numerator map on W represents D A, and its range has index D^d det A. -/
namespace CoveringTheory

variable {W V ι : Type*} [AddCommGroup W] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [Fintype ι] [DecidableEq ι]
  (b : Basis ι ℝ V) (e : Basis ι ℤ W) {j : W →+ V} {A : V →L[ℝ] V} {D : ℕ}

/-- A common grid denominator induces a lattice endomorphism. -/
theorem grid_numerator (hj : Function.Injective j)
    (hD : ∀ w, A (j w) ∈ grid j D) :
    ∃ f : W →+ W, ∀ w, j (f w) = D • A (j w) := by
  choose g hg using fun w => (mem_grid j D _).mp (hD w)
  have hz : g 0 = 0 := hj (by simp [hg])
  have hadd (x y : W) : g (x+y) = g x + g y := by
    apply hj
    rw [map_add, hg, hg, hg, map_add, map_add, smul_add]
  exact ⟨⟨⟨g,hz⟩,hadd⟩,hg⟩

theorem grid_numerator_det (hjb : ∀ i, j (e i) = b i) {f : W →+ W}
    (hf : ∀ w, j (f w) = D • A (j w)) :
    (e.det (fun i => f (e i)) : ℝ) = (D : ℝ)^Module.finrank ℤ W * A.det := by
  have hm : (e.toMatrix (fun i => f (e i))).map (algebraMap ℤ ℝ) =
      (D : ℝ) • LinearMap.toMatrix b b (A : V →ₗ[ℝ] V) := by
    ext i l
    rw [Matrix.map_apply, Basis.toMatrix_apply, Matrix.smul_apply, LinearMap.toMatrix_apply, smul_eq_mul]
    change (e.repr (f (e l)) i : ℝ) = (D : ℝ) * b.repr (A (b l)) i
    rw [← lattice_repr b e hjb, hf, hjb, ← Nat.cast_smul_eq_nsmul ℝ,
      map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [Basis.det_apply]
  change algebraMap ℤ ℝ _ = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, hm, Matrix.det_smul, LinearMap.det_toMatrix,
    Module.finrank_eq_card_basis e]

variable [FiniteDimensional ℝ V]

theorem grid_range_index (hj : Function.Injective j) (hjb : ∀ i, j (e i) = b i)
    (ha : 0 < A.det) (hd : 0 < D) {f : W →+ W}
    (hf : ∀ w, j (f w) = D • A (j w)) :
    (f.range.index : ℝ) = (D : ℝ)^Module.finrank ℤ W * A.det := by
  have hinj : Function.Injective f := by
    intro x y h
    have he := congrArg j h
    rw [hf, hf, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at he
    have he' := congrArg (fun v : V => (D : ℝ)⁻¹ • v) he
    simp only [inv_smul_smul₀ (show (D : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hd.ne')] at he'
    exact hj ((LinearMap.equivOfDetNeZero (A : V →ₗ[ℝ] V) ha.ne').injective he')
  let c := e.map (AddMonoidHom.ofInjective hinj).toIntLinearEquiv
  rw [AddSubgroup.index_eq_natAbs_det e f.range c]
  change ((e.det (fun i => f (e i))).natAbs : ℝ) = _
  rw [Nat.cast_natAbs, Int.cast_abs, grid_numerator_det b e hjb hf]
  exact abs_of_pos (mul_pos (pow_pos (Nat.cast_pos.mpr hd) _) ha)

theorem grid_index_bound {E : Finset V} (hj : Function.Injective j)
    (hjb : ∀ i, j (e i) = b i) (ha : 0 < A.det) (hd : 0 < D)
    (hD : ∀ w, A (j w) ∈ grid j D) (hE : ∀ x ∈ E, x ∈ grid j D)
    (hne : ∀ x ∈ E, ∀ y ∈ E, ∀ t : W, x-y = A (j t) → x=y) :
    (E.card : ℝ) ≤ (D : ℝ)^Module.finrank ℤ W * A.det := by
  obtain ⟨f, hf⟩ := grid_numerator hj hD
  have hidx := grid_range_index b e hj hjb ha hd hf
  letI : f.range.FiniteIndex := by
    constructor
    have hpos : 0 < (f.range.index : ℝ) :=
      hidx.symm ▸ mul_pos (pow_pos (Nat.cast_pos.mpr hd) _) ha
    exact (Nat.cast_pos.mp hpos).ne'
  choose u hu using fun x : ↥E => (mem_grid j D _).mp (hE x x.property)
  let q := QuotientAddGroup.mk' f.range
  have hi : Function.Injective (fun x : ↥E => q (u x)) := by
    intro x y h
    obtain ⟨t,ht⟩ := (quotient_eq f.range _ _).mp h
    have he := congrArg j ht
    rw [hf, map_sub, hu, hu, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ] at he
    have he' := congrArg (fun v : V => (D : ℝ)⁻¹ • v) he
    simp only [inv_smul_smul₀ (show (D : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hd.ne')] at he'
    exact Subtype.ext (hne x x.property y y.property t he'.symm)
  rw [← hidx, Nat.cast_le, AddSubgroup.index_eq_card]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
    Nat.card_le_card_of_injective _ hi

end CoveringTheory
