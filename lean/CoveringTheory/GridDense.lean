import CoveringTheory.ProjectionDefs

/-! The union of positive-denominator grids is dense in the real span. -/
namespace CoveringTheory
open Filter Topology

variable {W V ι : Type*} [AddCommGroup W] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [Fintype ι]
  (b : Basis ι ℝ V) (e : Basis ι ℤ W) {j : W →+ V}

theorem grid_dense (hjb : ∀ i, j (e i) = b i) :
    Dense {v : V | ∃ D : ℕ, 0 < D ∧ v ∈ grid j D} := by
  let f : (ι → ℚ) → (ι → ℝ) := fun q i => (q i : ℝ)
  have hd : DenseRange f := DenseRange.piMap
    (f := fun _ : ι => fun r : ℚ => (r : ℝ)) (fun _ => Rat.denseRange_cast)
  have h := b.equivFunL.symm.surjective.denseRange.comp hd b.equivFunL.symm.continuous
  refine Dense.mono ?_ h
  rintro _ ⟨q, rfl⟩
  apply (grid_rat_iff b e hjb _).mpr
  intro i
  refine ⟨q i, ?_⟩
  rw [← Basis.equivFunL_apply, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]

theorem grid_sequence (hjb : ∀ i, j (e i) = b i) (x : V) :
    ∃ u : ℕ → V, (∀ n, ∃ D : ℕ, 0 < D ∧ u n ∈ grid j D) ∧ Tendsto u atTop (𝓝 x) :=
  mem_closure_iff_seq_limit.mp (grid_dense b e hjb x)

end CoveringTheory
