import CoveringTheory.ScheduleDefs
import CoveringTheory.Transfer

/-! Integer rank, rational spans and scalar extension for rational Euclidean rows. -/
namespace CoveringTheory
variable {k : ℕ}

/-- Pass from a free integer basis to its image over the fraction field. -/
theorem basis_rat_independent {W M ι : Type*} [AddCommGroup W] [AddCommGroup M]
    [Module ℚ M] (e : Basis ι ℤ W) (f : W →+ M) (hf : Function.Injective f) :
    LinearIndependent ℚ (fun i => f (e i)) := by
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  exact e.linearIndependent.map' f.toIntLinearMap (LinearMap.ker_eq_bot.mpr hf)

theorem relationRank_eq (K : AddSubgroup (Gamma k)) :
    relationRank K = Module.finrank ℤ K := by
  letI : Module.Finite ℤ (Gamma k) := Module.Finite.iff_addGroup_fg.mpr (gamma_fg k)
  letI : Module.Free ℤ (Gamma k) := by
    change Module.Free ℤ (zeroSum k).toIntSubmodule
    infer_instance
  letI := lattice_finite K
  letI := lattice_free K
  let e := Module.finBasis ℤ K
  let f : K →+ (Fin k → ℚ) := (ratRowHom k).comp K.subtype
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (ratRow_injective h)
  have hspan : rationalSpan (K : Set (Gamma k)) =
      Submodule.span ℚ (Set.range fun i => f (e i)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,rfl⟩
      change f ⟨a,ha⟩ ∈ _
      rw [← e.sum_repr ⟨a,ha⟩, map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨(e i).val,(e i).property,rfl⟩
  rw [relationRank, hspan, finrank_span_eq_card (basis_rat_independent e f hf), Fintype.card_fin]

/-- Test every coefficient of a putative real relation using rational linear
functionals. The coordinates of the vectors are rational, so each such test
again produces a rational relation. -/
theorem rational_independent {W : Type*} [AddCommGroup W] {ι : Type*} [Fintype ι]
    (e : Basis ι ℤ W) (f : W →+ RowSpace k) (hf : Function.Injective f)
    (hr : ∀ w, RatVec (f w)) : LinearIndependent ℝ (fun i => f (e i)) := by
  classical
  have hq := basis_rat_independent e f hf
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have test (φ : ℝ →ₗ[ℚ] ℚ) : φ (c i) = 0 := by
    apply Fintype.linearIndependent_iff.mp hq (fun l => φ (c l)) _ i
    ext a
    let p : RowSpace k →L[ℝ] ℝ := PiLp.proj 2 _ a
    have hs : ∑ l, c l * f (e l) a = 0 := by
      have h := congrArg p hc
      rw [map_sum, map_zero] at h
      simp only [map_smul, smul_eq_mul] at h
      exact h
    have he : ∑ l, φ (c l) • f (e l) a = 0 := by
      have h := congrArg φ hs
      rw [map_sum, map_zero] at h
      replace h := congrArg (fun r : ℚ => (r : ℝ)) h
      dsimp only at h
      rw [Rat.cast_sum, Rat.cast_zero] at h
      refine Eq.trans (Finset.sum_congr rfl ?_) h
      intro l _
      obtain ⟨q,hq'⟩ := hr (e l) a
      rw [hq', mul_comm, ← smul_eq_mul, Rat.cast_smul_eq_qsmul, map_smul, smul_eq_mul,
        Rat.cast_mul, ← Rat.cast_smul_eq_qsmul ℝ, smul_eq_mul, mul_comm]
    change p (∑ l, φ (c l) • f (e l)) = 0
    rw [map_sum]
    exact he
  let d := Module.Free.chooseBasis ℚ ℝ
  apply d.repr.injective
  rw [map_zero]
  ext l
  exact test (d.coord l)

end CoveringTheory
