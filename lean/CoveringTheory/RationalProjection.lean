import CoveringTheory.GridDense
import Mathlib.LinearAlgebra.FreeModule.PID

/-! A simultaneous rational approximation fixing the given subgroup.
The nonzero Smith factors may have arbitrary absolute value. -/
namespace CoveringTheory
open Filter Topology

variable {G V ι κ : Type*} [AddCommGroup G] [NormedAddCommGroup V]
  {L : AddSubgroup G} {j : L →+ V} {P : G →+ V}

/-- A constrained basis direction already lies in a positive-denominator grid. -/
theorem grid_of_multiple (hp : Projects L j P) {a : ℤ} (ha : a ≠ 0) (x : G)
    (hx : a • x ∈ L) : ∃ D : ℕ, 0 < D ∧ P x ∈ grid j D := by
  refine ⟨a.natAbs, Int.natAbs_pos.mpr ha, (mem_grid _ _ _).mpr ?_⟩
  have hm : a.natAbs • x ∈ L := by
    rcases Int.natAbs_eq a with h | h
    · rwa [h, natCast_zsmul] at hx
    · rwa [h, neg_zsmul, natCast_zsmul, L.neg_mem_iff] at hx
  refine ⟨⟨_,hm⟩, ?_⟩
  rw [← hp]
  exact map_nsmul P _ _

variable {r : ℕ} (d : Basis.SmithNormalForm L.toIntSubmodule κ r)

theorem smith_direction_grid (hp : Projects L j P) {i : κ} (hi : i ∈ Set.range d.f) :
    ∃ D : ℕ, 0 < D ∧ P (d.bM i) ∈ grid j D := by
  obtain ⟨l,rfl⟩ := hi
  have hne : d.a l ≠ 0 := by
    intro hz
    apply d.bN.ne_zero l
    apply Subtype.ext
    rw [d.snf, hz, zero_smul]
    rfl
  apply grid_of_multiple hp hne
  rw [← d.snf]
  exact (d.bN l).property

variable [Fintype κ]

theorem smith_agree (hp : Projects L j P) {p : G →+ V}
    (h : ∀ i ∈ Set.range d.f, p (d.bM i) = P (d.bM i)) :
    Projects L j p := by
  intro l
  rw [← hp l, ← d.bM.sum_repr (l : G), map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ Set.range d.f
  · rw [map_zsmul, map_zsmul, h i hi]
  · have hz : d.bM.repr (l : G) i = 0 :=
      d.repr_eq_zero_of_nmem_range ⟨l.val, l.property⟩ hi
    rw [hz, zero_smul, map_zero, map_zero]

theorem pointwise_of_basis (a : Basis κ ℤ G) (p : ℕ → G →+ V)
    (h : ∀ i, Tendsto (fun n => p n (a i)) atTop (𝓝 (P (a i)))) (x : G) :
    Tendsto (fun n => p n x) atTop (𝓝 (P x)) := by
  have hs := tendsto_finset_sum Finset.univ (fun i _ => (h i).zsmul (a.repr x i))
  simpa only [← map_zsmul, ← map_sum, a.sum_repr] using hs

variable [InnerProductSpace ℝ V] [Fintype ι] [Module.Free ℤ G] [Module.Finite ℤ G]

theorem rational_projection (b : Basis ι ℝ V) (e : Basis ι ℤ L)
    (hjb : ∀ i, j (e i) = b i) (hp : Projects L j P) :
    ∃ p : ℕ → G →+ V, (∀ n, Projects L j (p n)) ∧ (∀ n, RationalOn j (p n)) ∧
      ∀ x, Tendsto (fun n => p n x) atTop (𝓝 (P x)) := by
  classical
  obtain ⟨r, a⟩ := L.toIntSubmodule.smithNormalForm (Module.finBasis ℤ G)
  let I := Fin (Module.finrank ℤ G)
  have aux (i : I) : ∃ u : ℕ → V, (∀ n, ∃ D : ℕ, 0 < D ∧ u n ∈ grid j D) ∧
      Tendsto u atTop (𝓝 (P (a.bM i))) ∧ (i ∈ Set.range a.f → ∀ n, u n = P (a.bM i)) := by
    by_cases hi : i ∈ Set.range a.f
    · exact ⟨fun _ => P (a.bM i), fun _ => smith_direction_grid a hp hi,
        tendsto_const_nhds, fun _ _ => rfl⟩
    · obtain ⟨u,hu,hl⟩ := grid_sequence b e hjb (P (a.bM i))
      exact ⟨u,hu,hl,fun h => (hi h).elim⟩
  choose u hu ht he using aux
  let p (n : ℕ) := (a.bM.constr ℤ (fun i => u i n)).toAddMonoidHom
  have hval (n : ℕ) (i : I) : p n (a.bM i) = u i n :=
    a.bM.constr_basis ℤ (fun l => u l n) i
  refine ⟨p, fun n => smith_agree a hp ?_, fun n => (rationalOn_iff b e hjb a.bM _).mpr ?_,
    pointwise_of_basis a.bM p ?_⟩
  · exact fun i hi => (hval n i).trans (he i hi n)
  · intro i
    rw [hval]
    exact (grid_rat_iff b e hjb _).mp (hu i n)
  · intro i
    simp only [hval]
    exact ht i

end CoveringTheory
