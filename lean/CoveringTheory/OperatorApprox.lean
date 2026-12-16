import CoveringTheory.ProjectionDefs

namespace CoveringTheory
open Filter Topology
open scoped RealInnerProductSpace

variable {G W V ι : Type*} [AddCommGroup G] [AddCommGroup W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {j : W →+ V} {P : G →+ V} {T : Finset G} {A B : V →L[ℝ] V}

theorem operator_dense [FiniteDimensional ℝ V] [Fintype ι] (b : Basis ι ℝ V)
    (e : Basis ι ℤ W) (hjb : ∀ i, j (e i) = b i)
    (hd : Dense {v : V | ∃ D : ℕ, 0 < D ∧ v ∈ grid j D}) :
    Dense {B : V →L[ℝ] V | RationalOn j (B.toLinearMap.toAddMonoidHom.comp j)} := by
  let g : (ι → V) ≃ₗ[ℝ] (V →L[ℝ] V) :=
    (b.constr ℝ).trans LinearMap.toContinuousLinearMap
  have h := g.surjective.denseRange.dense_image g.toLinearMap.continuous_of_finiteDimensional
    (dense_pi (s := fun _ : ι => {v : V | ∃ D : ℕ, 0 < D ∧ v ∈ grid j D})
      Set.univ (fun _ _ => hd))
  apply h.mono
  rintro _ ⟨f,hf,rfl⟩
  apply (rationalOn_iff b e hjb e _).mpr
  intro k
  change ∀ i, ∃ q : ℚ, b.repr (b.constr ℝ f (j (e k))) i = (q : ℝ)
  rw [hjb, Basis.constr_basis]
  exact (grid_rat_iff b e hjb _).mp (hf k (Set.mem_univ _))

theorem strict_of_close (hj : Function.Injective j) (ha : ProjectionBound j P T A)
    {u : ℝ} (h : dist B (A + u • (1 : V →L[ℝ] V)) < u) :
    StrictProjection j P T B := by
  intro t ht a hA b hB
  have hn : 0 < ‖j t‖ := norm_pos_iff.mpr (fun he => ht (hj (he.trans (map_zero j).symm)))
  let C := A + u • (1 : V →L[ℝ] V) - B
  have hc : ‖C‖ < u := by rwa [dist_comm,dist_eq_norm] at h
  have hu : ⟪C (j t), j t⟫ < u * ‖j t‖^2 := by
    calc
      _ ≤ ‖C (j t)‖ * ‖j t‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ < u * ‖j t‖ * ‖j t‖ := mul_lt_mul_of_pos_right
        ((C.le_opNorm _).trans_lt (mul_lt_mul_of_pos_right hc hn)) hn
      _ = _ := by ring
  change ⟪A (j t) + u • j t - B (j t), j t⟫ < _ at hu
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hu
  linarith only [hu,ha t ht a hA b hB]

theorem pass_expansion {f : (V →L[ℝ] V) → ℝ} (hf : Continuous f) {r : ℝ}
    (h : ∀ u : ℝ, 0 < u → r ≤ f (A + u • (1 : V →L[ℝ] V))) : r ≤ f A := by
  have ht : Continuous (fun u : ℝ => f (A + u • (1 : V →L[ℝ] V))) :=
    hf.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hz := (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using ge_of_tendsto hz (show ∀ᶠ u : ℝ in 𝓝[>] 0,
    r ≤ f (A + u • (1 : V →L[ℝ] V)) from
      eventually_mem_nhdsWithin.mono (fun u hu => h u hu))

theorem pass_operator (hj : Function.Injective j) (ha : ProjectionBound j P T A)
    (hd : Dense {B : V →L[ℝ] V | RationalOn j (B.toLinearMap.toAddMonoidHom.comp j)})
    {f : (V →L[ℝ] V) → ℝ} (hf : Continuous f) {r : ℝ}
    (h : ∀ B : V →L[ℝ] V, RationalOn j (B.toLinearMap.toAddMonoidHom.comp j) →
      StrictProjection j P T B → r ≤ f B) : r ≤ f A := by
  apply pass_expansion hf
  intro u hu
  let A' := A + u • (1 : V →L[ℝ] V)
  by_contra! hl
  have he : ∀ᶠ B in 𝓝 A', f B < r := hf.continuousAt.eventually
    (gt_mem_nhds (show f A' < r from hl))
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨B,hB,hc⟩ := hd.exists_dist_lt A' (lt_min hδ hu)
  rw [dist_comm] at hc
  exact not_le.mpr (hb (lt_min_iff.mp hc).1) (h B hB (strict_of_close hj ha (lt_min_iff.mp hc).2))

end CoveringTheory
