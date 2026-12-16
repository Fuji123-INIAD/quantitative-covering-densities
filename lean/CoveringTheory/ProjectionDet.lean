import CoveringTheory.ProjectionDefs

namespace CoveringTheory
open scoped RealInnerProductSpace
open Set

variable {G W V : Type*} [AddCommGroup G] [AddCommGroup W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {j : W →+ V} {P : G →+ V} {T : Finset G} {A : V →L[ℝ] V}

theorem projection_coercive (hs : T.Nonempty) (ha : ProjectionBound j P T A)
    (hd : Dense {v : V | ∃ D : ℕ, 0 < D ∧ v ∈ grid j D}) :
    ∀ v : V, ‖v‖^2 ≤ ⟪A v,v⟫ := by
  obtain ⟨a,h⟩ := hs
  intro v
  refine closure_minimal (s := {v : V | ∃ D : ℕ, 0 < D ∧ v ∈ grid j D})
    (t := {v : V | ‖v‖^2 ≤ ⟪A v,v⟫}) ?_
    (isClosed_le (continuous_norm.pow 2) (A.continuous.inner continuous_id)) (hd v)
  rintro x ⟨D,hD,hx⟩
  obtain ⟨t,ht⟩ := (mem_grid _ _ _).mp hx
  have hle : ‖j t‖^2 ≤ ⟪A (j t),j t⟫ := by
    by_cases h0 : t = 0
    · simp [h0]
    simpa using ha t h0 a h a h
  rw [ht, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    mul_pow, map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq] at hle
  exact le_of_mul_le_mul_left hle (by positivity)

theorem coercive_det_ne (ha : ∀ v : V, ‖v‖^2 ≤ ⟪A v,v⟫) : A.det ≠ 0 := by
  intro h
  have hk := LinearMap.bot_lt_ker_of_det_eq_zero (f := A.toLinearMap) h
  apply hk.ne'
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have ht := ha x
  rw [show A x = 0 from hx, inner_zero_left] at ht
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg x])

theorem coercive_det_pos [FiniteDimensional ℝ V]
    (ha : ∀ v : V, ‖v‖^2 ≤ ⟪A v,v⟫) : 0 < A.det := by
  let f : ℝ → V →L[ℝ] V := fun u => 1 + u • (A - 1)
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hc : Continuous (fun u => (f u).det) := ContinuousLinearMap.continuous_det.comp hf
  have h0 : (f 0).det = 1 := by
    simp only [f, zero_smul, add_zero]
    change LinearMap.det (LinearMap.id : V →ₗ[ℝ] V) = 1
    rw [LinearMap.det_id]
  have h1 : (f 1).det = A.det := by simp [f]
  by_contra! hn
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show (0:ℝ) ∈ Icc (f 1).det (f 0).det by rw [h0,h1]; exact ⟨hn,zero_le_one⟩)
  apply coercive_det_ne (A := f u) _ he
  intro v
  change ‖v‖^2 ≤ ⟪v + u • (A v - v),v⟫
  rw [inner_add_left, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right (mul_nonneg hu.1 (sub_nonneg.mpr (ha v)))

end CoveringTheory
