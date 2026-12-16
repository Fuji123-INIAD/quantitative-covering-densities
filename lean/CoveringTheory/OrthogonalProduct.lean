import CoveringTheory.ProjectionDefs
import CoveringTheory.DirectionData

/-! REV3 Corollary 3.4, product for an orthogonal integer basis. -/
namespace CoveringTheory
open scoped RealInnerProductSpace
open Finset

variable {G V W ι : Type*} [AddCommGroup G] [AddCommGroup W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Integrality is needed at the step from absolute value to square. -/
theorem orthogonal_factor (n : ℤ) {a l w : ℝ} (hl : 0 < l)
    (ha : |l⁻¹ * a| ≤ w) :
    (n : ℝ) * ((n : ℝ) * l ^ 2) + (n : ℝ) * a ≤
      (n : ℝ) * ((1 + w / l) * ((n : ℝ) * l ^ 2)) := by
  have hn : |(n : ℝ)| ≤ (n : ℝ)^2 := by
    by_cases h : n = 0
    · simp [h]
    have hpos : 0 < |n| := abs_pos.mpr h
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast (show (1 : ℤ) ≤ |n| by omega)
    rw [← sq_abs, sq]
    exact le_mul_of_one_le_right (abs_nonneg _) h1
  have hb : |a| ≤ l * w := by
    rw [abs_mul, abs_inv, abs_of_pos hl] at ha
    exact (inv_mul_le_iff₀ hl).mp ha
  have hc : (n : ℝ) * a ≤ (n : ℝ)^2 * (l * w) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hn hb (abs_nonneg _) (sq_nonneg _)
  refine (add_le_add_left hc _).trans_eq ?_
  field_simp
  ring

theorem orthogonal_width (P : G →+ V) {T : Finset G} (v : V)
    {a c : G} (ha : a ∈ T) (hc : c ∈ T) :
    |‖v‖⁻¹ * ⟪P (a-c),v⟫| ≤ width P T (‖v‖⁻¹ • v) := by
  rw [← real_inner_smul_right, abs_le]
  refine ⟨neg_le.mp ?_, le_width P _ ha hc⟩
  rw [← inner_neg_left, ← map_neg, neg_sub]
  exact le_width P _ hc ha

variable [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)

omit [DecidableEq ι] in
theorem orthogonal_inner (horth : ∀ i k, i ≠ k → ⟪b i,b k⟫ = 0) (x : V) (i : ι) :
    ⟪b i,x⟫ = b.repr x i * ‖b i‖ ^ 2 := by
  calc
    _ = ⟪b i, ∑ k, b.repr x k • b k⟫ := by rw [b.sum_repr]
    _ = _ := by
      rw [inner_sum, sum_eq_single i]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      · intro k _ h
        rw [real_inner_smul_right, horth i k h.symm, mul_zero]
      · simp

variable [FiniteDimensional ℝ V]

theorem diagonal_operator (r : ι → ℝ) :
    ∃ A : V →L[ℝ] V, (∀ i, A (b i) = r i • b i) ∧ A.det = ∏ i, r i := by
  let A := LinearMap.toContinuousLinearMap (b.constr ℝ (fun i => r i • b i))
  have ha (i : ι) : A (b i) = r i • b i := b.constr_basis ℝ _ i
  refine ⟨A, ha, ?_⟩
  have hm : LinearMap.toMatrix b b A.toLinearMap = Matrix.diagonal r := by
    ext i k
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    change b.repr (A (b k)) i = _
    rw [ha, map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self_apply]
    by_cases h : i = k
    · simp [h]
    · simp [h,Ne.symm h]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, hm, Matrix.det_diagonal]

theorem orthogonal_product (e : Basis ι ℤ W) {j : W →+ V}
    (hjb : ∀ i, j (e i) = b i) (horth : ∀ i k, i ≠ k → ⟪b i,b k⟫ = 0)
    (P : G →+ V) (T : Finset G) :
    ∃ A : V →L[ℝ] V, ProjectionBound j P T A ∧
      A.det = ∏ i, (1 + width P T (‖b i‖⁻¹ • b i) / ‖b i‖) := by
  obtain ⟨A,hA,hdet⟩ := diagonal_operator b
    (fun i => 1 + width P T (‖b i‖⁻¹ • b i) / ‖b i‖)
  refine ⟨A, ?_, hdet⟩
  intro t _ a ha c hc
  let f := fun i => ((e.repr t i : ℤ) : ℝ) • b i
  have hsum : ∑ i, f i = j t := by
    simp only [f, ← lattice_repr b e hjb, b.sum_repr]
  have step (i : ι) : ⟪f i,j t⟫ + ⟪P (a-c), f i⟫ ≤ ⟪A (f i), j t⟫ := by
    unfold f
    rw [map_smul, hA, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_left, orthogonal_inner b horth, lattice_repr b e hjb]
    exact orthogonal_factor (e.repr t i) (norm_pos_iff.mpr (b.ne_zero i))
      (orthogonal_width P _ ha hc)
  have h := sum_le_sum (s := univ) (fun i _ => step i)
  rw [sum_add_distrib, ← sum_inner, ← inner_sum, ← sum_inner, ← map_sum, hsum,
    real_inner_self_eq_norm_sq] at h
  exact h

end CoveringTheory
