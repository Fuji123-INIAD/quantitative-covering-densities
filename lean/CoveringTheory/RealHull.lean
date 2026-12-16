import CoveringTheory.ScheduleDefs

/-! For integer rows, membership in the real span is equivalent to membership
in the rational span. No finiteness assumption is made on the generating set. -/
namespace CoveringTheory
variable {k : ℕ}

theorem rational_retraction : ∃ φ : ℝ →ₗ[ℚ] ℚ, φ 1 = 1 := by
  classical
  let b := Module.Free.chooseBasis ℚ ℝ
  have hex : ∃ i, b.coord i 1 ≠ 0 := by
    by_contra! h
    apply one_ne_zero (α := ℝ)
    apply b.repr.injective
    rw [map_zero]
    ext i
    exact h i
  obtain ⟨i,hi⟩ := hex
  exact ⟨(b.coord i 1)⁻¹ • b.coord i, by
    rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hi]⟩

theorem hull_to_real {S : Set (Gamma k)} {a : Gamma k} (ha : a ∈ hull S) :
    rowVec a ∈ Submodule.span ℝ (rowVec '' S) := by
  let liftRow : (Fin k → ℚ) → RowSpace k :=
    fun x => (WithLp.equiv 2 (Fin k → ℝ)).symm fun i => (x i : ℝ)
  have hrow (w : Gamma k) : liftRow (ratRow w) = rowVec w := by
    ext i
    change ((w.val i : ℚ) : ℝ) = (w.val i : ℝ)
    exact Rat.cast_intCast _
  rw [← hrow a]
  have h := mem_hull.mp ha
  unfold rationalSpan at h
  generalize ratRow a = v at h ⊢
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    rw [hrow]
    exact Submodule.subset_span ⟨w,hw,rfl⟩
  | zero =>
    rw [show liftRow 0 = 0 by ext i; change ((0 : ℚ) : ℝ) = 0; simp]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have he : liftRow (x+y) = liftRow x + liftRow y := by
      ext i
      change ((x i + y i : ℚ) : ℝ) = (x i : ℝ) + (y i : ℝ)
      exact Rat.cast_add _ _
    rw [he]
    exact Submodule.add_mem _ hx hy
  | smul q x _ hx =>
    have he : liftRow (q • x) = (q : ℝ) • liftRow x := by
      ext i
      change ((q * x i : ℚ) : ℝ) = (q : ℝ) * (x i : ℝ)
      exact Rat.cast_mul _ _
    rw [he]
    exact Submodule.smul_mem _ _ hx

theorem real_to_rational_span {S : Set (Gamma k)} {v : RowSpace k}
    (hv : v ∈ Submodule.span ℝ (rowVec '' S)) (φ : ℝ →ₗ[ℚ] ℚ) (r : ℝ) :
    (fun i => φ (r * v i)) ∈ rationalSpan S := by
  induction hv using Submodule.span_induction generalizing r with
  | mem x hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    have he : (fun i => φ (r * rowVec w i)) = φ r • ratRow w := by
      funext i
      change φ (r * (w.val i : ℝ)) = φ r * (w.val i : ℚ)
      rw [mul_comm, ← smul_eq_mul, Int.cast_smul_eq_zsmul, map_zsmul,
        ← Int.cast_smul_eq_zsmul ℚ, smul_eq_mul, mul_comm]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w,hw,rfl⟩)
  | zero =>
    simp only [PiLp.zero_apply, mul_zero, map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simp only [PiLp.add_apply, mul_add, map_add]
    exact Submodule.add_mem _ (hx r) (hy r)
  | smul c x _ hx =>
    simp only [PiLp.smul_apply, smul_eq_mul, ← mul_assoc]
    exact hx (r*c)

theorem mem_hull_iff_real {a : Gamma k} {S : Set (Gamma k)} :
    a ∈ hull S ↔ rowVec a ∈ Submodule.span ℝ (rowVec '' S) := by
  refine ⟨hull_to_real, fun ha => mem_hull.mpr ?_⟩
  obtain ⟨φ,hφ⟩ := rational_retraction
  have he : (fun i => φ (1 * rowVec a i)) = ratRow a := by
    funext i
    change φ (1 * (a.val i : ℝ)) = (a.val i : ℚ)
    rw [mul_comm, ← smul_eq_mul, Int.cast_smul_eq_zsmul, map_zsmul, hφ,
      ← Int.cast_smul_eq_zsmul ℚ, smul_eq_mul, mul_one]
  exact he ▸ real_to_rational_span ha φ 1

theorem mem_satTrunc_iff_real {a : Gamma k} {B : ℝ} {K : AddSubgroup (Gamma k)} :
    a ∈ satTrunc B K ↔ rowVec a ∈ Submodule.span ℝ (rowVec '' shortRows B K) :=
  mem_hull_iff_real

end CoveringTheory
