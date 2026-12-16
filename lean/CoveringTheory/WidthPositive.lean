import CoveringTheory.DirectionData

/-! The pairwise condition in Theorem 3.1 and positivity for Corollary 3.4. -/
namespace CoveringTheory
open scoped Pointwise RealInnerProductSpace

variable {G W V : Type*} [AddCommGroup G] [AddCommGroup W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem width_iff (j : W →+ V) (P : G →+ V) (T : Finset G) (A : V →L[ℝ] V)
    (ht : T.Nonempty) :
    ProjectionBound j P T A ↔
      ∀ t : W, t ≠ 0 → width P T (j t) ≤ ⟪(A - 1) (j t), j t⟫ := by
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
    real_inner_self_eq_norm_sq]
  constructor
  · intro h t hn
    apply width_le_of_pairs P ht
    intro x hx y hy
    exact le_sub_iff_add_le.mpr ((add_comm _ _).trans_le (h t hn x hx y hy))
  · intro h t hn x hx y hy
    exact (add_comm _ _).trans_le (le_sub_iff_add_le.mp
      ((le_width P (j t) hx hy).trans (h t hn)))

variable {ι : Type*} [Fintype ι] [DecidableEq G] {L : AddSubgroup G}
  {P : G →+ V} {j : L →+ V} {T : Finset G}

/-- The projected differences span the real space. A nonpositive width
would annihilate every difference in both orders and hence the entire basis. -/
theorem width_pos (b : Basis ι ℝ V) (e : Basis ι ℤ L)
    (hjb : ∀ i, j (e i) = b i) (hp : Projects L j P)
    (hT : AddSubgroup.closure (↑(T - T) : Set G) = ⊤) (v : V) (hv : v ≠ 0) :
    0 < width P T v := by
  by_contra! hw
  have hall (g : G) : ⟪P g, v⟫ = 0 := by
    have hg : g ∈ AddSubgroup.closure (↑(T - T) : Set G) := by rw [hT]; trivial
    refine AddSubgroup.closure_induction (p := fun x _ => ⟪P x, v⟫ = 0) ?_ ?_ ?_ ?_ hg
    · intro x hx
      obtain ⟨a,ha,c,hc,rfl⟩ := Finset.mem_sub.mp hx
      have rev := (le_width P v hc ha).trans hw
      rw [← neg_sub a c, map_neg, inner_neg_left] at rev
      exact le_antisymm ((le_width P v ha hc).trans hw) (neg_nonpos.mp rev)
    · simp
    · intro x y _ _ hx hy
      rw [map_add, inner_add_left, hx, hy, add_zero]
    · intro x _ hx
      rw [map_neg, inner_neg_left, hx, neg_zero]
  have hb (i : ι) : ⟪b i, v⟫ = 0 := by
    rw [← hjb, ← hp]
    exact hall _
  have hz : ⟪v, v⟫ = 0 := by
    calc
      _ = ⟪∑ i, b.repr v i • b i, v⟫ := by rw [b.sum_repr]
      _ = 0 := by simp only [sum_inner, real_inner_smul_left, hb, mul_zero, Finset.sum_const_zero]
  exact hv (inner_self_eq_zero.mp hz)

end CoveringTheory
