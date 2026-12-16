import CoveringTheory.OperatorApprox

namespace CoveringTheory
open Filter Topology
open scoped RealInnerProductSpace

variable {G W V : Type*} [AddCommGroup G] [AddCommGroup W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {j : W →+ V} {P : G →+ V} {T : Finset G} {A : V →L[ℝ] V}

/-- Finite differences control the change in every lattice direction. -/
theorem eventually_projection (ha : ProjectionBound j P T A)
    {μ : ℝ} (hm : 0 < μ) (hμ : ∀ t : W, t ≠ 0 → μ ≤ ‖j t‖)
    {p : ℕ → G →+ V} (hp : ∀ x, Tendsto (fun n => p n x) atTop (𝓝 (P x)))
    {u : ℝ} (hu : 0 < u) :
    ∀ᶠ n in atTop, ProjectionBound j (p n) T (A + u • (1 : V →L[ℝ] V)) := by
  have h : ∀ᶠ n in atTop, ∀ a ∈ T, ∀ b ∈ T, ‖p n (a-b) - P (a-b)‖ < u * μ := by
    apply (eventually_all_finset T).mpr
    intro a _
    apply (eventually_all_finset T).mpr
    intro b _
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp (hp (a-b)) _ (mul_pos hu hm))
  filter_upwards [h] with n hn
  intro t ht a hA b hB
  have hb : ⟪p n (a-b) - P (a-b),j t⟫ ≤ u * ‖j t‖^2 := by
    calc
      _ ≤ ‖p n (a-b) - P (a-b)‖ * ‖j t‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ (u * ‖j t‖) * ‖j t‖ := mul_le_mul_of_nonneg_right
        ((hn a hA b hB).le.trans (mul_le_mul_of_nonneg_left (hμ t ht) hu.le)) (norm_nonneg _)
      _ = _ := by ring
  rw [inner_sub_left] at hb
  change _ ≤ ⟪A (j t) + u • j t, j t⟫
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith only [hb,ha t ht a hA b hB]

theorem strict_weak (h : StrictProjection j P T A) : ProjectionBound j P T A :=
  fun t ht a ha b hb => (h t ht a ha b hb).le

theorem continuous_cost (ρ : ℝ) : Continuous (fun B : V →L[ℝ] V => ρ * B.det) :=
  continuous_const.mul ContinuousLinearMap.continuous_det

end CoveringTheory
