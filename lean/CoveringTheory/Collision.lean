import CoveringTheory.ProjectionDefs

namespace CoveringTheory
open Finset
open scoped Pointwise RealInnerProductSpace

variable {G W V : Type*} [AddCommGroup G] [AddCommGroup W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {j : W →+ V} {P : G →+ V} {T : Finset G} {F : Finset V} {A : V →L[ℝ] V}

theorem nearest_support {x y : V} (hx : Nearest j x) (hy : Nearest j y) (t : W) :
    ⟪x - y, j t⟫ ≤ ‖j t‖ ^ 2 := by
  have hx' := pow_le_pow_left₀ (norm_nonneg _) (hx (-t)) 2
  have hy' := pow_le_pow_left₀ (norm_nonneg _) (hy t) 2
  rw [map_neg, ← sub_eq_add_neg, norm_sub_sq_real] at hx'
  rw [norm_add_sq_real] at hy'
  rw [inner_sub_left]
  linarith

theorem projection_no_collision [DecidableEq V] (hF : ∀ x ∈ F, Nearest j x)
    (ha : StrictProjection j P T A) :
    ∀ x ∈ F - T.image P, ∀ y ∈ F - T.image P, ∀ t : W, x - y = A (j t) → x = y := by
  intro x hx y hy t he
  by_cases ht : t = 0
  · subst t
    simpa [sub_eq_zero] using he
  obtain ⟨u,hu,a,ha',rfl⟩ := mem_sub.mp hx
  obtain ⟨v,hv,b,hb',rfl⟩ := mem_sub.mp hy
  obtain ⟨a,hA,rfl⟩ := mem_image.mp ha'
  obtain ⟨b,hB,rfl⟩ := mem_image.mp hb'
  have hs := ha t ht b hB a hA
  rw [← he, show u - P a - (v - P b) = (u - v) + P (b-a) by rw [map_sub]; abel,
    inner_add_left, add_lt_add_iff_right] at hs
  exact False.elim (not_le.mpr hs (nearest_support (hF u hu) (hF v hv) t))

end CoveringTheory
