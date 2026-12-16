import CoveringTheory.ProductKernel
import CoveringTheory.TileProduct

/-! Transfer of a rank-one obstruction by the free simplex, including ℓ = 1. -/
namespace CoveringTheory
open Finset
open scoped Classical

variable {p l : ℕ} [NeZero p] [NeZero l] [NeZero (p*l)]

theorem product_freq (K : AddSubgroup (Gamma p)) :
    freq 0 (productKernel l K) = freq 0 K / (l:ℝ) := by
  letI := gamma_finite (p*l)
  letI : AddGroup.FG ((Gamma p ⧸ K) × Gamma l) :=
    Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_surjective
      (configMap (productMarks l K)).toIntLinearMap (productMap_surjective l K))
  rw [productKernel, config_density, productMarks_image, simplex_product (shape_nonempty 0 K)]
  rfl

theorem product_comparison :
    freq 0 (productKernel l (⊥ : AddSubgroup (Gamma p))) = 1 / ((p*l:ℕ):ℝ) := by
  rw [product_freq, freq_bot, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  ring

theorem product_gap (K : AddSubgroup (Gamma p)) :
    ((p*l:ℕ):ℝ) * freq 0 (productKernel l K) - 1 = p * freq 0 K - 1 := by
  rw [product_freq, Nat.cast_mul]
  have hl : (l:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp
  ring

omit [NeZero (p*l)] in
theorem product_separation {K : AddSubgroup (Gamma p)} {D : ℝ}
    (hd : ∀ a ∈ K, a ≠ 0 → D ≤ rowLength a)
    (w : Gamma (p*l)) (hw : w ∈ productKernel l K)
    (hc : w ∉ productKernel l (⊥ : AddSubgroup (Gamma p))) :
    D / Real.sqrt l ≤ rowLength w := by
  obtain ⟨hr,hs⟩ := (productKernel_mem l K).mp hw
  have hn : productRows w ≠ 0 := fun h => hc ((productKernel_mem l ⊥).mpr ⟨h,hs⟩)
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos l))), mul_comm]
  exact (hd _ hr hn).trans (product_length w)

/-- The reordered lower endpoint avoids truncated subtraction for ℓ = 1. -/
theorem product_test {q : ℕ} (hp : 3 ≤ p) (hq : p*l+2-p-l ≤ q)
    {K : AddSubgroup (Gamma p)} (hs : Saturated K) (ha : RootAvoiding K)
    (hr : relationRank K = 1) {D ε : ℝ} (he : 0 < ε)
    (hd : ∀ a ∈ K, a ≠ 0 → D ≤ rowLength a) (hgap : ε < p * freq 0 K - 1) :
    D / Real.sqrt l ≤ radius (p*l) q ε := by
  have hk : 2 ≤ p*l := by
    have h : p ≤ p*l := Nat.le_mul_of_pos_right p (NeZero.pos l)
    omega
  have hK : productKernel l K ∈ familyX (p*l) q := by
    refine ⟨productKernel_saturated l K hs, productKernel_avoiding l K ha, ?_⟩
    have hr' := productKernel_rank l K hs
    omega
  exact radius_test hk he hK (productKernel_saturated l ⊥ saturated_bot) product_comparison
    (product_separation hd) (by rwa [product_gap])

end CoveringTheory
