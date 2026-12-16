import CoveringTheory.RelationLength
import CoveringTheory.RationalHull

/-! REV3 §1. The radius test is closed. Integer generation works in every
subgroup, while containment after rational saturation needs saturation of K. -/
namespace CoveringTheory

variable {k : ℕ}

def shortRows (B : ℝ) (K : AddSubgroup (Gamma k)) : Set (Gamma k) :=
  {a | a ∈ K ∧ rowLength a ≤ B}

def intTrunc (B : ℝ) (K : AddSubgroup (Gamma k)) : AddSubgroup (Gamma k) :=
  AddSubgroup.closure (shortRows B K)

def satTrunc (B : ℝ) (K : AddSubgroup (Gamma k)) : AddSubgroup (Gamma k) :=
  hull (shortRows B K)

theorem intTrunc_le (B : ℝ) (K : AddSubgroup (Gamma k)) : intTrunc B K ≤ K :=
  (AddSubgroup.closure_le K).mpr (fun _ h => h.1)

theorem satTrunc_le_of_short {B : ℝ} {K J : AddSubgroup (Gamma k)}
    (h : Saturated J) (hs : shortRows B K ⊆ J) : satTrunc B K ≤ J :=
  (hull_mono hs).trans h

theorem satTrunc_le (B : ℝ) {K : AddSubgroup (Gamma k)} (h : Saturated K) :
    satTrunc B K ≤ K :=
  satTrunc_le_of_short h (fun _ ha => ha.1)

theorem short_int (B : ℝ) (K : AddSubgroup (Gamma k)) :
    shortRows B K ⊆ intTrunc B K :=
  AddSubgroup.subset_closure

theorem short_sat (B : ℝ) (K : AddSubgroup (Gamma k)) :
    shortRows B K ⊆ satTrunc B K :=
  subset_hull _

theorem satTrunc_saturated (B : ℝ) (K : AddSubgroup (Gamma k)) :
    Saturated (satTrunc B K) :=
  hull_saturated _

theorem mem_hull_of_nsmul {K : AddSubgroup (Gamma k)} {a : Gamma k} {n : ℕ}
    (hn : 0 < n) (ha : n • a ∈ K) : a ∈ hull (K : Set (Gamma k)) := by
  apply mem_hull.mpr
  have h : ratRowHom k (n • a) ∈ rationalSpan (K : Set (Gamma k)) :=
    mem_hull.mp (subset_hull (K : Set (Gamma k)) ha)
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at h
  have h' := (rationalSpan (K : Set (Gamma k))).smul_mem (n : ℚ)⁻¹ h
  rw [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')] at h'
  exact h'

end CoveringTheory
