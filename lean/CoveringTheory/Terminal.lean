import CoveringTheory.ResidualProjection
import CoveringTheory.RowRank

namespace CoveringTheory
open Finset
open scoped Classical

variable {k : ℕ} {K : AddSubgroup (Gamma k)}

/-- Stop once. The residual projection is used only in this terminal bound. -/
theorem terminal_estimate (base : Fin k) (Q : Gamma k →+ RowSpace k)
    (h : Q.ker ≤ K) (hr : ∀ x, RatVec (Q x)) (hc : ∀ x, ‖Q x‖ ≤ rowLength x)
    {a : ℝ} (ha : 0 < a) (hm : ∀ x ∈ K, Q x ≠ 0 → a < ‖Q x‖)
    {q : ℕ} (hq : relationRank K ≤ q) :
    freq base K ≤ (1+Real.sqrt 2/a)^(q-relationRank Q.ker) * freq base Q.ker := by
  letI := gamma_finite k
  letI := quotient_free_of_kernel Q
  let p := QuotientAddGroup.mk' Q.ker
  let f := QuotientAddGroup.kerLift Q
  let L := K.map p
  letI : Module.Finite ℤ (Gamma k ⧸ Q.ker) :=
    Module.Finite.of_surjective p.toIntLinearMap (QuotientAddGroup.mk'_surjective Q.ker)
  letI := lattice_finite L
  letI := lattice_free L
  let e := Module.finBasis ℤ L
  have hi := QuotientAddGroup.kerLift_injective Q
  have hl : LinearIndependent ℝ (fun i => f (e i).val) := by
    apply rational_independent e (f.comp L.subtype) (hi.comp Subtype.val_injective)
    intro t
    obtain ⟨x,_,he⟩ := t.property
    change RatVec (f t.val)
    rw [← he]
    exact hr x
  have hmin (t : L) (ht : t ≠ 0) : a ≤ ‖f t.val‖ := by
    obtain ⟨x,hx,he⟩ := t.property
    rw [← he]
    apply (hm x hx _).le
    intro h0
    exact ht (Subtype.ext (he.symm.trans ((QuotientAddGroup.eq_zero_iff _).mpr h0)))
  have hh := residual_estimate (shape_nonempty base Q.ker) f hi e hl
    (fun _ hx _ hy => shape_diameter base Q hc hx hy) ha hmin
  rw [residual_marks base h] at hh
  have hrank : Module.finrank ℤ L ≤ q - relationRank Q.ker := by
    rw [relationRank_eq] at hq ⊢
    exact Nat.le_sub_of_add_le ((quotient_rank h).trans_le hq)
  exact hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by exact le_add_of_nonneg_right (by positivity)) hrank)
    ((by positivity : (0:ℝ) ≤ 1 / ((shape base Q.ker).card:ℝ)).trans
      (density_incidence (shape_nonempty _ _))))

end CoveringTheory
