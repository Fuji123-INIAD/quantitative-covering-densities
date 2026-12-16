import CoveringTheory.Nearest
import CoveringTheory.GridIndex
import CoveringTheory.ProjectionDet
import CoveringTheory.ProjectionApprox
import CoveringTheory.RationalProjection
import CoveringTheory.Collision

namespace CoveringTheory
open Finset Filter
open scoped Pointwise RealInnerProductSpace

variable {G V ι : Type*} [AddCommGroup G] [Module.Free ℤ G] [Module.Finite ℤ G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] {L : AddSubgroup G} {j : L →+ V} {P : G →+ V} {T : Finset G}
  (b : Basis ι ℝ V) (e : Basis ι ℤ L) (hj : Function.Injective j) (hjb : ∀ i, j (e i) = b i)
  {A : V →L[ℝ] V}

include hjb in
omit [Module.Free ℤ G] [Module.Finite ℤ G] in
theorem projection_det (hs : T.Nonempty) (ha : ProjectionBound j P T A) : 0 < A.det :=
  coercive_det_pos (projection_coercive hs ha (grid_dense b e hjb))

include hj hjb

/-- Keep Q fixed as B approaches A, including equality in the width condition. -/
theorem fixed_projection {M : ℕ} [DecidableEq (G ⧸ transferPeriod L P M)]
    {C : Finset (G ⧸ scalePeriod G M)} [Fintype (G ⧸ scalePeriod G M)]
    (hp : Projects L j P) (hr : RationalOn j P) (hs : T.Nonempty) (hm : 0 < M)
    (hc : QuotCover (QuotientAddGroup.mk' (scalePeriod G M)) T C)
    (ha : ProjectionBound j P T A) :
    density (T.image (QuotientAddGroup.mk' (transferPeriod L P M))) ≤
      ((C.card : ℝ) / Fintype.card (G ⧸ scalePeriod G M)) * A.det := by
  classical
  letI := lattice_free L
  letI := lattice_finite L
  obtain ⟨_,_,_,h⟩ := rational_transfer hj hp hr hm hs hc
  apply pass_operator hj ha (operator_dense b e hjb (grid_dense b e hjb)) (continuous_cost _)
  intro B hb hB
  obtain ⟨d,hd,hp'⟩ := common_denominator hr
  obtain ⟨a,ha',hb'⟩ := common_denominator hb
  let D := d*a
  have hD : 0 < D := Nat.mul_pos hd ha'
  have hdP : ∀ z, P z ∈ grid j D := fun z => grid_dvd (dvd_mul_right _ _) (hp' z)
  have hdB : ∀ t, B (j t) ∈ grid j D := fun t => grid_dvd (dvd_mul_left _ _) (hb' t)
  obtain ⟨F,hf,hn⟩ := nearest_transversal b e hj hjb hD
  have he : ∀ x ∈ F - T.image P, x ∈ grid j D := by
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    exact (grid j D).sub_mem (hf.1 u hu) (hdP z)
  have ht := grid_index_bound b e hj hjb (projection_det b e hjb hs (strict_weak hB))
    hD hdB he (projection_no_collision hn hB)
  refine (h D hD hdP F hf).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hD) _), mul_comm]
  exact ht

theorem projection_periodic [DecidableEq (G ⧸ L)] (hp : Projects L j P)
    (hr : RationalOn j P) (hs : T.Nonempty) (ha : ProjectionBound j P T A)
    {ρ : ℝ} (hρ : ρ ∈ fractions T) :
    ∃ σ ∈ fractions (T.image (QuotientAddGroup.mk' L)), σ ≤ ρ * A.det := by
  classical
  obtain ⟨M,hm,fi,C,hc,rfl⟩ := scale_fraction hρ
  obtain ⟨_,_,hw,_⟩ := rational_transfer hj hp hr hm hs hc
  exact ⟨_,hw,fixed_projection b e hj hjb hp hr hs hm hc ha⟩

theorem projection_fraction [DecidableEq (G ⧸ L)] (hp : Projects L j P)
    (hs : T.Nonempty) (ha : ProjectionBound j P T A) {ρ : ℝ} (hρ : ρ ∈ fractions T) :
    density (T.image (QuotientAddGroup.mk' L)) ≤ ρ * A.det := by
  obtain ⟨p,hp',hr,ht⟩ := rational_projection b e hjb hp
  obtain ⟨μ,hm,hμ⟩ := lattice_gap b e hj hjb
  apply pass_expansion (f := fun B : V →L[ℝ] V => ρ * B.det) (continuous_cost ρ)
  intro u hu
  obtain ⟨n,hn⟩ := (eventually_projection ha hm hμ ht hu).exists
  obtain ⟨_,hw,hw'⟩ := projection_periodic b e hj hjb (hp' n) (hr n) hs hn hρ
  exact (csInf_le (fractions_bdd _) hw).trans hw'

/-- REV3 Theorem 3.1. The ambient space is the real span of the embedded
subgroup, with its given inner product. The retraction is used on the source lattice. -/
theorem projection_matrix [DecidableEq (G ⧸ L)] (hp : Projects L j P)
    (hs : T.Nonempty) (ha : ProjectionBound j P T A) :
    0 < A.det ∧ density (T.image (QuotientAddGroup.mk' L)) ≤ A.det * density T ∧
    (RationalOn j P → ∀ ρ ∈ fractions T,
      ∃ σ ∈ fractions (T.image (QuotientAddGroup.mk' L)), σ ≤ ρ * A.det) := by
  have hd := projection_det b e hjb hs ha
  refine ⟨hd,?_,fun hr _ hρ => projection_periodic b e hj hjb hp hr hs ha hρ⟩
  rw [mul_comm, ← div_le_iff₀ hd]
  apply le_csInf (fractions_nonempty hs)
  intro ρ hρ
  exact (div_le_iff₀ hd).mpr (projection_fraction b e hj hjb hp hs ha hρ)

end CoveringTheory
