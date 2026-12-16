import CoveringTheory.FiniteTransfer
import Mathlib.LinearAlgebra.FreeModule.PID

namespace CoveringTheory
open Finset
open scoped Pointwise

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V]
  {L : AddSubgroup G} {j : L →+ V} {P : G →+ V} {T : Finset G}

theorem quotient_fraction {R : AddSubgroup G} (h : L ≤ R) [Fintype (G ⧸ R)]
    [DecidableEq (G ⧸ L)] [DecidableEq (G ⧸ R)] (hs : T.Nonempty) :
    density (T.image (QuotientAddGroup.mk' R)) ∈
      fractions (T.image (QuotientAddGroup.mk' L)) := by
  obtain ⟨fi,b,hb,he⟩ := quotient_minimum h hs
  exact ⟨_,fi,b,hb,he.symm⟩

variable [Module.Free ℤ G] [Module.Finite ℤ G]

theorem lattice_free (L : AddSubgroup G) : Module.Free ℤ L := by
  change Module.Free ℤ L.toIntSubmodule
  infer_instance

omit [Module.Free ℤ G] in
theorem lattice_finite (L : AddSubgroup G) : Module.Finite ℤ L := by
  change Module.Finite ℤ L.toIntSubmodule
  infer_instance

/-- REV3 3.3. The same finite quotient and attainable target fraction
work for every choice of denominator and representatives. -/
theorem rational_transfer [Module ℝ V] [DecidableEq V] [DecidableEq (G ⧸ L)]
    {M : ℕ} [Fintype (G ⧸ scalePeriod G M)]
    {C : Finset (G ⧸ scalePeriod G M)}
    (hj : Function.Injective j) (hp : Projects L j P) (hr : RationalOn j P)
    (hm : 0 < M) (hs : T.Nonempty)
    (hc : QuotCover (QuotientAddGroup.mk' (scalePeriod G M)) T C)
    [DecidableEq (G ⧸ transferPeriod L P M)] :
    (transferPeriod L P M).FiniteIndex ∧
    (∃ D : ℕ, 0 < D ∧ (∀ z, P z ∈ grid j D) ∧ ∃ F, Transversal j D F) ∧
    density (T.image (QuotientAddGroup.mk' (transferPeriod L P M))) ∈
      fractions (T.image (QuotientAddGroup.mk' L)) ∧
    ∀ D : ℕ, 0 < D → (∀ z, P z ∈ grid j D) → ∀ F, Transversal j D F →
      density (T.image (QuotientAddGroup.mk' (transferPeriod L P M))) ≤
        ((C.card : ℝ) / Fintype.card (G ⧸ scalePeriod G M)) *
        (((F - T.image P).card : ℝ) / (D : ℝ)^Module.finrank ℤ L) := by
  letI := lattice_free L
  letI := lattice_finite L
  letI := transfer_finite hp hr hm
  letI : Fintype (G ⧸ transferPeriod L P M) := Fintype.ofFinite _
  refine ⟨inferInstance, ?_, quotient_fraction (R := transferPeriod L P M) le_sup_left hs, ?_⟩
  · obtain ⟨d,hd,h⟩ := common_denominator hr
    exact ⟨d,hd,h,transversal_exists hj hd⟩
  · intro d hd h F hf
    exact finite_transfer hj hp hd h hf hc

end CoveringTheory
