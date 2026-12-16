import CoveringTheory.TransferPeriod
import CoveringTheory.GridFibre
import CoveringTheory.GridLift
import CoveringTheory.GridCard
import Mathlib.Tactic.Abel

namespace CoveringTheory
open Finset
open scoped Pointwise

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] [DecidableEq V]
  {L : AddSubgroup G} {j : L →+ V} {P : G →+ V} {M D : ℕ} {F : Finset V} {T : Finset G}

/-- The source tests are a set image. Its cardinality may decrease. -/
theorem grid_tests [DecidableEq (G ⧸ scalePeriod G M)]
    (hd : ∀ z, P z ∈ grid j D) (hf : Transversal j D F)
    {X : V → (G ⧸ transferPeriod L P M) → (G ⧸ scalePeriod G M)}
    (hx : ∀ u ∈ F, ∀ z : G, ∃ t : L, (P z + j t - u ∈ F) ∧
      X u (QuotientAddGroup.mk' (transferPeriod L P M) z) =
        QuotientAddGroup.mk' (scalePeriod G M) (z + t.val))
    {u : V} (hu : u ∈ F) (z : G) {N : Finset L}
    (hn : ∀ t : L, t ∈ N ↔ P z + j t - u ∈ F - T.image P) :
    liftOffsets (fun b : ↥T => QuotientAddGroup.mk' (scalePeriod G M) b.val)
      (fun b => QuotientAddGroup.mk' (transferPeriod L P M) b.val)
      (X u) (QuotientAddGroup.mk' (transferPeriod L P M) z) =
      N.image (fun l => QuotientAddGroup.mk' (scalePeriod G M) (z + l.val)) := by
  let p := QuotientAddGroup.mk' (scalePeriod G M)
  let q := QuotientAddGroup.mk' (transferPeriod L P M)
  have key (b : G) (t : L) (ht : P (z + b) + j t - u ∈ F) :
      X u (q z + q b) - p b = p (z + t.val) := by
    obtain ⟨r,hr,he⟩ := hx u hu (z + b)
    have hrt := (grid_offset hd hf hu (z + b)).unique hr ht
    subst r
    rw [← map_add, show X u (q (z+b)) = p (z+b+t.val) from he, ← map_sub,
      show z + b + t.val - b = z + t.val by abel]
  ext a
  rw [liftOffsets,mem_image,mem_image]
  constructor
  · rintro ⟨b,_,rfl⟩
    obtain ⟨t,ht,_⟩ := hx u hu (z + b.val)
    refine ⟨t, (hn t).mpr (mem_sub.mpr ⟨_,ht,_,mem_image_of_mem _ b.property, ?_⟩),
      (key b.val t ht).symm⟩
    rw [map_add]
    abel
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨a,ha,y,hy,he⟩ := mem_sub.mp ((hn t).mp ht)
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    refine ⟨⟨b,hb⟩,mem_univ _,key b t ?_⟩
    rw [map_add, show P z + P b + j t - u = P z + j t - u + P b by abel,
      ← he, sub_add_cancel]
    exact ha

theorem grid_average [DecidableEq (G ⧸ scalePeriod G M)]
    (T : Finset G) (hj : Function.Injective j) (hp : Projects L j P)
    (hd : ∀ z, P z ∈ grid j D) (hf : Transversal j D F) :
    ∃ X : V → (G ⧸ transferPeriod L P M) → (G ⧸ scalePeriod G M), ∀ y,
      ∑ u ∈ F, (liftOffsets (fun b : ↥T => QuotientAddGroup.mk' (scalePeriod G M) b.val)
        (fun b => QuotientAddGroup.mk' (transferPeriod L P M) b.val) (X u) y).card ≤
      (F - T.image P).card := by
  obtain ⟨X,hx⟩ := grid_lift (M := M) hp hd hf
  refine ⟨X,fun y => ?_⟩
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  have he : ∀ e ∈ F - T.image P, e ∈ grid j D := by
    intro e he
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp he
    obtain ⟨b,_,rfl⟩ := mem_image.mp hb
    exact (grid j D).sub_mem (hf.1 _ ha) (hd b)
  obtain ⟨N,hn,hs⟩ := grid_fibres hj hf he (hd z)
  rw [← hs]
  apply sum_le_sum
  intro u hu
  rw [grid_tests hd hf hx hu z (hn u hu)]
  exact card_image_le

/-- REV3 proj:transfer for any permitted denominator and any transversal. -/
theorem finite_transfer [Module ℝ V] [Module.Free ℤ L] [Module.Finite ℤ L]
    [Fintype (G ⧸ scalePeriod G M)] [Fintype (G ⧸ transferPeriod L P M)]
    [DecidableEq (G ⧸ transferPeriod L P M)]
    {C : Finset (G ⧸ scalePeriod G M)}
    (hj : Function.Injective j) (hp : Projects L j P) (hd : 0 < D)
    (hD : ∀ z, P z ∈ grid j D) (hf : Transversal j D F)
    (hc : QuotCover (QuotientAddGroup.mk' (scalePeriod G M)) T C) :
    density (T.image (QuotientAddGroup.mk' (transferPeriod L P M))) ≤
      ((C.card : ℝ) / Fintype.card (G ⧸ scalePeriod G M)) *
        (((F - T.image P).card : ℝ) / (D : ℝ)^Module.finrank ℤ L) := by
  classical
  have hcard := transversal_card hj hd hf
  have hne : F.Nonempty := card_pos.mp (hcard.symm ▸ (pow_pos hd _))
  obtain ⟨X,hx⟩ := grid_average (M := M) T hj hp hD hf
  let q := QuotientAddGroup.mk' (transferPeriod L P M)
  have hi : univ.image (fun b : ↥T => q b.val) = T.image q := by
    ext a
    simp
  rw [← Nat.cast_pow, ← hcard, ← hi]
  apply shared_transfer _ _ C F hne X _ _ hx
  intro x
  obtain ⟨t,ht,ha⟩ := hc x
  exact ⟨⟨t,ht⟩,ha⟩

end CoveringTheory
