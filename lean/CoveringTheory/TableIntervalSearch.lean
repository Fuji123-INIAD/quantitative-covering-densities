import CoveringTheory.IntervalSpec

/-! Compute the finite window by enumerating the serving centre sets.
All comparisons in the quotient use the decision procedure for the given
integer or saturated presentation. -/
namespace CoveringTheory
open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def windowSearch (F S : Finset G) : ℕ :=
  let V := (enumerate F (F - S) (fun a y => a - y ∈ S)).image Finset.card
  if h : V.Nonempty then V.min' h else 0

theorem windowSearch_eq (F S : Finset G) (hs : S.Nonempty) :
    windowSearch F S = window F S := by
  let V := (enumerate F (F - S) (fun a y => a - y ∈ S)).image Finset.card
  obtain ⟨A,ha,hc,he⟩ := window_attained F hs
  have hm : window F S ∈ V := mem_image.mpr ⟨A,mem_enumerate.mpr ⟨ha,serves_iff.mpr hc⟩,he⟩
  have hv : V.Nonempty := ⟨_,hm⟩
  unfold windowSearch
  rw [dif_pos hv]
  refine le_antisymm (min'_le _ _ hm) ?_
  obtain ⟨B,hb,hb'⟩ := mem_image.mp (V.min'_mem hv)
  exact (window_le (serves_iff.mp (mem_enumerate.mp hb).2)).trans_eq hb'

variable {k : ℕ}

def quotientVolume (b : Fin k) (K : AddSubgroup (Gamma k))
    [DecidableEq (Gamma k ⧸ K)] (t : ℕ) : ℕ :=
  ((words b t).image (QuotientAddGroup.mk' K)).card

def quotientCount (b : Fin k) (K : AddSubgroup (Gamma k))
    [DecidableEq (Gamma k ⧸ K)] (t : ℕ) : ℕ :=
  windowSearch ((demandRows b t).image (QuotientAddGroup.mk' K))
    ((marks b).image (QuotientAddGroup.mk' K))

open scoped Classical in
theorem quotientVolume_canonical (b : Fin k) (K : AddSubgroup (Gamma k)) (t : ℕ) :
    quotientVolume b K t = volume b K t := rfl

open scoped Classical in
theorem quotientCount_canonical (b : Fin k) (K : AddSubgroup (Gamma k)) (t : ℕ) :
    quotientCount b K t = winCount b K t := by
  unfold quotientCount
  rw [demand_image]
  exact windowSearch_eq _ _ (shape_nonempty b K)

theorem quotientVolume_eq (b : Fin k) (K : AddSubgroup (Gamma k))
    [d : DecidableEq (Gamma k ⧸ K)] (t : ℕ) :
    quotientVolume b K t = volume b K t := by
  rw [← quotientVolume_canonical]
  congr 1

theorem quotientCount_eq (b : Fin k) (K : AddSubgroup (Gamma k))
    [d : DecidableEq (Gamma k ⧸ K)] (t : ℕ) :
    quotientCount b K t = winCount b K t := by
  rw [← quotientCount_canonical]
  congr 1

def tableInterval (b : Fin k) (x : Bool) : IntervalData k := fun e P =>
  letI : DecidablePred (· ∈ presented x P) := presentMem x P
  let t := tableSteps k e
  let c := (quotientCount b (presented x P) t : ℚ)
  (max (1 / (k:ℚ)) (c / quotientVolume b (presented x P) t),
    min 1 (c / quotientVolume b (presented x P) (t-1)))

theorem tableInterval_eq (b : Fin k) (x : Bool) (e : ℚ) (P : RowTests k) :
    tableInterval b x e P =
    (max (1 / (k:ℚ)) ((winCount b (presented x P) (tableSteps k e) : ℚ) /
      volume b (presented x P) (tableSteps k e)),
     min 1 ((winCount b (presented x P) (tableSteps k e) : ℚ) /
      volume b (presented x P) (tableSteps k e - 1))) := by
  simp only [tableInterval,quotientVolume_eq,quotientCount_eq]

end CoveringTheory
