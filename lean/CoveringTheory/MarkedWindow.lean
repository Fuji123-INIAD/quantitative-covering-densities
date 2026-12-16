import CoveringTheory.Transport
import CoveringTheory.RootGrowth

/-! The finite window associated to the marked quotient in REV3 §2. -/
namespace CoveringTheory
open Finset
open scoped Pointwise Classical

theorem gamma_fg (k : ℕ) : AddGroup.FG (Gamma k) := by
  apply Module.Finite.iff_addGroup_fg.mp
  change Module.Finite ℤ (zeroSum k).toIntSubmodule
  infer_instance

variable {k : ℕ} (base : Fin k) (K : AddSubgroup (Gamma k))

theorem gamma_quotient_fg : AddGroup.FG (Gamma k ⧸ K) := by
  letI := gamma_fg k
  infer_instance

noncomputable def shape : Finset (Gamma k ⧸ K) :=
  (marks base).image (QuotientAddGroup.mk' K)

noncomputable def freq : ℝ := density (shape base K)

noncomputable def demands (t : ℕ) := layer base K (t-1) + shape base K

noncomputable def winCount (t : ℕ) := window (demands base K t) (shape base K)

theorem shape_nonempty : (shape base K).Nonempty :=
  ⟨_, mem_image_of_mem _ (show mark base base ∈ marks base from
    mem_image_of_mem _ (mem_univ base))⟩

theorem shape_card (h : RootAvoiding K) : (shape base K).card = k := by
  rw [shape, marks, image_image]
  change (univ.image (quotientMark K base)).card = k
  rw [card_image_of_injective _ ((quotientMark_injective_iff K base).mpr h)]
  simp

theorem demand_sub_shape (t : ℕ) (ht : 1 ≤ t) :
    demands base K t - shape base K = layer base K t := by
  obtain _ | t := t
  · omega
  simp only [demands, shape, layer, Nat.add_sub_cancel, words]
  rw [← Finset.image_add]
  exact (Finset.image_image₂_distrib (map_sub (QuotientAddGroup.mk' K))).symm

theorem winCount_pos (t : ℕ) : 0 < winCount base K t := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (layer base K (t-1)).card from
    volume_pos base K (t-1))
  obtain ⟨s, hs⟩ := shape_nonempty base K
  obtain ⟨A, _, hc, he⟩ := window_attained (demands base K t) (shape_nonempty base K)
  obtain ⟨_, _, hy⟩ := hc (a+s) (mem_add.mpr ⟨a,ha,s,hs,rfl⟩)
  rw [winCount, ← he]
  exact card_pos.mpr ⟨_, hy⟩

/-- The common local optimum bounds both sides for every subgroup, even when
the quotient identifies marks. -/
theorem marked_interval (t : ℕ) (ht : 1 ≤ t) :
    (winCount base K t : ℝ) / volume base K t ≤ freq base K ∧
      freq base K ≤ (winCount base K t : ℝ) / volume base K (t-1) := by
  letI := gamma_quotient_fg K
  have he : (layer base K (t-1)).Nonempty := card_pos.mp (volume_pos base K (t-1))
  have h := expanded he (shape_nonempty base K)
  unfold volume
  rw [← demand_sub_shape base K t ht]
  exact h

theorem freq_mono {J K : AddSubgroup (Gamma k)} (h : J ≤ K) :
    freq base J ≤ freq base K := by
  let p := QuotientAddGroup.map J K (AddMonoidHom.id (Gamma k)) h
  have hp : Function.Surjective p := by
    intro q
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective K q
    exact ⟨QuotientAddGroup.mk' J a, rfl⟩
  have he : (shape base J).image p = shape base K := by
    rw [shape, image_image]
    rfl
  exact (density_quotient p hp (shape_nonempty base J)).trans_eq (congrArg density he)

end CoveringTheory
