import CoveringTheory.RadiusTest
import Mathlib.Topology.Compactness.Compact

/-! REV3 A.4. Incidence equality gives finite translated patches of zero
surplus. Compactness assembles them without imposing periodicity. -/
namespace CoveringTheory
open Finset

variable {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]

def Tiles (S : Finset G) (C : Set G) : Prop :=
  ∀ x : G, ∃! s : G, s ∈ S ∧ x - s ∈ C

/-- No surplus on a prescribed finite set of demands. Count all source
labels even when their quotient images coincide. -/
theorem exact_shift [Fintype Q] {p : G →+ Q} {S : Finset G} {c : Finset Q}
    (hc : QuotCover p S c) (F : Finset G)
    (hsmall : F.card * (S.card * c.card) < (F.card + 1) * Fintype.card Q) :
    ∃ q : Q, ∀ x ∈ F, ∃! s : ↥S, q + p (x - s.val) ∈ c := by
  classical
  let m (y : Q) := (hits S (fun s => -p s) c y).card
  have hm (y : Q) : 1 ≤ m y := by
    obtain ⟨s, hs, h⟩ := hc y
    exact card_pos.mpr ⟨s, mem_filter.mpr ⟨hs, by simpa [sub_eq_add_neg] using h⟩⟩
  have total : (∑ q : Q, ∑ x ∈ F, m (q + p x)) = F.card * (S.card * c.card) := by
    rw [sum_comm]
    have each (x : G) : (∑ q : Q, m (q + p x)) = S.card * c.card :=
      (Equiv.sum_comp (Equiv.addRight (p x)) m).trans (sum_hits S (fun s => -p s) c)
    simp [each]
  have hex : ∃ q : Q, ∀ x ∈ F, m (q + p x) = 1 := by
    by_contra! hbad
    have bad (q : Q) : F.card + 1 ≤ ∑ x ∈ F, m (q + p x) := by
      obtain ⟨x, hx, hn⟩ := hbad q
      have hl : (∑ _ ∈ F, 1) < ∑ y ∈ F, m (q + p y) :=
        sum_lt_sum (fun y _ => hm _) ⟨x,hx,lt_of_le_of_ne (hm _) (Ne.symm hn)⟩
      simpa using hl
    have le := sum_le_sum (s := univ) (fun q _ => bad q)
    rw [total, sum_const, card_univ, smul_eq_mul, mul_comm] at le
    exact (not_le.mpr hsmall) le
  obtain ⟨q,hq⟩ := hex
  refine ⟨q, fun x hx => ?_⟩
  obtain ⟨s,hs⟩ := card_eq_one.mp (hq x hx)
  have spec (y : G) : y ∈ S ∧ q + p (x - y) ∈ c ↔ y = s := by
    rw [← mem_singleton, ← hs, hits, mem_filter, map_sub, sub_eq_add_neg, add_assoc]
  have h := (spec s).mpr rfl
  exact ⟨⟨s,h.1⟩, h.2, fun t ht => Subtype.ext ((spec t.val).mp ⟨t.property,ht⟩)⟩

theorem exact_patch {S : Finset G} (hs : S.Nonempty)
    (he : density S = 1 / (S.card : ℝ)) (F : Finset G) :
    ∃ f : G → Bool, ∀ x ∈ F, ∃! s : ↥S, f (x - s.val) = true := by
  classical
  have hp : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  let D := insert (0 : G) F
  have hd : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (insert_nonempty _ _))
  have lt : density S < (D.card + 1 : ℝ) / (D.card * (S.card : ℝ)) := by
    rw [he, div_lt_div_iff₀ hp (mul_pos hd hp), one_mul, add_mul, one_mul]
    exact lt_add_of_pos_right _ hp
  obtain ⟨_,⟨P, fi, c, hc, rfl⟩,hlt⟩ := exists_lt_of_csInf_lt (fractions_nonempty hs) lt
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (mul_pos hd hp),
    mul_comm (c.card : ℝ), mul_assoc] at hlt
  obtain ⟨q,hq⟩ := exact_shift hc D (by exact_mod_cast hlt)
  refine ⟨fun x => decide (q + QuotientAddGroup.mk' P x ∈ c), fun x hx => ?_⟩
  simpa only [decide_eq_true_eq] using hq x (mem_insert_of_mem hx)

theorem tiling_of_equality {S : Finset G} (hs : S.Nonempty)
    (he : density S = 1 / (S.card : ℝ)) : ∃ C : Set G, Tiles S C := by
  let A : Set (↥S → Bool) := {g | ∃! s, g s = true}
  let patch (x : G) (f : G → Bool) : ↥S → Bool := fun s => f (x - s.val)
  let test (x : G) : Set (G → Bool) := patch x ⁻¹' A
  have closed (x : G) : IsClosed (test x) := by
    have h : Continuous (patch x) := continuous_pi fun s => continuous_apply (x - s.val)
    exact (isClosed_discrete A).preimage h
  have finite (F : Finset G) : (Set.univ ∩ ⋂ x ∈ F, test x).Nonempty := by
    obtain ⟨f,hf⟩ := exact_patch hs he F
    exact ⟨f,Set.mem_univ _,Set.mem_iInter₂.mpr (fun x hx => hf x hx)⟩
  obtain ⟨f,_,hf⟩ := isCompact_univ.inter_iInter_nonempty test closed finite
  refine ⟨{x | f x = true}, fun x => ?_⟩
  obtain ⟨s,hs',hu⟩ := (show ∃! s : ↥S, f (x - s.val) = true from Set.mem_iInter.mp hf x)
  exact ⟨s.val, ⟨s.property,hs'⟩, fun y hy => congrArg Subtype.val (hu ⟨y,hy.1⟩ hy.2)⟩

end CoveringTheory
