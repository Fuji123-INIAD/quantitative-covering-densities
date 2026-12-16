import CoveringTheory.FiniteQuotient
import CoveringTheory.FiniteAverage
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

namespace CoveringTheory
open Finset
open scoped Pointwise

variable {G Q : Type*} [AddCommGroup G] [DecidableEq G]
  [AddCommGroup Q] [DecidableEq Q]

def LocalCover (F S A : Finset G) := ∀ f ∈ F, ∃ s ∈ S, f - s ∈ A

noncomputable def window (F S : Finset G) :=
  optimum F (F - S) (fun f y => f - y ∈ S)

variable {F S A W : Finset G} {p : G →+ Q} {c : Finset Q}

omit [DecidableEq G] in
theorem serves_iff : Serves F (fun f y => f - y ∈ S) A ↔ LocalCover F S A := by
  constructor <;> intro h f hf
  · obtain ⟨y, hy, hs⟩ := h f hf
    exact ⟨_, hs, by simpa using hy⟩
  · obtain ⟨s, hs, hy⟩ := h f hf
    exact ⟨_, hy, by simpa using hs⟩

theorem window_attained (F : Finset G) (hs : S.Nonempty) :
    ∃ A ⊆ F - S, LocalCover F S A ∧ A.card = window F S := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨A, ha, h, he⟩ := optimum_attained (serves_iff.mpr
    (show LocalCover F S (F - S) from fun f hf =>
      ⟨s, hs, mem_sub.mpr ⟨f, hf, s, hs, rfl⟩⟩))
  exact ⟨A, ha, serves_iff.mp h, he⟩

/-- Arbitrary finite centres can be pruned to the candidate set. -/
theorem window_le (h : LocalCover F S A) : window F S ≤ A.card := by
  refine le_trans (optimum_le (show A ∩ (F - S) ⊆ F - S from inter_subset_right) (serves_iff.mpr ?_))
    (card_le_card inter_subset_left)
  intro f hf
  obtain ⟨s, hs, hy⟩ := h f hf
  exact ⟨s, hs, mem_inter.mpr ⟨hy, mem_sub.mpr ⟨f,hf,s,hs,rfl⟩⟩⟩

theorem local_hits (F : Finset G) (hc : QuotCover p S c) (x : Q) :
    LocalCover F S (hits (F - S) p c x) := by
  intro f hf
  obtain ⟨s, hs, hy⟩ := hc (x + p f)
  exact ⟨s, hs, mem_filter.mpr ⟨mem_sub.mpr ⟨f,hf,s,hs,rfl⟩,
    by rwa [map_sub, ← add_sub_assoc]⟩⟩

theorem lower [Fintype Q] (F : Finset G) (hc : QuotCover p S c) :
    Fintype.card Q * window F S ≤ (F - S).card * c.card := by
  rw [← sum_hits (F - S) p c]
  simpa using (sum_le_sum (s := univ) (fun x _ => window_le (local_hits F hc x)))

theorem repair (hw : W + S ⊆ F) (ha : LocalCover F S A) (hc : QuotCover p S c) (x : Q) :
    QuotCover p S ((c \ shift p x W) ∪ shift p x A) := by
  intro q
  obtain ⟨s, hs, hy⟩ := hc q
  by_cases h : q - p s ∈ shift p x W
  · obtain ⟨w, hw', he⟩ := mem_image.mp h
    have hq : x + p (w + s) = q := by
      rw [map_add, ← add_assoc, he, sub_add_cancel]
    obtain ⟨t, ht, hz⟩ := ha (w + s) (hw (mem_add.mpr ⟨w,hw',s,hs,rfl⟩))
    exact ⟨t, ht, mem_union_right _ (mem_image.mpr
      ⟨_, hz, by rw [map_sub, ← add_sub_assoc, hq]⟩)⟩
  · exact ⟨s, hs, mem_union_left _ (mem_sdiff.mpr ⟨hy, h⟩)⟩

theorem removed_le (hw : W + S ⊆ F) (ho : Optimal p S c) (x : Q) :
    (c ∩ shift p x W).card ≤ window F S := by
  obtain ⟨s, hs, _⟩ := ho.1 0
  obtain ⟨A, _, ha, he⟩ := window_attained F (show S.Nonempty from ⟨s,hs⟩)
  have h := (ho.2 _ (repair hw ha ho.1 x)).trans (card_union_le _ _)
  have hi : (shift p x A).card ≤ A.card := card_image_le
  have hd := card_sdiff_add_card_inter c (shift p x W)
  omega

theorem upper [Fintype Q] (hw : W + S ⊆ F) (hp : Set.InjOn p ↑W) (ho : Optimal p S c) :
    W.card * c.card ≤ Fintype.card Q * window F S := by
  rw [← sum_inter_shift W p c hp]
  simpa using (sum_le_sum (s := univ) (fun x _ => removed_le hw ho x))

end CoveringTheory
