import CoveringTheory.TilingCompact
import CoveringTheory.SmallExpansion

/-! REV3 A.4, converse. Disjoint translates in an arbitrary tiling bound
the local covering number on windows with small boundary. -/
namespace CoveringTheory
open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] {S : Finset G} {C : Set G}

theorem tiling_window [DecidableEq G] (h : Tiles S C) (F : Finset G) :
    window F S * S.card ≤ (F - S + S).card := by
  classical
  let A := (F - S).filter (fun x => x ∈ C)
  have cov : LocalCover F S A := by
    intro x hx
    obtain ⟨s,⟨hs,hc⟩,_⟩ := h x
    exact ⟨s,hs,mem_filter.mpr ⟨mem_sub.mpr ⟨x,hx,s,hs,rfl⟩,hc⟩⟩
  refine (Nat.mul_le_mul_right _ (window_le cov)).trans ?_
  rw [← card_product]
  apply card_le_card_of_injOn (fun p : G × G => p.1 + p.2)
  · intro p hp
    have ha := mem_product.mp hp
    exact mem_add.mpr ⟨_,(mem_filter.mp ha.1).1,_,ha.2,rfl⟩
  · intro p hp q hq eq
    change p.1 + p.2 = q.1 + q.2 at eq
    have serv (r : G × G) (hr : r ∈ A ×ˢ S) : r.2 ∈ S ∧ r.1 + r.2 - r.2 ∈ C := by
      rw [add_sub_cancel_right]
      exact ⟨(mem_product.mp hr).2, (mem_filter.mp (mem_product.mp hr).1).2⟩
    have hs : p.2 = q.2 := (h (p.1 + p.2)).unique (serv p hp) (by rw [eq]; exact serv q hq)
    rw [hs] at eq
    exact Prod.ext (add_right_cancel eq) hs

theorem equality_of_tiling [AddGroup.FG G] (hs : S.Nonempty) (h : Tiles S C) :
    density S = 1 / (S.card : ℝ) := by
  classical
  refine le_antisymm ?_ (density_incidence hs)
  by_contra! hlt
  have hk : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  obtain ⟨r,hr,hr'⟩ := exists_between ((div_lt_iff₀ hk).mp hlt)
  let U := S ∪ (S + S)
  have hu : U.Nonempty := hs.mono subset_union_left
  obtain ⟨F,hf,he⟩ := small_expansion U hu hr
  have inc : F + S - S + S ⊆ F - U + U := by
    intro x hx
    obtain ⟨a,ha,s,hs',rfl⟩ := mem_add.mp hx
    obtain ⟨b,hb,t,ht,rfl⟩ := mem_sub.mp ha
    obtain ⟨f,hf',u,hU,rfl⟩ := mem_add.mp hb
    exact mem_add.mpr ⟨f-t, mem_sub.mpr ⟨f,hf',t,mem_union_left _ ht,rfl⟩, u+s,
      mem_union_right _ (mem_add.mpr ⟨u,hU,s,hs',rfl⟩), by abel⟩
  have hw : (window (F + S) S : ℝ) * S.card ≤ r * F.card := by
    refine le_trans ?_ he
    exact_mod_cast (tiling_window h (F + S)).trans (card_le_card inc)
  have hbound := mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hf))).mp (expanded hf hs).2) hk.le
  apply (not_le.mpr hr')
  refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr (card_pos.mpr hf) : 0 < (F.card : ℝ))
  rw [mul_right_comm]
  exact hbound.trans hw

/-- A.4, including nonperiodic tilings. -/
theorem density_eq_iff_tiling [AddGroup.FG G] (hs : S.Nonempty) :
    density S = 1 / (S.card : ℝ) ↔ ∃ C : Set G, Tiles S C :=
  ⟨tiling_of_equality hs, fun ⟨_,h⟩ => equality_of_tiling hs h⟩

end CoveringTheory
