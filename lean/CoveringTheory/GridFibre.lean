import CoveringTheory.TransferGrid
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.Abel

namespace CoveringTheory
open Finset

variable {W V : Type*} [AddCommGroup W] [AddCommGroup V]

/-- Exact count before reducing offsets modulo a source period. Each e ∈ E
selects the unique t with v−e+j(t) ∈ F, and this representative is u. -/
theorem grid_fibres {j : W →+ V} {D : ℕ} {F E : Finset V} {v : V}
    (hj : Function.Injective j) (hf : Transversal j D F)
    (he : ∀ e ∈ E, e ∈ grid j D) (hv : v ∈ grid j D) :
    ∃ N : V → Finset W, (∀ u ∈ F, ∀ t : W, t ∈ N u ↔ v + j t - u ∈ E) ∧
      ∑ u ∈ F, (N u).card = E.card := by
  have inj (u : V) : Function.Injective (fun t => v + j t - u) := by
    intro a b h
    exact hj (add_left_cancel (sub_left_inj.mp h))
  let N (u : V) := E.preimage (fun t => v + j t - u) (inj u).injOn
  have mem (u : V) (t : W) : t ∈ N u ↔ v + j t - u ∈ E := mem_preimage
  refine ⟨N, fun u _ => mem u, ?_⟩
  rw [← card_sigma]
  refine card_bij (fun p _ => v + j p.2 - p.1) ?_ ?_ ?_
  · intro p hp
    exact (mem _ _).mp (mem_sigma.mp hp).2
  · rintro ⟨u,t⟩ hu ⟨u',t'⟩ hu' h
    change v + j t - u = v + j t' - u' at h
    have ha := he _ ((mem u t).mp (mem_sigma.mp hu).2)
    have hrep := hf.2 _ ((grid j D).sub_mem hv ha)
    have ht : t = t' := by
      apply hrep.unique
      · rw [show v - (v + j t - u) + j t = u by abel]
        exact (mem_sigma.mp hu).1
      · rw [h, show v - (v + j t' - u') + j t' = u' by abel]
        exact (mem_sigma.mp hu').1
    subst t'
    have huEq : u = u' := sub_right_inj.mp h
    subst u'
    rfl
  · intro e he'
    obtain ⟨t, ht, _⟩ := hf.2 _ ((grid j D).sub_mem hv (he e he'))
    have eq : v + j t - (v - e + j t) = e := by abel
    exact ⟨⟨v - e + j t,t⟩, mem_sigma.mpr ⟨ht, (mem _ _).mpr (eq.symm ▸ he')⟩, eq⟩

end CoveringTheory
