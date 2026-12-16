import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic

namespace CoveringTheory

variable {D C D' C' : Type*}

def Serves (d : Finset D) (R : D → C → Prop) (a : Finset C) : Prop :=
  ∀ x ∈ d, ∃ y ∈ a, R x y

def costs (d : Finset D) (c : Finset C) (R : D → C → Prop) : Set ℕ :=
  {n | ∃ a ⊆ c, Serves d R a ∧ a.card = n}

/-- Only interpreted as a minimum when feasible. -/
noncomputable def optimum (d : Finset D) (c : Finset C) (R : D → C → Prop) :=
  sInf (costs d c R)

variable {d : Finset D} {c a : Finset C} {R : D → C → Prop}

theorem optimum_attained (h : Serves d R c) :
    ∃ a ⊆ c, Serves d R a ∧ a.card = optimum d c R :=
  Nat.sInf_mem (show (costs d c R).Nonempty from ⟨_, c, Finset.Subset.refl _, h, rfl⟩)

theorem optimum_le (ha : a ⊆ c) (h : Serves d R a) : optimum d c R ≤ a.card :=
  Nat.sInf_le (show a.card ∈ costs d c R from ⟨a, ha, h, rfl⟩)

@[simp] theorem optimum_empty (c : Finset C) (R : D → C → Prop) : optimum ∅ c R = 0 :=
  Nat.eq_zero_of_le_zero (optimum_le (Finset.empty_subset c) (by simp [Serves]))

/-- Enumeration when the incidence relation is decidable. -/
def enumerate (d : Finset D) (c : Finset C) (R : D → C → Prop) [∀ x y, Decidable (R x y)] :=
  c.powerset.filter fun a => ∀ x ∈ d, ∃ y ∈ a, R x y

theorem mem_enumerate [∀ x y, Decidable (R x y)] :
    a ∈ enumerate d c R ↔ a ⊆ c ∧ Serves d R a := by simp [enumerate, Serves]

variable {d' : Finset D'} {c' : Finset C'} {R' : D' → C' → Prop}

/-- Demands need only lift, candidates need only map forward. -/
theorem optimum_map_le (h : Serves d R c) (f : D → D') (g : C → C')
    (hd : ∀ x' ∈ d', ∃ x ∈ d, f x = x') (hc : ∀ y ∈ c, g y ∈ c')
    (hr : ∀ x ∈ d, ∀ y ∈ c, R x y → R' (f x) (g y)) :
    optimum d' c' R' ≤ optimum d c R := by
  classical
  obtain ⟨a, ha, hs, he⟩ := optimum_attained h
  rw [← he]
  refine le_trans (optimum_le (a := a.image g) ?_ ?_) Finset.card_image_le
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact hc y (ha hy)
  · intro x' hx'
    obtain ⟨x, hx, rfl⟩ := hd x' hx'
    obtain ⟨y, hy, r⟩ := hs x hx
    exact ⟨_, Finset.mem_image_of_mem g hy, hr x hx y (ha hy) r⟩

theorem optimum_equiv [Fintype D] [Fintype C] [Fintype D'] [Fintype C']
    (h : Serves Finset.univ R Finset.univ) (f : D ≃ D') (g : C ≃ C')
    (hr : ∀ x y, R x y ↔ R' (f x) (g y)) :
    optimum Finset.univ Finset.univ R = optimum Finset.univ Finset.univ R' := by
  have back (x : D') (y : C') : R' x y ↔ R (f.symm x) (g.symm y) := by
    simpa using (hr (f.symm x) (g.symm y)).symm
  have h' : Serves Finset.univ R' Finset.univ := by
    intro x _
    obtain ⟨y, _, hy⟩ := h (f.symm x) (Finset.mem_univ _)
    exact ⟨g y, Finset.mem_univ _, by simpa using (hr _ _).mp hy⟩
  exact le_antisymm
    (optimum_map_le h' f.symm g.symm (fun x _ => ⟨f x, Finset.mem_univ _, f.symm_apply_apply x⟩)
      (fun _ _ => Finset.mem_univ _) (fun x _ y _ => (back x y).mp))
    (optimum_map_le h f g (fun x _ => ⟨f.symm x, Finset.mem_univ _, f.apply_symm_apply x⟩)
      (fun _ _ => Finset.mem_univ _) (fun x _ y _ => (hr x y).mp))

end CoveringTheory
