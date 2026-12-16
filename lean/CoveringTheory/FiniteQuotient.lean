import CoveringTheory.FiniteCover
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Module.Submodule.Lattice

namespace CoveringTheory

variable {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]

theorem quotient_eq (P : AddSubgroup G) (a b : G) :
    QuotientAddGroup.mk' P a = QuotientAddGroup.mk' P b ↔ a - b ∈ P := by
  change (a : G ⧸ P) = (b : G ⧸ P) ↔ _
  rw [eq_comm, QuotientAddGroup.eq, add_comm, sub_eq_add_neg]

theorem quotient_injOn (P : AddSubgroup G) (w : Finset G) :
    Set.InjOn (QuotientAddGroup.mk' P) ↑w ↔
      ∀ a ∈ w, ∀ b ∈ w, a - b ∈ P → a = b := by
  simp only [Set.InjOn, Finset.mem_coe, quotient_eq]

/-- Retain serving marks in the source, allowing repetitions in their image. -/
def QuotCover (p : G →+ Q) (S : Finset G) (c : Finset Q) : Prop :=
  ∀ q : Q, ∃ s ∈ S, q - p s ∈ c

def Optimal (p : G →+ Q) (S : Finset G) (c : Finset Q) : Prop :=
  QuotCover p S c ∧ ∀ b, QuotCover p S b → c.card ≤ b.card

variable {p : G →+ Q} {S : Finset G} {c : Finset Q}

theorem optimal_exists [Fintype Q] (p : G →+ Q) (hs : S.Nonempty) :
    ∃ c, Optimal p S c := by
  let R (q y : Q) := ∃ s ∈ S, q - p s = y
  have iffC (b : Finset Q) : Serves Finset.univ R b ↔ QuotCover p S b := by
    constructor
    · intro h q
      obtain ⟨_, hy, s, hS, rfl⟩ := h q (Finset.mem_univ q)
      exact ⟨s, hS, hy⟩
    · intro h q _
      obtain ⟨s, hS, hy⟩ := h q
      exact ⟨_, hy, s, hS, rfl⟩
  obtain ⟨s, hS⟩ := hs
  obtain ⟨a, _, ha, he⟩ := optimum_attained ((iffC Finset.univ).2
    (fun _ => ⟨s, hS, Finset.mem_univ _⟩))
  exact ⟨a, (iffC a).1 ha, fun b hb => he.le.trans
    (optimum_le (Finset.subset_univ b) ((iffC b).2 hb))⟩

theorem pullback_iff (hp : Function.Surjective p) :
    QuotCover p S c ↔ ∀ x : G, ∃ s ∈ S, p (x - s) ∈ c := by
  simp only [map_sub]
  exact hp.forall (p := fun q => ∃ s ∈ S, q - p s ∈ c)

theorem periodic (p : G →+ Q) (c : Finset Q) (x t : G) (ht : t ∈ p.ker) :
    p (x + t) ∈ c ↔ p x ∈ c := by
  rw [map_add, show p t = 0 from ht, add_zero]

/-- An invariant centre set descends to the quotient, with exactly the same pullback. -/
theorem descend (P : AddSubgroup G) [Fintype (G ⧸ P)] (C : Set G)
    (h : ∀ x t, t ∈ P → x ∈ C → x + t ∈ C) :
    ∃ b : Finset (G ⧸ P), ∀ x, QuotientAddGroup.mk' P x ∈ b ↔ x ∈ C := by
  classical
  refine ⟨Finset.univ.filter (fun q => q ∈ (QuotientAddGroup.mk' P '' C)), ?_⟩
  intro x
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  constructor
  · rintro ⟨y, hy, he⟩
    simpa using h y (x - y) ((quotient_eq P x y).mp he.symm) hy
  · exact fun hx => ⟨x, hx, rfl⟩

end CoveringTheory
