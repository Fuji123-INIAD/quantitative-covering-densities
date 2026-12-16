import CoveringTheory.Augment
import CoveringTheory.IndependentPatterns
namespace CoveringTheory
open Finset
attribute [local instance] branchDec
variable {k : ℕ} {x : Bool} {j : ℕ} {K : AddSubgroup (Gamma k)}

def realizeOne (x : Bool) (j : ℕ) (hj : capOK k x j)
    (P S : RowTests k) (c : BranchCode k) : Finset (RowTests k) :=
  if h : 0 ∉ P \ S ∧ branchTest x j (augment c S (P \ S)) then
    {(branchWitness x j _ hj h.2).val} else ∅

def solutions (x : Bool) (j : ℕ) (hj : capOK k x j)
    (P : RowTests k) (F : Finset (BranchCode k)) : Finset (RowTests k) :=
  (enumeratePatterns x j P).biUnion fun S => F.biUnion fun c => realizeOne x j hj P S c

theorem realize_sound (hj : capOK k x j) {P S Q : RowTests k} (hs : S ⊆ P)
    {c : BranchCode k} (hq : Q ∈ realizeOne x j hj P S c) :
    presented x Q ∈ branchSet x j c ∧ matchesRows P S (presented x Q) := by
  unfold realizeOne at hq
  split at hq
  · rename_i h
    rw [mem_singleton] at hq
    subst Q
    exact (augment_iff c hs).mp ⟨h.1,(branchWitness x j _ hj h.2).property⟩
  · exact (not_mem_empty _ hq).elim

theorem solutions_sound (hj : capOK k x j) {P Q : RowTests k} {F : Finset (BranchCode k)}
    (hq : Q ∈ solutions x j hj P F) : presented x Q ∈ constrained x j F := by
  rw [solutions,enumeratePatterns_eq] at hq
  obtain ⟨S,hS,hu⟩ := mem_biUnion.mp hq
  obtain ⟨c,hc,h⟩ := mem_biUnion.mp hu
  exact Set.mem_iUnion₂.mpr ⟨c,hc,(realize_sound hj (full_sound hS).1 h).1⟩

theorem solutions_cover (hj : capOK k x j) (P : RowTests k) {F : Finset (BranchCode k)}
    (hK : K ∈ constrained x j F) :
    ∃ Q ∈ solutions x j hj P F, ∀ a ∈ P, a ∈ K ↔ a ∈ presented x Q := by
  obtain ⟨S,hS,hm,_⟩ := full_cover P (constrained_ambient hK)
  obtain ⟨c,hc,h⟩ := Set.mem_iUnion₂.mp hK
  have hs := (full_sound hS).1
  obtain ⟨h0,hA⟩ := (augment_iff c hs).mpr ⟨h,hm⟩
  have ht := (feasibility hj).mpr ⟨K,hA⟩
  let Q := (branchWitness x j _ hj ht).val
  have hq : Q ∈ realizeOne x j hj P S c := by
    rw [realizeOne,dif_pos ⟨h0,ht⟩]
    exact mem_singleton_self _
  rw [solutions,enumeratePatterns_eq]
  exact ⟨Q,mem_biUnion.mpr ⟨S,hS,mem_biUnion.mpr ⟨c,hc,hq⟩⟩,
    fun a ha => (hm a ha).symm.trans ((realize_sound hj hs hq).2 a ha)⟩

end CoveringTheory
