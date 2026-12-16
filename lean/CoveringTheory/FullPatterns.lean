import CoveringTheory.BranchDecision

namespace CoveringTheory
open Finset
variable {k : ℕ} {x : Bool} {j : ℕ} {K : AddSubgroup (Gamma k)}
attribute [local instance] presentMem presentValid

def matchesRows (P S : RowTests k) (K : AddSubgroup (Gamma k)) : Prop :=
  ∀ a ∈ P, a ∈ S ↔ a ∈ K

def positiveRows (P : RowTests k) (K : AddSubgroup (Gamma k)) [DecidablePred (· ∈ K)] :=
  P.filter (· ∈ K)

def fullPatterns (x : Bool) (j : ℕ) (P : RowTests k) : Finset (RowTests k) :=
  P.powerset.filter fun S => presented x S ∈ ambientFamily k x j ∧
    ∀ a ∈ P, a ∈ presented x S → a ∈ S

theorem full_sound {P S : RowTests k} (h : S ∈ fullPatterns x j P) :
    S ⊆ P ∧ presented x S ∈ ambientFamily k x j ∧ matchesRows P S (presented x S) := by
  obtain ⟨hs,hk,hn⟩ := mem_filter.mp h
  exact ⟨mem_powerset.mp hs,hk,fun a ha => ⟨fun hm => presented_subset x S hm,hn a ha⟩⟩

theorem full_least {P S : RowTests k} (hs : S ⊆ P)
    (hK : K ∈ ambientFamily k x j) (hm : matchesRows P S K) : presented x S ≤ K :=
  (presented_le (ambient_iff.mp hK).1).mpr (fun a ha => (hm a (hs ha)).mp ha)

theorem full_complete {P S : RowTests k} (hs : S ⊆ P)
    (hK : K ∈ ambientFamily k x j) (hm : matchesRows P S K) : S ∈ fullPatterns x j P := by
  have h := full_least hs hK hm
  obtain ⟨_,hr,hd⟩ := ambient_iff.mp hK
  refine mem_filter.mpr ⟨mem_powerset.mpr hs,ambient_iff.mpr ⟨presented_sat x S,
    fun i l hil ha => hr i l hil (h ha),(membership_rank_mono h).trans hd⟩,?_⟩
  exact fun a ha hv => (hm a ha).mpr (h hv)

theorem full_cover (P : RowTests k) (hK : K ∈ ambientFamily k x j) :
    ∃ S ∈ fullPatterns x j P, matchesRows P S K ∧ presented x S ≤ K := by
  classical
  let S := P.filter (· ∈ K)
  have hs : S ⊆ P := filter_subset _ _
  have hm : matchesRows P S K := fun a ha => by simp [S,ha]
  exact ⟨S,full_complete hs hK hm,hm,full_least hs hK hm⟩

theorem full_unique {P S T : RowTests k} (hs : S ∈ fullPatterns x j P)
    (ht : T ∈ fullPatterns x j P) (h : presented x S = presented x T) : S = T := by
  obtain ⟨hs,_,ms⟩ := full_sound hs
  obtain ⟨ht,_,mt⟩ := full_sound ht
  rw [h] at ms
  exact Subset.antisymm (fun a ha => (mt a (hs ha)).mpr ((ms a (hs ha)).mp ha))
    (fun a ha => (ms a (ht ha)).mpr ((mt a (ht ha)).mp ha))

theorem matches_table {P S : RowTests k} {J : AddSubgroup (Gamma k)}
    (b : Fin k) {t : ℕ} (hp : words b (2*t) ⊆ P)
    (hk : matchesRows P S K) (hj : matchesRows P S J) : SameTable t K J := by
  intro a ha
  have hm := hp ((mem_words b _ a).mpr ha)
  exact (hk a hm).symm.trans (hj a hm)

end CoveringTheory
