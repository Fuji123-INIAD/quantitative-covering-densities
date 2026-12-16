import CoveringTheory.TripleArithmetic
import CoveringTheory.TripleWitness
import CoveringTheory.ProductFour
import CoveringTheory.Symmetric

namespace CoveringTheory
open Finset Filter Topology

def tripleSet (a b : ℕ) : Finset ℤ := {0,(a:ℤ),(a:ℤ)+b}

def FKSFormula : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
    density (tripleSet a b) = tripleRatio a b

theorem fks_symmetric_iff :
    FKSFormula ↔ ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
      sInf {r | ∃ C : Set ℤ, SetCover (tripleSet a b) C ∧ r = lowerDensity symInterval C} =
        tripleRatio a b := by
  have h (a b) : (tripleSet a b).Nonempty := ⟨0,by simp [tripleSet]⟩
  simp only [symmetric_density (h _ _),FKSFormula]

theorem triple_witness (hf : FKSFormula) {L : ℕ} (hl : 5 ≤ L) (hr : L%3 = 2) :
    ∃ K : AddSubgroup (Gamma 3), Saturated K ∧ RootAvoiding K ∧ relationRank K = 1 ∧
      (∀ a ∈ K, a ≠ 0 → tripleLength L ≤ rowLength a) ∧
      3 * freq 0 K - 1 = 1 / (L:ℝ) := by
  obtain ⟨hs,ha,hk⟩ := primeKer_admissible (by decide : 3 ≤ 3) (by omega : 3 ≤ L-1)
  refine ⟨primeKer 3 (L-1), hs, ha, hk, ?_, ?_⟩
  · intro a h hne
    rw [tripleLength, ← tripleWitness_length hl]
    exact single_min h hne
  · have h := hf 1 (L-2) (by decide) (by omega) (by simp)
    simp only [tripleSet,Nat.cast_one] at h
    rw [tripleWitness_freq hl,h,triple_extreme hl hr]

theorem triple_strict_gap {L : ℕ} {ε : ℝ} (he : 0 < ε) (hl : L ∈ tripleOffenders ε) :
    ε < 1 / (L : ℝ) := by
  have h : 5 ≤ L := hl.1
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < L),mul_comm]
  exact (lt_div_iff₀ he).mp hl.2.2

theorem triple_lower (hf : FKSFormula) {L : ℕ} {ε : ℝ} (he : 0 < ε)
    (hl : L ∈ tripleOffenders ε) : tripleLength L ≤ radius 3 1 ε := by
  obtain ⟨K,hs,ha,hr,hd,hg⟩ := triple_witness hf hl.1 hl.2.1
  apply radius_test (K := K) (J := ⊥) (by decide) he ⟨hs,ha,hr.le⟩
    saturated_bot (freq_bot 3) (fun a h hn => hd a h hn)
  rw [show ((3:ℕ):ℝ) = 3 by norm_num,hg]
  exact triple_strict_gap he hl

theorem product_triple_lower (hf : FKSFormula) {l q : ℕ} [NeZero l] [NeZero (3*l)]
    (hq : 3*l+2-3-l ≤ q) {L : ℕ} {ε : ℝ} (he : 0 < ε)
    (hl : L ∈ tripleOffenders ε) : tripleLength L / Real.sqrt l ≤ radius (3*l) q ε := by
  obtain ⟨K,hs,ha,hr,hd,hg⟩ := triple_witness hf hl.1 hl.2.1
  exact product_test (by decide) hq hs ha hr he hd (by rw [show ((3:ℕ):ℝ) = 3 by norm_num,hg]; exact triple_strict_gap he hl)

end CoveringTheory
