import CoveringTheory.Multiplicity
import Mathlib.Order.PiLex
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Lattice

/-! Global degree-lex selection in the fibres of a map from a free commutative monoid. -/
namespace CoveringTheory

variable {I Q : Type*} [Fintype I]

/-- One fixed coordinate order for all fibres and radii. -/
noncomputable def lexKey (u : I → ℕ) : Lex (Fin (Fintype.card I) → ℕ) :=
  toLex (fun i => u ((Fintype.equivFin I).symm i))

theorem lexKey_injective : Function.Injective (lexKey (I := I)) := by
  intro u v h
  unfold lexKey at h
  have he := toLex_inj.mp h
  funext i
  simpa using congrFun he (Fintype.equivFin I i)

def Prefer (u v : I → ℕ) : Prop :=
  degree u < degree v ∨ (degree u = degree v ∧ lexKey u < lexKey v)

theorem prefer_add {u v : I → ℕ} (h : Prefer u v) (w : I → ℕ) :
    Prefer (u + w) (v + w) := by
  unfold Prefer
  rw [degree_add, degree_add]
  rcases h with hd | ⟨hd, i, hinit, hi⟩
  · exact Or.inl (Nat.add_lt_add_right hd _)
  · refine Or.inr ⟨congrArg (· + degree w) hd, i, ?_, Nat.add_lt_add_right hi _⟩
    intro j hj
    exact congrArg (· + w ((Fintype.equivFin I).symm j)) (hinit j hj)

/-- No strictly preferred representative of the same image exists. -/
def Normal (p : (I → ℕ) → Q) (u : I → ℕ) : Prop :=
  ∀ v, p u = p v → ¬ Prefer v u

theorem normal_zero (p : (I → ℕ) → Q) : Normal p 0 := by
  intro v _ h
  have hz : degree (0 : I → ℕ) = 0 := degree_eq_zero.mpr rfl
  rcases h with hd | ⟨hd, hl⟩
  · exact (Nat.not_lt_zero _) (hd.trans_eq hz)
  · rw [degree_eq_zero.mp (hd.trans hz)] at hl
    exact lt_irrefl _ hl

variable {p : (I → ℕ) → Q} {u v : I → ℕ}

theorem normal_min (h : Normal p u) (he : p u = p v) : degree u ≤ degree v :=
  le_of_not_gt fun hv => h v he (Or.inl hv)

theorem normal_unique (hu : Normal p u) (hv : Normal p v) (he : p u = p v) : u = v := by
  have hd := le_antisymm (normal_min hu he) (normal_min hv he.symm)
  exact lexKey_injective (le_antisymm
    (le_of_not_gt fun h => hu v he (Or.inr ⟨hd.symm, h⟩))
    (le_of_not_gt fun h => hv u he.symm (Or.inr ⟨hd, h⟩)))

theorem normal_exists (p : (I → ℕ) → Q) (hp : Function.Surjective p) (q : Q) :
    ∃ u, Normal p u ∧ p u = q := by
  classical
  let degrees : Set ℕ := {n | ∃ u, p u = q ∧ degree u = n}
  obtain ⟨a, ha⟩ := hp q
  obtain ⟨b, hb, hb'⟩ := Nat.sInf_mem (show degrees.Nonempty from ⟨_, a, ha, rfl⟩)
  let B := cut (fun w => p w = q) (sInf degrees)
  have hB : B.Nonempty := ⟨b, mem_cut.mpr ⟨hb, hb'.le⟩⟩
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image B lexKey hB
  obtain ⟨hwq, hwd⟩ := mem_cut.mp hw
  refine ⟨w, ?_, hwq⟩
  intro y he h
  have hyq : p y = q := he.symm.trans hwq
  rcases h with hlt | ⟨hd, hl⟩
  · exact (not_lt_of_ge (Nat.sInf_le (show degree y ∈ degrees from ⟨y, hyq, rfl⟩)))
      (hlt.trans_le hwd)
  · exact (not_lt_of_ge (hmin y (mem_cut.mpr ⟨hyq, hd.le.trans hwd⟩))) hl

theorem normal_down [AddCommGroup Q] (p : (I → ℕ) → Q)
    (ha : ∀ u v, p (u + v) = p u + p v) :
    ∀ u v, Normal p u → v ≤ u → Normal p v := by
  intro u v hu hv w he h
  have recov : v + (u - v) = u := funext fun i => Nat.add_sub_of_le (hv i)
  have hc := prefer_add h (u - v)
  rw [recov] at hc
  exact hu _ (by rw [ha w, ← he, ← ha, recov]) hc

end CoveringTheory
