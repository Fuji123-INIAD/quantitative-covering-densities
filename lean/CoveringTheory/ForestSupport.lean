import CoveringTheory.RootCycles
import CoveringTheory.CanonicalWords

namespace CoveringTheory
variable {k : ℕ}

/-- Positive and negative subwords of a signed relation. -/
def positiveWord (z : Edge k → ℤ) : Edge k → ℕ := fun i => (z i).toNat

theorem split_flow (z : Edge k → ℤ) :
    flow z = rootSum (positiveWord z) - rootSum (positiveWord (-z)) := by
  rw [rootSum, rootSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : z i = (positiveWord z i : ℤ) - (positiveWord (-z) i : ℤ) := by
    simp only [positiveWord, Pi.neg_apply]
    omega
  conv => lhs; rw [h]
  rw [sub_zsmul, natCast_zsmul, natCast_zsmul, sub_eq_add_neg]

theorem split_subwords {u : Edge k → ℕ} {z : Edge k → ℤ} (hz : UnitFlow (supp u) z) :
    positiveWord z ≤ u ∧ positiveWord (-z) ≤ u := by
  have aux (i : Edge k) : (z i).toNat ≤ u i ∧ (-z i).toNat ≤ u i := by
    obtain ⟨hl,hr,hs⟩ := hz i
    by_cases h : z i = 0
    · simp [h]
    have hi : 0 < u i := (Finset.mem_filter.mp (hs h)).2
    omega
  exact ⟨fun i => (aux i).1, fun i => (aux i).2⟩

/-- Both parts of a circulation would be normal in the same fibre.
This compares the two cancellable subwords before adding their complements. -/
theorem normal_support (K : AddSubgroup (Gamma k)) (u : Edge k → ℕ)
    (hu : Normal (qSum K) u) : (supp u).card ≤ k - 1 := by
  by_contra! h
  obtain ⟨z,hz,hf,hn⟩ := signed_cycle _ h
  obtain ⟨hp,hm⟩ := split_subwords hz
  have he := sub_eq_zero.mp ((split_flow z).symm.trans hf)
  have hd := normal_down (qSum K) (qSum_add K) u
  have eq := normal_unique (hd _ hu hp) (hd _ hu hm)
    (congrArg (QuotientAddGroup.mk' K) he)
  apply hn
  funext i
  have hi := congrFun eq i
  simp only [positiveWord, Pi.neg_apply] at hi
  change z i = 0
  omega

end CoveringTheory
