import CoveringTheory.Multiplicity
import CoveringTheory.RootGeometry

/-! Directed-root multiplicities in the full lattice, then in an arbitrary quotient. -/

namespace CoveringTheory

abbrev Edge (k : ℕ) := {p : Fin k × Fin k // p.1 ≠ p.2}

def edgeRoot {k : ℕ} (e : Edge k) := root e.val.1 e.val.2

variable {k : ℕ}

def rootSum (u : Edge k → ℕ) : Gamma k := ∑ i, u i • edgeRoot i

def qSum (K : AddSubgroup (Gamma k)) (u : Edge k → ℕ) : Gamma k ⧸ K :=
  QuotientAddGroup.mk' K (rootSum u)

theorem rootSum_zero : rootSum (0 : Edge k → ℕ) = 0 := by
  simp [rootSum, zero_nsmul]

theorem rootSum_add (u v : Edge k → ℕ) :
    rootSum (u + v) = rootSum u + rootSum v := by
  simp [rootSum, add_nsmul, Finset.sum_add_distrib]

theorem rootSum_atom (i : Edge k) : rootSum (atom i) = edgeRoot i := by
  simp [rootSum, atom, ite_smul, zero_nsmul]

theorem qSum_zero (K : AddSubgroup (Gamma k)) : qSum K 0 = 0 := by
  rw [qSum, rootSum_zero, map_zero]

theorem qSum_add (K : AddSubgroup (Gamma k)) (u v : Edge k → ℕ) :
    qSum K (u + v) = qSum K u + qSum K v := by
  simp only [qSum, rootSum_add, map_add]

/-- Delete one copy at a time, before any identifications in the quotient. -/
theorem l1_rootSum_le (u : Edge k → ℕ) : l1Length (rootSum u) ≤ 2 * degree u := by
  suffices h : ∀ t, ∀ v : Edge k → ℕ, degree v ≤ t → l1Length (rootSum v) ≤ 2 * t from
    h (degree u) u le_rfl
  intro t
  induction t with
  | zero =>
    intro v hv
    have h0 : v = 0 := degree_eq_zero.mp (Nat.eq_zero_of_le_zero hv)
    simp [h0, rootSum_zero, l1Length]
  | succ t ih =>
    intro v hv
    by_cases h0 : v = 0
    · simp [h0, rootSum_zero, l1Length]
    have hex : ∃ i, 0 < v i := by
      by_contra! h
      exact h0 (funext fun i => Nat.eq_zero_of_le_zero (h i))
    obtain ⟨i, hi⟩ := hex
    let w := v - atom i
    have restore : w + atom i = v := by
      funext j
      by_cases hj : j = i
      · subst j
        exact Nat.sub_add_cancel (show atom i i ≤ v i by simpa [atom] using hi)
      · simp [w, atom, hj]
    rw [← restore, degree_add, degree_atom] at hv
    rw [← restore, rootSum_add, rootSum_atom]
    exact (root_step (rootSum w) i.val.1 i.val.2).trans
      (by have := ih w (by omega); omega)

/-- Descent chooses a genuine directed edge, even if some marks agree modulo K. -/
theorem rootBall_iff_sum (t : ℕ) (a : Gamma k) :
    a ∈ rootBall k t ↔ ∃ u, degree u ≤ t ∧ rootSum u = a := by
  change l1Length a ≤ 2 * t ↔ _
  constructor
  · intro ha
    induction t generalizing a with
    | zero =>
      have h0 : a = 0 := by
        by_contra h
        obtain ⟨_, _, _, he⟩ := root_descent h
        omega
      exact ⟨0, by simp [degree], rootSum_zero.trans h0.symm⟩
    | succ t ih =>
      by_cases h0 : a = 0
      · exact ⟨0, by simp [degree], rootSum_zero.trans h0.symm⟩
      obtain ⟨i, j, hn, he⟩ := root_descent h0
      obtain ⟨u, hu, hu'⟩ := ih (a - root i j) (by omega)
      let e : Edge k := ⟨(i, j), hn⟩
      refine ⟨u + atom e, by rw [degree_add, degree_atom]; omega, ?_⟩
      rw [rootSum_add, rootSum_atom, hu']
      exact sub_add_cancel _ _
  · rintro ⟨u, hu, rfl⟩
    exact (l1_rootSum_le u).trans (Nat.mul_le_mul_left _ hu)

theorem words_iff_sum (base : Fin k) (t : ℕ) (a : Gamma k) :
    a ∈ words base t ↔ ∃ u, degree u ≤ t ∧ rootSum u = a :=
  (mem_words base t a).trans (rootBall_iff_sum t a)

theorem layer_iff_sum (base : Fin k) (K : AddSubgroup (Gamma k)) (t : ℕ) (q : Gamma k ⧸ K) :
    q ∈ layer base K t ↔ ∃ u, degree u ≤ t ∧ qSum K u = q := by
  rw [mem_layer]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨u, hu, rfl⟩ := (rootBall_iff_sum t a).mp ha
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, (rootBall_iff_sum t _).mpr ⟨u, hu, rfl⟩, rfl⟩

theorem qSum_surjective (K : AddSubgroup (Gamma k)) : Function.Surjective (qSum K) := by
  intro q
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective K q
  have ha : a ∈ rootBall k (l1Length a) := by
    change l1Length a ≤ 2 * l1Length a
    omega
  obtain ⟨u, _, rfl⟩ := (rootBall_iff_sum _ _).mp ha
  exact ⟨u, rfl⟩

end CoveringTheory
