import CoveringTheory.MenuSpec
import CoveringTheory.IntegerRows

namespace CoveringTheory
variable {k : ℕ} {b : Fin k} {x : Bool} {j : ℕ} {α : ℚ} {M : Finset (RowTests k)}
attribute [local instance] presentLe presentMem

def readMenu (x : Bool) (M : Finset (RowTests k)) (P : RowTests k) : Bool :=
  decide (∃ S ∈ M, presented x S ≤ presented x P)

theorem readMenu_ok (hm : ExactMenu b x j α M) : PredicateLaw b x j α (readMenu x M) := by
  intro S hs
  rw [readMenu,decide_eq_true_eq,hm.2.2 _ hs]

def IntPredicate (b : Fin k) (x : Bool) (j : ℕ) (α : ℚ) (f : RowTests k → Bool) : Prop :=
  ∀ S, presented false S ∈ ambientFamily k x j →
    (f S = true ↔ (α : ℝ) ≤ freq b (presented false S))

def readInteger (M : Finset (RowTests k)) (P : RowTests k) : Bool :=
  decide (∃ S ∈ M, ∀ a ∈ S, a ∈ presented false P)

theorem menu_to_integer (hm : ExactMenu b x j α M) :
    IntPredicate b x j α (readInteger M) := by
  intro S hs
  rw [readInteger,decide_eq_true_eq,hm.2.2 _ hs]
  simp only [presented_le (ambient_iff.mp hs).1]

theorem integer_to_predicate {f : RowTests k → Bool} (hf : IntPredicate b x j α f) :
    PredicateLaw b x j α (f ∘ integerRows b x) := by
  intro S hs
  rw [Function.comp_apply,hf _ (by rw [integerRows_eq]; exact hs),integerRows_eq]

def IntMenu (b : Fin k) (x : Bool) (j : ℕ) (α : ℚ) (N : Finset (RowTests k)) : Prop :=
  (∀ S ∈ N, presented false S ∈ ambientFamily k x j) ∧
  IsAntichain (· ≤ ·) (presented false '' (N : Set (RowTests k))) ∧
  ∀ K ∈ ambientFamily k x j, (α : ℝ) ≤ freq b K ↔ ∃ S ∈ N, presented false S ≤ K

theorem menu_integer_image (hm : ExactMenu b x j α M) :
    IntMenu b x j α (M.image (integerRows b x)) := by
  have he : presented false '' (↑(M.image (integerRows b x)) : Set (RowTests k)) =
      presented x '' (M : Set (RowTests k)) := by
    rw [Finset.coe_image,Set.image_image]
    simp only [integerRows_eq]
  refine ⟨?_,he.symm ▸ hm.2.1,?_⟩
  · intro S hs
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hs
    rw [integerRows_eq]
    exact hm.1 _ hP
  · intro K hK
    rw [hm.2.2 _ hK]
    simp only [Finset.exists_mem_image,integerRows_eq]

theorem menu_presented_image (hm : IntMenu b x j α M) : ExactMenu b x j α M := by
  have h (S) (hs : S ∈ M) : presented x S = presented false S :=
    le_antisymm ((presented_le (ambient_iff.mp (hm.1 S hs)).1).mpr
      (fun _ ha => presented_subset false S ha))
      ((presented_le (x := false) (fun h => by cases h)).mpr
        (fun _ ha => presented_subset x S ha))
  refine ⟨fun S hs => h S hs ▸ hm.1 S hs,?_,?_⟩
  · rw [Set.image_congr (show Set.EqOn (presented x) (presented false) (M : Set (RowTests k)) from
      fun S hs => h S hs)]
    exact hm.2.1
  · intro K hK
    rw [hm.2.2 _ hK]
    exact exists_congr fun S => and_congr_right fun hs => by rw [h S hs]

end CoveringTheory
