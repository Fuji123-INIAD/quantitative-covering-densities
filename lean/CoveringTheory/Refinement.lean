import CoveringTheory.Transport

/-! REV3 §§1,3. Refining a period preserves each centre fraction exactly.
Count translates of the full inverse image under a finite surjection. -/

namespace CoveringTheory
open Finset

variable {H Q : Type*} [AddCommGroup H] [AddCommGroup Q] [Fintype H] [Fintype Q]

theorem pullback_count {p : H →+ Q} (hp : Function.Surjective p)
    {b : Finset H} {c : Finset Q} (hb : ∀ x, x ∈ b ↔ p x ∈ c) :
    b.card * Fintype.card Q = c.card * Fintype.card H := by
  classical
  have each (q : Q) : (hits univ p c q).card = b.card := by
    obtain ⟨a,rfl⟩ := hp q
    unfold hits
    rw [card_filter]
    calc
      _ = ∑ x : H, if a + x ∈ b then 1 else 0 := by simp only [hb, map_add]
      _ = ∑ x : H, if x ∈ b then 1 else 0 :=
        Equiv.sum_comp (Equiv.addLeft a) (fun x => if x ∈ b then (1 : ℕ) else 0)
      _ = b.card := by rw [← card_filter]; simp
  have h := sum_hits univ p c
  simp only [each, sum_const, card_univ, smul_eq_mul] at h
  exact (Nat.mul_comm _ _).trans (h.trans (Nat.mul_comm _ _))

theorem pullback_fraction {p : H →+ Q} (hp : Function.Surjective p)
    {b : Finset H} {c : Finset Q} (hb : ∀ x, x ∈ b ↔ p x ∈ c) :
    (b.card : ℝ) / Fintype.card H = (c.card : ℝ) / Fintype.card Q := by
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mpr
  exact_mod_cast pullback_count hp hb

variable {G : Type*} [AddCommGroup G] {P R : AddSubgroup G}
  [Fintype (G ⧸ P)] [Fintype (G ⧸ R)]

theorem refine_centres (h : R ≤ P) (c : Finset (G ⧸ P)) :
    ∃ b : Finset (G ⧸ R),
      (∀ x, QuotientAddGroup.mk' R x ∈ b ↔ QuotientAddGroup.mk' P x ∈ c) ∧
      (b.card : ℝ) / Fintype.card (G ⧸ R) = (c.card : ℝ) / Fintype.card (G ⧸ P) := by
  classical
  have hk : R ≤ (QuotientAddGroup.mk' P).ker := by rw [QuotientAddGroup.ker_mk']; exact h
  let p := QuotientAddGroup.lift R (QuotientAddGroup.mk' P) hk
  have hp : Function.Surjective p :=
    QuotientAddGroup.lift_surjective_of_surjective R _ (QuotientAddGroup.mk'_surjective P) hk
  let b : Finset (G ⧸ R) := univ.filter (fun x => p x ∈ c)
  have hb (x : G ⧸ R) : x ∈ b ↔ p x ∈ c := by simp [b]
  exact ⟨b, fun x => hb (QuotientAddGroup.mk' R x), pullback_fraction hp hb⟩

theorem refine_period {S : Finset G} {c : Finset (G ⧸ P)}
    (h : R ≤ P) (hc : QuotCover (QuotientAddGroup.mk' P) S c) :
    ∃ b : Finset (G ⧸ R), QuotCover (QuotientAddGroup.mk' R) S b ∧
      (∀ x, QuotientAddGroup.mk' R x ∈ b ↔ QuotientAddGroup.mk' P x ∈ c) ∧
      (b.card : ℝ) / Fintype.card (G ⧸ R) = (c.card : ℝ) / Fintype.card (G ⧸ P) := by
  obtain ⟨b,hb,he⟩ := refine_centres h c
  refine ⟨b, ?_, hb, he⟩
  apply (pullback_iff (QuotientAddGroup.mk'_surjective R)).mpr
  intro x
  obtain ⟨s,hs,hx⟩ := (pullback_iff (QuotientAddGroup.mk'_surjective P)).mp hc x
  exact ⟨s,hs,(hb _).mpr hx⟩

end CoveringTheory
