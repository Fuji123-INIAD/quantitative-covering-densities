import CoveringTheory.RadiusTest

namespace CoveringTheory
open Finset

def HGap (B : ℤ → ℕ) (k n : ℕ) : Prop :=
  (∀ i : ℤ, ∃ j : ℤ, j < i ∧ 0 < B j) ∧
  (∀ i : ℤ, 0 < B i → 0 < B (i + (B i:ℤ)) ∧
    ∀ j : ℤ, i < j → j < i + (B i:ℤ) → B j = 0) ∧
  (∀ i : ℤ, k ≤ B i → ∀ j : ℕ, j ≤ B i - k →
    0 < B (i - ((k:ℤ)*n-k+1) + j))

variable {k n : ℕ} {Q : Type*} [AddCommGroup Q] (p : ℤ →+ Q)

theorem hgap_count [Fintype Q] (hp : Function.Surjective p)
    {b : Q → ℕ} (hk : 4 ≤ k) (h : HGap (fun i => b (p i)) k n) :
    (∑ x, (b x - k)) ≤ ∑ x, (if b x = 1 then 1 else 0) := by
  classical
  let R := (k:ℤ)*n-k+1
  have hsep (x : Q) (hx : 0 < b x) (z : ℤ) (hz : 0 < z) (hz' : z < b x) :
      b (x + p z) = 0 := by
    obtain ⟨i,rfl⟩ := hp x
    rw [← map_add]
    exact (h.2.1 i hx).2 _ (by omega) (by dsimp only; omega)
  have hforce (x : Q) (hx : k ≤ b x) (j : ℕ) (hj : j ≤ b x - k) :
      0 < b (x + p j - p R) := by
    obtain ⟨i,rfl⟩ := hp x
    rw [← map_add, ← map_sub, add_sub_right_comm]
    exact h.2.2 i hx j hj
  have hone (x : Q) (j : ℕ) (hj : j < b x - k) : b (x + p j - p R) = 1 := by
    have h₁ := hforce x (by omega) j hj.le
    have h₂ := hforce x (by omega) (j+1) hj
    rw [Nat.cast_succ, map_add, ← add_assoc, add_sub_right_comm] at h₂
    by_contra hn
    exact h₂.ne' (hsep _ h₁ 1 (by decide) (by omega))
  have hnot (x y : Q) (i j : ℕ) (hi : i < b x - k) (hj : j < b y - k)
      (he : x + p i = y + p j) : ¬ i < j := by
    intro hij
    have hx : x = y + p ((j:ℤ)-i) := by
      rw [map_sub, ← add_sub_assoc, ← he, add_sub_cancel_right]
    have hz := hsep y (by omega) ((j:ℤ)-i) (by omega) (by omega)
    rw [← hx] at hz
    omega
  let A := univ.sigma (fun x : Q => range (b x - k))
  have hb : A.card ≤ (univ.filter (fun x : Q => b x = 1)).card := by
    apply card_le_card_of_injOn (fun u => u.1 + p u.2 - p R)
    · rintro ⟨x,i⟩ hi
      exact mem_filter.mpr ⟨mem_univ _, hone x i (mem_range.mp (mem_sigma.mp hi).2)⟩
    · rintro ⟨x,i⟩ hi ⟨y,j⟩ hj he
      have hi' : i < b x - k := mem_range.mp (mem_sigma.mp hi).2
      have hj' : j < b y - k := mem_range.mp (mem_sigma.mp hj).2
      have he' : x + p i = y + p j := sub_left_inj.mp he
      have hij := le_antisymm (le_of_not_gt (hnot y x j i hj' hi' he'.symm))
        (le_of_not_gt (hnot x y i j hi' hj' he'))
      subst j
      have hxy := add_right_cancel he'
      subst y
      rfl
  simpa only [A,card_sigma,card_range,card_filter] using hb

theorem hgap_exists (hk : 4 ≤ k) (hn : 1 ≤ n) [Fintype Q] (p : ℤ →+ Q)
    (hp : Function.Surjective p) (C : Finset Q)
    (hc : QuotCover p (((range (k-1)).image (fun i : ℕ => (i:ℤ))) ∪ {(k:ℤ)*n}) C) :
    ∃ b : Q → ℕ, (∀ x, 0 < b x ↔ x ∈ C) ∧ HGap (fun i => b (p i)) k n ∧
      (∑ x, (b x - k)) ≤ ∑ x, (if b x = 1 then 1 else 0) := by
  classical
  let L := (k:ℤ)*n
  have hL : (k:ℤ) ≤ L := by unfold L; exact_mod_cast Nat.le_mul_of_pos_right k hn
  have hbds (s : ℤ) (hs : s ∈ ((range (k-1)).image (fun i : ℕ => (i:ℤ))) ∪ {L}) :
      0 ≤ s ∧ s ≤ L := by
    rcases mem_union.mp hs with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have := mem_range.mp hi
      omega
    · rw [mem_singleton.mp h]
      omega
  have hnext (x : Q) : ∃ d : ℕ, 0 < d ∧ x + p d ∈ C := by
    obtain ⟨s,hs,hx⟩ := hc (x + p (L+1))
    have hs' := hbds s hs
    refine ⟨(L+1-s).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg (by omega), map_sub, ← add_sub_assoc]
    exact hx
  let b : Q → ℕ := fun x => if x ∈ C then Nat.find (hnext x) else 0
  have hb (x : Q) : 0 < b x ↔ x ∈ C := by
    unfold b
    split
    · exact iff_of_true (Nat.find_spec (hnext x)).1 ‹_›
    · exact iff_of_false (lt_irrefl _) ‹_›
  have hstep (i : ℤ) (hi : 0 < b (p i)) :
      0 < b (p (i + (b (p i):ℤ))) ∧
      ∀ j : ℤ, i < j → j < i + (b (p i):ℤ) → b (p j) = 0 := by
    have hine : b (p i) = Nat.find (hnext (p i)) := if_pos ((hb _).mp hi)
    rw [hine]
    constructor
    · rw [hb,map_add]
      exact (Nat.find_spec (hnext (p i))).2
    · intro j hj hj'
      apply Nat.eq_zero_of_not_pos
      intro hj0
      have hmem : p j ∈ C := (hb _).mp hj0
      apply Nat.find_min (hnext (p i)) (m := (j-i).toNat) (by omega)
      refine ⟨by omega, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), ← map_add, add_sub_cancel]
      exact hmem
  have hgap : HGap (fun i => b (p i)) k n := by
    refine ⟨?_,hstep,?_⟩
    · intro i
      obtain ⟨s,hs,hc'⟩ := hc (p (i-1))
      have := hbds s hs
      exact ⟨i-1-s,by omega,(hb _).mpr (by rw [map_sub]; exact hc')⟩
    · intro i hi j hj
      dsimp only at hi hj ⊢
      obtain ⟨s,hs,hc'⟩ := hc (p (i + k - 1 + j))
      rw [← map_sub] at hc'
      rcases mem_union.mp hs with h|h
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        have := mem_range.mp hv
        have hz := (hstep i (by omega)).2 (i + k - 1 + j - v) (by omega) (by omega)
        exact False.elim (((hb _).mpr hc').ne' hz)
      · rw [mem_singleton.mp h] at hc'
        apply (hb _).mpr
        rw [show i - ((k:ℤ)*n-k+1) + j = i + k - 1 + j - (k:ℤ)*n by omega]
        exact hc'
  exact ⟨b,hb,hgap,hgap_count p hp hk hgap⟩

end CoveringTheory
