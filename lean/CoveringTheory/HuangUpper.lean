import CoveringTheory.Transport
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Explicit periodic upper covers for the e = 1 instance of Huang's formula.
The centre sets are first checked on natural representatives, allowing one
wrap around the period, then mapped into the cyclic quotient of ℤ. -/
namespace CoveringTheory
open Finset

variable {k n M : ℕ}

def huangCentres (k n : ℕ) : Finset ℕ :=
  ((range n).image (fun i => k*i)) ∪ ((range n).image (fun i => k*n+1+k*i))

theorem huangCentres_card (k n : ℕ) : (huangCentres k n).card ≤ 2*n := by
  rw [huangCentres, two_mul]
  exact (card_union_le _ _).trans (add_le_add
    (card_image_le.trans_eq (card_range n)) (card_image_le.trans_eq (card_range n)))

theorem huang_period_cover (hk : 3 ≤ k) (hn : 1 ≤ n) (y : ℕ) (hy : y < 2*(k*n)-k+2) :
    ∃ c ∈ huangCentres k n, ∃ s : ℕ, (s < k-1 ∨ s = k*n) ∧
      (y = c+s ∨ y+(2*(k*n)-k+2) = c+s) := by
  have hk0 : 0 < k := by omega
  have hkn : k ≤ k*n := Nat.le_mul_of_pos_right k hn
  have first (i : ℕ) (hi : i < n) : k*i ∈ huangCentres k n :=
    mem_union_left _ (mem_image_of_mem _ (mem_range.mpr hi))
  have second (i : ℕ) (hi : i < n) : k*n+1+k*i ∈ huangCentres k n :=
    mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi))
  rcases lt_trichotomy y (k*n) with h|h|h
  · have hi : y / k < n := (Nat.div_lt_iff_lt_mul hk0).mpr (by rwa [Nat.mul_comm])
    have hm := Nat.mod_lt y hk0
    have hd := Nat.div_add_mod y k
    by_cases hr : y % k < k-1
    · exact ⟨_,first _ hi, y % k, Or.inl hr, Or.inl hd.symm⟩
    · exact ⟨_,second _ hi, k*n, Or.inr rfl, Or.inr (by omega)⟩
  · exact ⟨_,first 0 hn, k*n, Or.inr rfl, Or.inl (by simp [h])⟩
  · let z := y - (k*n+1)
    have hz : z + (k*n+1) = y := Nat.sub_add_cancel h
    have hi : z / k < n := (Nat.div_lt_iff_lt_mul hk0).mpr (by rw [Nat.mul_comm]; omega)
    have hm := Nat.mod_lt z hk0
    have hd := Nat.div_add_mod z k
    by_cases hr : z % k < k-1
    · exact ⟨_,second _ hi, z % k, Or.inl hr, Or.inl (by omega)⟩
    have hi' : z / k + 1 < n := by
      by_contra! hn'
      have eq : n = z / k + 1 := by omega
      have he : k*n = k*(z/k)+k := by rw [eq, Nat.mul_succ]
      omega
    exact ⟨_,first _ hi', k*n, Or.inr rfl, Or.inl (by rw [Nat.mul_succ]; omega)⟩

theorem huang_cover_upper (hm : 0 < M) (C : Finset ℕ)
    (hc : ∀ y : ℕ, y < M → ∃ c ∈ C, ∃ s : ℕ, (s < k-1 ∨ s = k*n) ∧
      (y = c+s ∨ y+M = c+s)) :
    density (((range (k-1)).image (fun i : ℕ => (i : ℤ))) ∪ {(k : ℤ)*n}) ≤
      (C.card : ℝ) / M := by
  letI : NeZero M := ⟨hm.ne'⟩
  let B := C.image (fun a : ℕ => (a : ZMod M))
  let p := Int.castAddHom (ZMod M)
  have hp : Function.Surjective p := ZMod.intCast_surjective
  have h : QuotCover p (((range (k-1)).image (fun i : ℕ => (i : ℤ))) ∪ {(k : ℤ)*n}) B := by
    intro q
    obtain ⟨c,hc',s,hs,he⟩ := hc q.val q.val_lt
    refine ⟨(s : ℤ), ?_, mem_image.mpr ⟨c,hc',?_⟩⟩
    · rcases hs with hs|rfl
      · exact mem_union_left _ (mem_image_of_mem _ (mem_range.mpr hs))
      · exact mem_union_right _ (mem_singleton.mpr (Nat.cast_mul _ _))
    · symm
      rw [sub_eq_iff_eq_add]
      change q = (c : ZMod M) + ((s : ℤ) : ZMod M)
      rw [Int.cast_natCast, ← Nat.cast_add]
      rcases he with he|he
      · rw [← he, ZMod.natCast_zmod_val]
      · rw [← he, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  have hu := csInf_le (fractions_bdd _) (fraction_of_surjective hp h)
  rw [ZMod.card] at hu
  exact hu.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr card_image_le) (Nat.cast_nonneg _))

theorem huang_long_upper (hk : 3 ≤ k) (hn : 1 ≤ n) :
    density (((range (k-1)).image (fun i : ℕ => (i : ℤ))) ∪ {(k : ℤ)*n}) ≤
      2*(n : ℝ) / (2*(k : ℝ)*n-k+2) := by
  have hkn : k ≤ k*n := Nat.le_mul_of_pos_right k hn
  have hm : 0 < 2*(k*n)-k+2 := by omega
  refine (huang_cover_upper hm _ (huang_period_cover hk hn)).trans ?_
  have hd : ((2*(k*n)-k+2 : ℕ) : ℝ) = 2*(k : ℝ)*n-k+2 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : k ≤ 2*(k*n))]
    simp [mul_assoc]
  rw [← hd]
  exact div_le_div_of_nonneg_right (by exact_mod_cast huangCentres_card k n) (Nat.cast_nonneg _)

theorem huang_short_upper (hk : 3 ≤ k) (n : ℕ) :
    density (((range (k-1)).image (fun i : ℕ => (i : ℤ))) ∪ {(k : ℤ)*n}) ≤
      1 / ((k : ℝ)-1) := by
  have hm : 0 < k-1 := by omega
  refine le_trans (huang_cover_upper hm {0} ?_) ?_
  · intro y hy
    exact ⟨0, mem_singleton_self _, y, Or.inl hy, Or.inl (zero_add _).symm⟩
  · rw [card_singleton, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]

theorem huang_upper (hk : 3 ≤ k) (hn : 1 ≤ n) :
    density (((range (k-1)).image (fun i : ℕ => (i : ℤ))) ∪ {(k : ℤ)*n}) ≤
      min (((n : ℝ)+1) / ((k : ℝ)*n+1))
        (min (2*(n : ℝ) / (2*(k : ℝ)*n-k+2)) (1 / ((k : ℝ)-1))) := by
  have hu := huang_long_upper hk hn
  refine le_min (hu.trans ?_) (le_min hu (huang_short_upper hk n))
  have hk' : 3 ≤ (k : ℝ) := by exact_mod_cast hk
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hkn : (k : ℝ) ≤ k*n := le_mul_of_one_le_right (by positivity) hn'
  rw [div_le_div_iff₀ (by linarith : 0 < 2*(k : ℝ)*n-k+2) (by positivity)]
  linarith

end CoveringTheory
