import CoveringTheory.HBlockEnergy
import CoveringTheory.HBlockAverage
import CoveringTheory.HuangUpper

/-! In the average over a finite quotient, every excess unit is charged to
a distinct gap of length one. Nonnegative total energy therefore gives the
claimed lower bound on the number of centres. -/
namespace CoveringTheory
open Finset

variable {k n : ℕ}

theorem h_energy_bound {Q : Type*} [Fintype Q] (C : Finset Q) (b : Q → ℕ)
    (hb : ∀ x, 0 < b x ↔ x ∈ C)
    (he : (∑ x, (b x - k)) ≤ ∑ x, (if b x = 1 then 1 else 0))
    {σ w : ℝ} (hw : 0 ≤ w) :
    (∑ x, hEnergy k σ w (b x)) ≤ (C.card : ℝ) - Fintype.card Q * σ := by
  classical
  have hs : (∑ x, (hStart (b x) : ℝ)) = C.card := by
    simp [hStart, hb, sum_boole]
  have hd : (∑ x, (hExtra k (b x) : ℝ)) ≤ ∑ x, (hOne (b x) : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr he
    simpa only [hExtra, hOne, Nat.cast_sum, Int.cast_natCast, apply_ite (Nat.cast : ℕ → ℝ),
      apply_ite (Int.cast : ℤ → ℝ), Nat.cast_one, Nat.cast_zero, Int.cast_one, Int.cast_zero] using h
  simp only [hEnergy, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, hs]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr hd)]

theorem h_rate_min (hk : 4 ≤ k) (hn : 1 ≤ n) :
    HRate k n (min (((n : ℝ)+1) / ((k : ℝ)*n+1))
        (min (2*(n : ℝ) / (2*(k : ℝ)*n-k+2)) (1 / ((k : ℝ)-1))))
      (((k : ℝ)-2) / (2*(k-1))) := by
  have hk' : 4 ≤ (k : ℝ) := by exact_mod_cast hk
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hkn : (k : ℝ) ≤ k*n := le_mul_of_one_le_right (by positivity) hn'
  have hd : 0 < 2*(k : ℝ)*n-k+2 := by linarith
  have he : 0 < (k : ℝ)-1 := by linarith
  exact ⟨hk', hn', le_min (by positivity) (le_min (by positivity) (by positivity)),
    (min_le_right _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _), rfl⟩

theorem huang_lower_of_clusters
    (hc : ∀ B : ℤ → ℕ, HGap B k n → ∀ σ w : ℝ, HRate k n σ w →
      ∀ v : ℤ, 0 < B v → ∃ u : ℤ, u < v ∧ 0 < B u ∧
        0 ≤ ∑ i ∈ Ico u v, hEnergy k σ w (B i))
    (hk : 4 ≤ k) (hn : 1 ≤ n) :
    min (((n : ℝ)+1) / ((k : ℝ)*n+1))
        (min (2*(n : ℝ) / (2*(k : ℝ)*n-k+2)) (1 / ((k : ℝ)-1))) ≤
      density (((range (k-1)).image (fun i : ℕ => (i : ℤ))) ∪ {(k : ℤ)*n}) := by
  have hr := h_rate_min hk hn
  refine le_csInf (fractions_nonempty ⟨_,mem_union_right _ (mem_singleton_self _)⟩) ?_
  rintro _ ⟨P,fi,C,hC,rfl⟩
  let p := QuotientAddGroup.mk' P
  have hp := QuotientAddGroup.mk'_surjective P
  obtain ⟨b,hb,hg,he⟩ := hgap_exists hk hn p hp C hC
  have hb' : ∃ x, 0 < b x := by
    obtain ⟨i,_,hi⟩ := hg.1 0
    exact ⟨p i,hi⟩
  have hlow := hblock_average p hp b (fun x => hEnergy k _ _ (b x)) hb' (hc _ hg _ _ hr)
  rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), mul_comm]
  exact sub_nonneg.mp (hlow.trans (h_energy_bound C b hb he (h_single_rate hr).1))

end CoveringTheory
