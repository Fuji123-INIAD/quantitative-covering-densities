import CoveringTheory.FourKernel
import CoveringTheory.FourParity
import CoveringTheory.FourAverage
import CoveringTheory.RadiusTest

namespace CoveringTheory
open Finset

def fourShape (n : ℕ) := univ.image (fourMarks n)

theorem fourShape_nonempty (n : ℕ) : (fourShape n).Nonempty :=
  univ_nonempty.image _

theorem fourShape_card {n : ℕ} (hn : 1 ≤ n) : (fourShape n).card = 4 := by
  rw [fourShape, card_image_of_injective _ (fourMarks_injective hn)]
  simp

theorem freq_equiv_image {k : ℕ} (base : Fin k) {K : AddSubgroup (Gamma k)}
    {H : Type} [AddCommGroup H] [DecidableEq H] (e : Gamma k ⧸ K ≃+ H) :
    freq base K = density (univ.image (fun i => e (quotientMark K base i))) := by
  classical
  rw [freq, density_equiv e (shape_nonempty base K), shape, marks, image_image, image_image]
  rfl

theorem four_freq (n : ℕ) : freq 0 (fourKer n) = density (fourShape n) := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective (fourMap n) (fourMap_surjective n)
  unfold fourKer
  rw [freq_equiv_image 0 e]
  congr 1
  unfold fourShape
  exact image_congr (fun i _ => fourMap_mark n i)

variable {Q : Type} [AddCommGroup Q] [DecidableEq Q]
  (n : ℕ) (p : ℤ × ℤ →+ Q) (c : Finset Q)

def fourPull (z : Q) (t j : ℤ) := centerBit c (z + p (t,j))

theorem four_forward (z : Q) (t j : ℤ) :
    forwardRes (p ∘ fourMarks n) c (z + p (t,j)) = fourH n (fourPull p c z) t j := by
  simp only [forwardRes, Fin.sum_univ_four, Function.comp_apply, fourH, fourPull,
    add_sub_assoc, ← map_sub]
  simp [fourMarks, Prod.mk_sub_mk]

theorem four_reverse (z : Q) (t j : ℤ) :
    reverseRes (p ∘ fourMarks n) c (z + p (t,j)) = fourG n (fourPull p c z) t j := by
  simp only [reverseRes, Fin.sum_univ_four, Function.comp_apply, fourG, fourPull,
    add_assoc, ← map_add]
  simp [fourMarks, Prod.mk_add_mk]

theorem four_count [Fintype Q] (hn : 1 ≤ n) (hc : QuotCover p (fourShape n) c) :
    (Fintype.card Q : ℤ) ≤ (24*(n:ℤ)+10)*(4*(c.card:ℤ) - Fintype.card Q) := by
  let A := p ∘ fourMarks n
  have hh : ∀ z, 0 ≤ forwardRes A c z := by
    apply forwardRes_nonneg
    intro z
    obtain ⟨s, hs, h⟩ := hc z
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    exact ⟨i,h⟩
  rw [← sum_forwardRes A c]
  refine four_average n (forwardRes A c) (reverseRes A c)
    (fun i => p (↑i-↑n,0)) (fun i => p (↑i-↑n,-1))
    (fun i => p (↑i-2*↑n,-1)) (fun i => p (↑i-2*↑n,-2))
    hh (reverseRes_moment_le A c hh) ?_
  intro z
  simp only [A, four_forward, four_reverse]
  apply four_witness n hn
  intro t j
  unfold fourPull centerBit
  split <;> decide

theorem four_density (hn : 1 ≤ n) :
    1 / (24*(n:ℝ)+10) ≤ 4 * density (fourShape n) - 1 := by
  classical
  rw [le_sub_iff_add_le, mul_comm (4 : ℝ), ← div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
  apply le_csInf (fractions_nonempty (fourShape_nonempty n))
  rintro _ ⟨P, fi, d, hd, rfl⟩
  have h := four_count n (QuotientAddGroup.mk' P) d hn hd
  have hr : (Fintype.card ((ℤ × ℤ) ⧸ P) : ℝ) ≤
      (24*(n:ℝ)+10)*(4*(d.card:ℝ) - Fintype.card ((ℤ × ℤ) ⧸ P)) := by
    exact_mod_cast h
  rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 4) (Nat.cast_pos.mpr Fintype.card_pos),
    add_mul, one_mul, ← le_sub_iff_add_le, div_mul_eq_mul_div, one_mul,
    div_le_iff₀ (by positivity : (0:ℝ) < 24*n+10)]
  linarith only [hr]

theorem four_radius (hn : 1 ≤ n) {ε : ℝ} (he : 0 < ε)
    (hlt : ε < 1 / (24*(n:ℝ)+10)) : fourLength n ≤ radius 4 1 ε := by
  apply radius_test (K := fourKer n) (J := ⊥) (by decide) he
    ⟨fourKer_saturated n, fourKer_avoiding hn, (fourKer_rank n).le⟩ saturated_bot (freq_bot 4)
  · intro a ha hne
    exact fourLength_le n ha hne
  · rw [four_freq]
    norm_num
    exact hlt.trans_le (four_density n hn)

end CoveringTheory
