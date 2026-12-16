import CoveringTheory.TwoDensity
import CoveringTheory.TilingCompact

/-! REV3 Example 5.6. Both comparisons matter. The excess is strictly larger
than the tolerance and a generator exactly on the radius is included. -/
namespace CoveringTheory
open Filter Topology

theorem two_line : Tiles ({0,1} : Finset ℤ) {z : ℤ | Even z} := by
  intro x
  refine ⟨x % 2, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_setOf_eq, Int.even_iff]
    omega
  · intro y h
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_setOf_eq, Int.even_iff] at h
    omega

theorem two_difference_order (m : ℕ) (base : Fin 2) :
    addOrderOf (quotientMark (twoKer m) base 1 - quotientMark (twoKer m) base 0) = m := by
  change addOrderOf (QuotientAddGroup.mk' (twoKer m) (mark base 1) -
    QuotientAddGroup.mk' (twoKer m) (mark base 0)) = _
  rw [← map_sub, mark_sub_mark]
  exact two_order m

variable {B ε : ℝ}

theorem two_good_iff (he : 0 ≤ ε) :
    B ∈ goodIntRadii 2 1 ε ↔ 0 ≤ B ∧
      ∀ m : ℕ, 3 ≤ m → Odd m → ε < 1 / (m : ℝ) → Real.sqrt 2 * m ≤ B := by
  constructor
  · rintro ⟨hB,h⟩
    refine ⟨hB,?_⟩
    intro m hm ho ht
    letI : NeZero m := ⟨by omega⟩
    have hu := h (twoKer m) ((two_family m).mpr (by omega))
    by_contra! hlt
    rw [two_trunc_short hlt, freq_bot 2, two_odd m ho] at hu
    norm_num at hu
    rw [one_div] at ht
    exact not_le.mpr ht hu
  · rintro ⟨hB,h⟩
    refine ⟨hB,?_⟩
    intro K hK
    rcases two_cases hK.1 with rfl | ⟨m,hm,rfl⟩
    · rw [le_bot_iff.mp (intTrunc_le B ⊥), freq_bot 2]
      norm_num
      linarith
    letI : NeZero m := ⟨by omega⟩
    rcases le_or_gt (Real.sqrt 2 * m) B with hle | hlt
    · rw [two_trunc_closed hle]
      rw [two_freq]
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    rw [two_trunc_short hlt, freq_bot 2]
    rcases Nat.even_or_odd m with hev | ho
    · rw [two_even m hev]
      norm_num
      linarith
    · have hm' : 3 ≤ m := by have := Nat.odd_iff.mp ho; omega
      have ht : 1 / (m : ℝ) ≤ ε := le_of_not_gt fun h' => not_le.mpr hlt (h m hm' ho h')
      rw [two_odd m ho]
      simpa using ht

theorem two_large (he : 1/3 ≤ ε) : intRadius 2 1 ε = 0 := by
  have hp : 0 < ε := by linarith
  apply le_antisymm _ (intRadius_bounds 2 1 ε (by decide) hp).1
  apply csInf_le (goodIntRadii_bdd 2 1 ε)
  refine (two_good_iff hp.le).mpr ⟨le_rfl,?_⟩
  intro m hm _ ht
  have hm' : 3 ≤ (m : ℝ) := by exact_mod_cast hm
  exact (not_le.mpr ht ((one_div_le_one_div_of_le (by norm_num) hm').trans he)).elim

def twoOffenders (ε : ℝ) : Set ℕ :=
  {m | 3 ≤ m ∧ Odd m ∧ (m : ℝ) < 1 / ε}

theorem two_strict (he : 0 < ε) {m : ℕ} (hm : 3 ≤ m) :
    ε < 1 / (m : ℝ) ↔ (m : ℝ) < 1 / ε := by
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [one_div, one_div, lt_inv_comm₀ he hp]

theorem two_max (he : 0 < ε) (hs : ε < 1/3) :
    IsGreatest (twoOffenders ε) (sSup (twoOffenders ε)) := by
  have hn : (twoOffenders ε).Nonempty :=
    ⟨3, le_rfl, by decide, (two_strict he le_rfl).mp (by norm_num; exact hs)⟩
  have hb : BddAbove (twoOffenders ε) := by
    refine ⟨⌈1 / ε⌉₊, ?_⟩
    intro m hm
    exact Nat.cast_le.mp (hm.2.2.le.trans (Nat.le_ceil _))
  exact ⟨Nat.sSup_mem hn hb, fun _ h => le_csSup hb h⟩

theorem two_good_small (he : 0 < ε) (hs : ε < 1/3) :
    B ∈ goodIntRadii 2 1 ε ↔ Real.sqrt 2 * ((sSup (twoOffenders ε) : ℕ) : ℝ) ≤ B := by
  have h := two_max he hs
  rw [two_good_iff he.le]
  constructor
  · exact fun hb => hb.2 _ h.1.1 h.1.2.1 ((two_strict he h.1.1).mpr h.1.2.2)
  · intro hb
    refine ⟨le_trans (by positivity) hb,?_⟩
    intro m hm ho ht
    have hm' := h.2 (show m ∈ twoOffenders ε from ⟨hm,ho,(two_strict he hm).mp ht⟩)
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm') (Real.sqrt_nonneg _)).trans hb

theorem two_small (he : 0 < ε) (hs : ε < 1/3) :
    intRadius 2 1 ε = Real.sqrt 2 * ((sSup (twoOffenders ε) : ℕ) : ℝ) := by
  exact le_antisymm (csInf_le (goodIntRadii_bdd _ _ _) ((two_good_small he hs).mpr le_rfl))
    (intRadius_lower 2 1 ε (by decide) he fun _ h => (two_good_small he hs).mp h)

theorem two_small_int (he : 0 < ε) (hs : ε < 1/3) :
    ∃ l : ℤ, IsGreatest {z : ℤ | 3 ≤ z ∧ Odd z ∧ (z : ℝ) < 1/ε} l ∧
      intRadius 2 1 ε = Real.sqrt 2 * l := by
  let m := sSup (twoOffenders ε)
  obtain ⟨⟨hm,ho,ht⟩,hmax⟩ := two_max he hs
  refine ⟨(m : ℤ), ⟨⟨by exact_mod_cast hm, ?_, ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨a,ha⟩ := ho
    exact ⟨(a : ℤ), by exact_mod_cast ha⟩
  · rwa [Int.cast_natCast]
  · rintro z ⟨hz,⟨a,ha⟩,ht'⟩
    have h : z.toNat ∈ twoOffenders ε := by
      refine ⟨by omega, ⟨a.toNat, by omega⟩, ?_⟩
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      exact ht'
    have : z.toNat ≤ m := hmax h
    omega
  · rw [Int.cast_natCast]
    exact two_small he hs

theorem two_gap (he : 0 < ε) (hs : ε < 1/3) :
    1 / ε ≤ ((sSup (twoOffenders ε) : ℕ) : ℝ) + 2 := by
  let m := sSup (twoOffenders ε)
  obtain ⟨⟨hm,ho,_⟩,hmax⟩ := two_max he hs
  by_contra! h
  have h' : m + 2 ∈ twoOffenders ε := by
    refine ⟨by unfold m; omega, ?_, by push_cast; exact h⟩
    rw [Nat.odd_iff] at ho ⊢
    unfold m
    omega
  exact (not_le.mpr (Nat.lt_add_of_pos_right (by decide : 0 < 2))) (hmax h')

theorem two_limit :
    Tendsto (fun ε => ε * intRadius 2 1 ε) (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 2)) := by
  have ha : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1/3 :=
    Eventually.and (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin)
      ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/3)).filter_mono nhdsWithin_le_nhds)
  have hl : Tendsto (fun ε : ℝ => Real.sqrt 2 * (1 - ε * 2)) (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
    have hc : Continuous (fun ε : ℝ => Real.sqrt 2 * (1 - ε * 2)) :=
      continuous_const.mul (continuous_const.sub (continuous_id.mul continuous_const))
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [ha] with ε h
    rw [two_small h.1 h.2, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have hg := mul_le_mul_of_nonneg_left (two_gap h.1 h.2) h.1.le
    rw [one_div, mul_inv_cancel₀ h.1.ne'] at hg
    linarith
  · filter_upwards [ha] with ε h
    rw [two_small h.1 h.2, mul_left_comm]
    apply mul_le_of_le_one_right (Real.sqrt_nonneg _)
    rw [mul_comm]
    exact ((lt_div_iff₀ h.1).mp (two_max h.1 h.2).1.2.2).le

theorem two_zero_error : goodIntRadii 2 1 0 = ∅ := by
  ext B
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hb
  obtain ⟨n,hn⟩ := exists_nat_gt (B / Real.sqrt 2)
  have ho : Odd (2*n+3) := ⟨n+1,by omega⟩
  have h := ((two_good_iff le_rfl).mp hb).2 (2*n+3) (by omega) ho (by positivity)
  rw [div_lt_iff₀ (by positivity : 0 < Real.sqrt 2)] at hn
  push_cast at h
  nlinarith [Real.sqrt_nonneg 2, mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg 2)]

end CoveringTheory
