import CoveringTheory.TripleArithmetic

/-! REV3 Corollary 5.4. Largest admissible integer in the strict
congruence class and the limiting size of its extremal row. -/
namespace CoveringTheory
open Filter Topology

variable {ε : ℝ} {L M : ℕ}

theorem ceilDiv3_eq (d : ℕ) : ceilDiv3 d = ⌈(d : ℝ) / 3⌉₊ := by
  apply le_antisymm
  · have h := (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).mp (Nat.le_ceil ((d:ℝ)/3))
    have hn : d ≤ ⌈(d : ℝ) / 3⌉₊ * 3 := by exact_mod_cast h
    unfold ceilDiv3
    omega
  · apply Nat.ceil_le.mpr
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
    exact_mod_cast (show d ≤ ceilDiv3 d * 3 by unfold ceilDiv3; omega)

theorem triple_no (he : 1/5 ≤ ε) : tripleOffenders ε = ∅ := by
  ext n
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hn
  have hn' : 5 ≤ (n:ℝ) := by exact_mod_cast hn.1
  have hp : 0 < ε := by linarith
  have h := hn.2.2
  rw [one_div, lt_inv_comm₀ (by linarith) hp, ← one_div] at h
  exact (not_le.mpr h) ((one_div_le_one_div_of_le (by norm_num) hn').trans he)

theorem triple_max (he : 0 < ε) (hs : ε < 1/5) :
    IsGreatest (tripleOffenders ε) (sSup (tripleOffenders ε)) := by
  have hn : (tripleOffenders ε).Nonempty := by
    refine ⟨5,le_rfl,by decide,?_⟩
    rw [one_div, lt_inv_comm₀ (by norm_num) he, ← one_div]
    norm_num
    exact hs
  have hb : BddAbove (tripleOffenders ε) := by
    refine ⟨⌈1 / ε⌉₊, ?_⟩
    intro m hm
    exact Nat.cast_le.mp (hm.2.2.le.trans (Nat.le_ceil _))
  exact ⟨Nat.sSup_mem hn hb, fun _ h => le_csSup hb h⟩

theorem triple_max_int (he : 0 < ε) (hs : ε < 1/5) :
    IsGreatest {z : ℤ | 5 ≤ z ∧ z % 3 = 2 ∧ (z : ℝ) < 1/ε}
      ((sSup (tripleOffenders ε) : ℕ) : ℤ) := by
  obtain ⟨⟨hm,hr,ht⟩,hmax⟩ := triple_max he hs
  refine ⟨⟨by omega, by omega, by rwa [Int.cast_natCast]⟩,?_⟩
  rintro z ⟨hz,hz',ht'⟩
  have h : z.toNat ∈ tripleOffenders ε := by
    refine ⟨by omega,by omega,?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    exact ht'
  have := hmax h
  omega

theorem triple_gap (he : 0 < ε) (hs : ε < 1/5) :
    1 / ε ≤ ((sSup (tripleOffenders ε) : ℕ) : ℝ) + 3 := by
  let m := sSup (tripleOffenders ε)
  obtain ⟨⟨hm,hr,_⟩,hmax⟩ := triple_max he hs
  by_contra! h
  have h' : m + 3 ∈ tripleOffenders ε := by
    refine ⟨by unfold m; omega, by unfold m; omega, by push_cast; exact h⟩
  exact (not_le.mpr (Nat.lt_add_of_pos_right (by decide : 0 < 3))) (hmax h')

theorem tripleLength_strict (hl : 5 ≤ L) (h : L < M) : tripleLength L < tripleLength M := by
  have hl' : 5 ≤ (L : ℝ) := by exact_mod_cast hl
  have h' : (L : ℝ) < M := by exact_mod_cast h
  apply Real.sqrt_lt_sqrt
  · nlinarith [sq_nonneg ((L : ℝ)-2)]
  · nlinarith [mul_pos (sub_pos.mpr h') (show (0 : ℝ) < M+L-3 by linarith)]

theorem tripleLength_mono (hl : 5 ≤ L) (h : L ≤ M) : tripleLength L ≤ tripleLength M := by
  rcases h.eq_or_lt with rfl | h'
  · exact le_rfl
  · exact (tripleLength_strict hl h').le

theorem tripleLength_bounds (hl : 5 ≤ L) :
    Real.sqrt 2 * ((L:ℝ)-2) ≤ tripleLength L ∧ tripleLength L ≤ Real.sqrt 2 * L := by
  have h : 5 ≤ (L:ℝ) := by exact_mod_cast hl
  constructor
  · rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (L:ℝ)-2 by linarith),
      ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    nlinarith
  · rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (L:ℝ) by linarith),
      ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    nlinarith

theorem triple_limit :
    Tendsto (fun ε => ε * tripleLength (sSup (tripleOffenders ε))) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt 2)) := by
  have ha : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1/5 :=
    Eventually.and (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin)
      ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/5)).filter_mono nhdsWithin_le_nhds)
  have hl : Tendsto (fun ε : ℝ => Real.sqrt 2 * (1 - ε * 5)) (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
    have hc : Continuous (fun ε : ℝ => Real.sqrt 2 * (1 - ε * 5)) :=
      continuous_const.mul (continuous_const.sub (continuous_id.mul continuous_const))
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [ha] with ε h
    have hm := (triple_max h.1 h.2).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tripleLength_bounds hm.1).1 h.1.le)
    rw [mul_left_comm ε]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have hg := mul_le_mul_of_nonneg_left (triple_gap h.1 h.2) h.1.le
    rw [one_div, mul_inv_cancel₀ h.1.ne'] at hg
    linarith
  · filter_upwards [ha] with ε h
    have hm := (triple_max h.1 h.2).1
    refine (mul_le_mul_of_nonneg_left (tripleLength_bounds hm.1).2 h.1.le).trans ?_
    rw [mul_left_comm ε]
    apply mul_le_of_le_one_right (Real.sqrt_nonneg _)
    rw [mul_comm]
    exact ((lt_div_iff₀ h.1).mp hm.2.2).le

end CoveringTheory
