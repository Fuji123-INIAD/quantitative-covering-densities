import CoveringTheory.RadiusBound
import CoveringTheory.ThresholdFactor
import CoveringTheory.EnergyCompare

namespace CoveringTheory

variable {k q : ℕ} [NeZero k] {K : AddSubgroup (Gamma k)} {ε B : ℝ}

theorem nonlinear_error (hk : K ∈ familyX k q) (he : 0 < ε) (hB : nonlinearBound q ε ≤ B) :
    freq 0 (satTrunc B K) ≤ freq 0 K ∧ freq 0 K ≤ (1+ε)*freq 0 (satTrunc B K) :=
  schedule_error (threshold ε) hk he (fun _ h _ => threshold_pos he h)
    (fun _ h _ => (threshold_factor he h).le) hB

theorem linear_error (hk : K ∈ familyX k q) (he : 0 < ε) (hB : linearBound q ε ≤ B) :
    freq 0 (satTrunc B K) ≤ freq 0 K ∧ freq 0 K ≤ (1+ε)*freq 0 (satTrunc B K) :=
  schedule_error (linearThreshold q ε) hk he
    (fun _ h l => (threshold_pos he h).trans_le (threshold_le_linear he h l))
    (fun _ h l => factor_le_of_threshold he h (threshold_le_linear he h l)) hB

theorem nonlinear_radius (k q : ℕ) [NeZero k] (hk : 2 ≤ k) (he : 0 < ε) :
    radius k q ε ≤ min (elementaryBound k ε) (nonlinearBound q ε) := by
  refine le_min (radius_bounds k q ε hk he).2 (csInf_le (goodRadii_bdd k q ε) ?_)
  exact ⟨schedule_nonneg _ _,fun _ h => (nonlinear_error h he le_rfl).2⟩

/-- The error guarantee and the radius bound of REV3 Theorem 4.1. -/
theorem residual_radius (hk : 3 ≤ k) (he : 0 < ε) (hB : nonlinearBound q ε ≤ B) :
    (∀ K ∈ familyX k q, freq 0 (satTrunc B K) ≤ freq 0 K ∧
      freq 0 K ≤ (1+ε)*freq 0 (satTrunc B K)) ∧
    radius k q ε ≤ min (elementaryBound k ε) (nonlinearBound q ε) :=
  ⟨fun _ h => nonlinear_error h he hB, nonlinear_radius k q (by omega) he⟩

/-- Numerical condition for the particular single-step loss estimate. -/
def numericalTest (ε : ℝ) (s : ℕ) (a : ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ s → ∀ δ μ : ℝ, 0 ≤ δ → δ ≤ Real.sqrt 2 → a < μ →
    (1+δ/μ)^d ≤ 1+ε

theorem numerical_iff {s : ℕ} {a : ℝ} (he : 0 < ε) (hs : 1 ≤ s) (ha : 0 < a) :
    numericalTest ε s a ↔ threshold ε s ≤ a := by
  constructor
  · intro h
    by_contra! ht
    let μ := (a + threshold ε s)/2
    have hμ : a < μ := by unfold μ; linarith
    have hμ' : μ < threshold ε s := by unfold μ; linarith
    have hd := div_lt_div_of_pos_left (show (0:ℝ) < Real.sqrt 2 by positivity)
      (ha.trans hμ) hμ'
    have hx := pow_lt_pow_left₀ (add_lt_add_left hd 1)
      (by have := threshold_pos he hs; positivity) (show s ≠ 0 by omega)
    rw [threshold_factor he hs] at hx
    exact not_le.mpr hx (h s hs le_rfl _ _ (Real.sqrt_nonneg _) le_rfl hμ)
  · intro h d _ hds δ μ hδ hd hμ
    have hu := ha.trans hμ
    refine le_trans ?_ (factor_le_of_threshold he hs h)
    apply le_trans (pow_le_pow_right₀ (le_add_of_nonneg_right (div_nonneg hδ hu.le)) hds)
    apply pow_le_pow_left₀ (by positivity)
    exact add_le_add le_rfl ((div_le_div_of_nonneg_right hd hu.le).trans
      (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) ha hμ.le))

theorem restricted_minimum {a : ℕ → ℝ} (hq : 1 ≤ q) (he : 0 < ε)
    (h : ∀ s, 1 ≤ s → s ≤ q → 0 < a s ∧ numericalTest ε s (a s)) :
    nonlinearBound q ε ≤ scheduleBound a q := by
  apply schedule_mono hq
  intro s hs hl
  exact ⟨(threshold_pos he hs).le, (numerical_iff he hs (h s hs hl).1).mp (h s hs hl).2⟩

end CoveringTheory
