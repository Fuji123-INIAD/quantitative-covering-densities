import CoveringTheory.Threshold
import CoveringTheory.EnergyProfile
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Lattice

/-! Right limits of the two finite schedules as the error tends to zero. -/
namespace CoveringTheory
open Filter Topology Finset

theorem threshold_limit {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun ε => ε * threshold ε s) (𝓝[>] 0) (𝓝 (Real.sqrt 2 * (s : ℝ))) := by
  have hd := Real.hasDerivAt_rpow_const (x := 1) (p := (s : ℝ)⁻¹) (Or.inl one_ne_zero)
  have hm := hd.tendsto_slope_zero_right
  simp only [Real.one_rpow, mul_one, smul_eq_mul] at hm
  have hn : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht := (hm.inv₀ (inv_ne_zero hn)).const_mul (Real.sqrt 2)
  rw [inv_inv] at ht
  refine ht.congr' (Eventually.of_forall fun ε => ?_)
  simp only [threshold, mul_inv_rev, inv_inv, div_eq_mul_inv]
  ring

theorem linear_threshold_limit {q : ℕ} (hq : 1 ≤ q) (s : ℕ) :
    Tendsto (fun ε => ε * linearThreshold q ε s) (𝓝[>] 0) (𝓝 (Real.sqrt 2 * (s : ℝ))) := by
  have hn : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht := ((threshold_limit hq).mul_const (s : ℝ)).div_const (q : ℝ)
  rw [mul_right_comm, mul_div_cancel_right₀ _ hn] at ht
  refine ht.congr' (Eventually.of_forall fun ε => ?_)
  unfold linearThreshold
  ring

theorem energy_limit {a : ℝ → ℕ → ℝ}
    (ha : ∀ i, 1 ≤ i → Tendsto (fun ε => ε * a ε i) (𝓝[>] 0) (𝓝 (Real.sqrt 2 * (i : ℝ))))
    (q : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun ε => ε^2 * energy (a ε) q s) (𝓝[>] 0) (𝓝 (2 * profile q s)) := by
  have hsquare (i : ℕ) (hi : 1 ≤ i) :
      Tendsto (fun ε => ε^2 * a ε i ^ 2) (𝓝[>] 0) (𝓝 (2 * (i : ℝ)^2)) := by
    simpa only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using (ha i hi).pow 2
  have hsum := tendsto_finset_sum (f := fun i ε => ε^2 * a ε i ^ 2)
    (a := fun i => 2 * (i : ℝ)^2) (Ioc s q)
    (fun i hi => hsquare i (hs.trans (mem_Ioc.mp hi).1.le))
  simpa only [profile, energy, correction, mul_add, ← mul_div_assoc, Finset.mul_sum]
    using (hsquare s hs).add (hsum.div_const 4)

theorem schedule_limit {a : ℝ → ℕ → ℝ}
    (ha : ∀ i, 1 ≤ i → Tendsto (fun ε => ε * a ε i) (𝓝[>] 0) (𝓝 (Real.sqrt 2 * (i : ℝ))))
    {q : ℕ} (hq : 1 ≤ q) :
    Tendsto (fun ε => ε * scheduleBound (a ε) q) (𝓝[>] 0)
      (𝓝 ((q : ℝ) * Real.sqrt (2 * comparisonC q))) := by
  have h := nonempty_Icc.mpr hq
  have ht := (Tendsto.finset_sup'_nhds_apply
    (f := fun i ε => ε^2 * energy (a ε) q i) (g := fun i => 2 * profile q i)
    h (fun i hi => energy_limit ha q (mem_Icc.mp hi).1)).sqrt
  have hm (b : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
      (Icc 1 q).sup' h (fun i => r * b i) = r * (Icc 1 q).sup' h b :=
    (comp_sup'_eq_sup'_comp h (f := b) (fun x => r * x)
      (monotone_mul_left_of_nonneg hr).map_sup).symm
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hc : 2 * profile q (min q 7) = (q : ℝ)^2 * (2 * comparisonC q) := by
    unfold comparisonC
    field_simp
  rw [hm (profile q) (by norm_num : (0 : ℝ) ≤ 2), profile_max hq, hc,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq'.le] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : 0 < ε := hε
  rw [hm (energy (a ε) q) (sq_nonneg ε), Real.sqrt_mul (sq_nonneg ε),
    Real.sqrt_sq hp.le, scheduleBound, dif_pos h]
  rfl

theorem nonlinear_limit {q : ℕ} (hq : 1 ≤ q) :
    Tendsto (fun ε => ε * nonlinearBound q ε) (𝓝[>] 0)
      (𝓝 ((q : ℝ) * Real.sqrt (2 * comparisonC q))) :=
  schedule_limit (a := threshold) (fun _ hi => threshold_limit hi) hq

theorem linear_limit {q : ℕ} (hq : 1 ≤ q) :
    Tendsto (fun ε => ε * linearBound q ε) (𝓝[>] 0)
      (𝓝 ((q : ℝ) * Real.sqrt (2 * comparisonC q))) :=
  schedule_limit (a := linearThreshold q) (fun i _ => linear_threshold_limit hq i) hq

end CoveringTheory
