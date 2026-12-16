import CoveringTheory.FourLimit

namespace CoveringTheory
open Filter Topology

variable {k : ℕ} [NeZero k] {q : ℕ}

theorem radius_scaled_bounded (hk : 2 ≤ k) (q : ℕ) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun ε => ε * radius k q ε) ∧
    IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (fun ε => ε * radius k q ε) := by
  let m := ((k-1:ℕ) : ℝ)
  constructor
  · refine ⟨2 * Real.sqrt 2 * (2*m + 1), ?_⟩
    change ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * radius k q ε ≤ _
    filter_upwards [four_small] with ε h
    have he := h.1
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hc : ε * (elementarySteps k ε : ℝ) ≤ 2*m+1 := by
      have hh := mul_le_mul_of_nonneg_left
        (Nat.ceil_lt_add_one (show 0 ≤ m * (1 + ε⁻¹) by positivity)).le he.le
      calc
        _ ≤ ε * (m * (1 + ε⁻¹) + 1) := hh
        _ = ε*m + m + ε := by field_simp; ring
        _ ≤ _ := by nlinarith [h.2]
    apply (mul_le_mul_of_nonneg_left (radius_bounds k q ε hk he).2 he.le).trans
    unfold elementaryBound
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  · refine ⟨0, ?_⟩
    change ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ ε * radius k q ε
    filter_upwards [four_small] with ε h
    exact mul_nonneg h.1.le (radius_bounds k q ε hk h.1).1

theorem strict_index {M N D ε : ℝ} (hm : 0 < M) (hn : 0 ≤ N)
    (he : 0 < ε) (hs : ε < D / (M + N)) :
    ∃ n : ℕ, 1 ≤ n ∧ ε < D / (M * n + N) ∧ D ≤ ε * (M * (n + 1 : ℝ) + N) := by
  let x := (D / ε - N) / M
  have hx : 1 < x := by
    rw [lt_div_iff₀ hm,one_mul,lt_sub_iff_add_lt,lt_div_iff₀ he,mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < M + N)).mp hs
  have ht : 1 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by simpa)
  let n := ⌈x⌉₊ - 1
  have hn' : 1 ≤ n := by omega
  have hi : (n:ℝ) < x := Nat.lt_ceil.mp (by omega)
  have hu : x ≤ (n:ℝ)+1 := by
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,show n + 1 = ⌈x⌉₊ by omega]
    exact Nat.le_ceil x
  refine ⟨n,hn',?_,?_⟩
  · rw [lt_div_iff₀ hm,lt_sub_iff_add_lt,lt_div_iff₀ he,mul_comm (n:ℝ),mul_comm _ ε] at hi
    exact (lt_div_iff₀ (by positivity : 0 < M * n + N)).mpr hi
  · rw [div_le_iff₀ hm,sub_le_iff_le_add,div_le_iff₀ he,mul_comm _ M,mul_comm _ ε] at hu
    exact hu

theorem family_liminf (hk : 2 ≤ k) {M N D a b : ℝ} (hm : 0 < M) (hn : 0 ≤ N)
    (hd : 0 < D) (ha : 0 ≤ a)
    (hlow : ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε < D / (M * n + N) →
      a * n - b ≤ radius k q ε) :
    a * D / M ≤ liminf (fun ε => ε * radius k q ε) (𝓝[>] 0) := by
  obtain ⟨hi,lo⟩ := radius_scaled_bounded hk q
  apply (le_liminf_iff hi.isCoboundedUnder_ge lo).mpr
  intro y hy
  let C := a * (M + N) + b * M
  have hlim : Tendsto (fun ε => a * D - ε * C) (𝓝[>] (0:ℝ)) (𝓝 (a*D)) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := a * D)).sub (hid.mul_const C)
  have hp : 0 < D / (M+N) := by positivity
  filter_upwards [four_small,(eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds,
    hlim.eventually_const_lt ((lt_div_iff₀ hm).mp hy)] with ε h hs hlt
  obtain ⟨n,h1,h2,h3⟩ := strict_index hm hn h.1 hs
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (hlow n h1 ε h.1 h2) h.1.le)
  apply lt_of_mul_lt_mul_right _ hm.le
  unfold C at hlt
  linarith only [hlt,mul_le_mul_of_nonneg_left h3 ha]

end CoveringTheory
