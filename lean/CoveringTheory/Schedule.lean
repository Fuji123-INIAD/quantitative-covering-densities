import CoveringTheory.KernelStep
import CoveringTheory.ReverseRound
import CoveringTheory.ScheduleArithmetic
import CoveringTheory.Terminal

namespace CoveringTheory

variable {k q : ℕ} {K : AddSubgroup (Gamma k)} (base : Fin k) (a : ℕ → ℝ)

/-- The stopping conclusion records the threshold index as a positive residual cap. -/
def Stopped (K : AddSubgroup (Gamma k)) (q : ℕ) : Prop :=
  ∃ J : AddSubgroup (Gamma k), Saturated J ∧ J ≤ satTrunc (scheduleBound a q) K ∧
    (J = K ∨ (1 ≤ q - relationRank J ∧
      freq base K ≤ (1 + Real.sqrt 2 / a (q - relationRank J)) ^ (q - relationRank J) * freq base J))

theorem schedule_loop (hk : Saturated K) (hq : relationRank K ≤ q)
    (ha : ∀ i, 1 ≤ i → i ≤ q → 0 < a i) (s : ℕ) (Q : Gamma k →+ RowSpace k)
    (hs : s + relationRank Q.ker = q) (hr : ∀ x, RatVec (Q x))
    (hc : ∀ x, ‖Q x‖ ≤ rowLength x) (hu : Q.ker ≤ satTrunc (scheduleBound a q) K)
    (hround : Rounded K Q (correction a q s)) : Stopped base a K q := by
  induction s generalizing Q with
  | zero =>
    have h := hu.trans (satTrunc_le _ hk)
    refine ⟨Q.ker,saturated_kernel Q,hu,Or.inl ?_⟩
    by_contra hn
    have := relationRank_strict (saturated_kernel Q) (lt_of_le_of_ne h hn)
    omega
  | succ s ih =>
    have h := hu.trans (satTrunc_le _ hk)
    by_cases he : Q.ker = K
    · exact ⟨Q.ker,saturated_kernel Q,hu,Or.inl he⟩
    have hsq : s+1 ≤ q := by omega
    have hap := ha (s+1) (by omega) hsq
    by_cases ht : ∃ x ∈ K, Q x ≠ 0 ∧ ‖Q x‖ ≤ a (s+1)
    · obtain ⟨x,hx,hne,ht⟩ := ht
      obtain ⟨z,hz,hzx,hlen⟩ := hround x hx
      have hn : Q z ≠ 0 := by rw [hzx]; exact hne
      have hb := schedule_lift a (by omega : 1 ≤ s+1) hsq (norm_nonneg _) ht hlen
      have hzu := short_sat (scheduleBound a q) K (show z ∈ shortRows _ K from ⟨hz,hb⟩)
      refine ih (gsStep Q (Q z)) ?_ (fun y => gsStep_rat hr z y)
        (fun y => (gsStep_le Q (Q z) y).trans (hc y)) ?_ ?_
      · rw [step_rank hr hn]
        omega
      · exact step_kernel_le hr hn (satTrunc_saturated _ K) hu hzu
      · have hnew := rounded_step hz hn hround
        intro y hy
        obtain ⟨w,hw,hw',hle⟩ := hnew y hy
        refine ⟨w,hw,hw',hle.trans ?_⟩
        rw [correction_step a (by omega : s < q), hzx]
        exact add_le_add le_rfl (add_le_add le_rfl
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht 2) (by norm_num)))
    · have hmin : ∀ x ∈ K, Q x ≠ 0 → a (q-relationRank Q.ker) < ‖Q x‖ := by
        rw [show q-relationRank Q.ker = s+1 by omega]
        exact fun x hx hn => lt_of_not_ge (fun hle => ht ⟨x,hx,hn,hle⟩)
      refine ⟨Q.ker,saturated_kernel Q,hu,Or.inr ⟨by omega,?_⟩⟩
      exact terminal_estimate base Q h hr hc (ha _ (by omega) (by omega)) hmin hq

theorem relationRank_bot (k : ℕ) : relationRank (⊥ : AddSubgroup (Gamma k)) = 0 := by
  have h : rationalSpan ((⊥ : AddSubgroup (Gamma k)) : Set (Gamma k)) = ⊥ := by
    apply le_bot_iff.mp
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [show x = 0 from hx, ratRow_zero]
    exact Submodule.zero_mem _
  rw [relationRank,h,finrank_bot]

theorem schedule_general (hk : Saturated K) (hq : relationRank K ≤ q)
    (ha : ∀ i, 1 ≤ i → i ≤ q → 0 < a i) : Stopped base a K q := by
  apply schedule_loop base a hk hq ha q (rowHom k)
  · rw [rowHom_ker,relationRank_bot,add_zero]
  · exact rowHom_rat
  · intro x
    rw [rowLength_eq_norm]
    exact le_rfl
  · rw [rowHom_ker]
    exact bot_le
  · simpa [correction] using rowHom_rounded K

/-- REV3 Lemma 4.2. -/
theorem schedule {k q : ℕ} [NeZero k] {K : AddSubgroup (Gamma k)}
    (hk : K ∈ familyX k q) (ha : ∀ i, 1 ≤ i → i ≤ q → 0 < a i) :
    ∃ J : AddSubgroup (Gamma k), Saturated J ∧ J ≤ satTrunc (scheduleBound a q) K ∧
      (J = K ∨ (1 ≤ q - relationRank J ∧
        freq 0 K ≤ (1+Real.sqrt 2/a (q-relationRank J))^(q-relationRank J) * freq 0 J)) :=
  schedule_general 0 a hk.1 hk.2.2 ha

end CoveringTheory
