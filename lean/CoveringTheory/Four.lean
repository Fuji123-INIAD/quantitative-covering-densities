import CoveringTheory.FourDensity
import CoveringTheory.FourLimit

namespace CoveringTheory
open Topology

theorem four_linear (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (he : 0 < ε)
    (hlt : ε < 1 / (24 * (n : ℝ) + 10)) : 2 * (n : ℝ) ≤ radius 4 1 ε := by
  apply le_trans _ (four_radius n hn he hlt)
  unfold fourLength
  exact Real.le_sqrt_of_sq_le (by nlinarith [(Nat.cast_nonneg (α := ℝ) n)])

theorem four_liminf :
    1/12 ≤ Filter.liminf (fun ε => ε * radius 4 1 ε) (𝓝[>] 0) :=
  four_liminf_of four_linear

theorem four_theta :
    Asymptotics.IsTheta (𝓝[>] 0) (radius 4 1) (fun ε => ε⁻¹) :=
  four_theta_of four_linear

/-- REV3 Theorem 5.1. The length is attained by the primitive row. -/
theorem four (n : ℕ) (hn : 1 ≤ n) :
    (fourShape n).card = 4 ∧ relationRank (fourKer n) = 1 ∧
    IsLeast {r | ∃ a ∈ fourKer n, a ≠ 0 ∧ rowLength a = r} (fourLength n) ∧
    1 / (24*(n:ℝ)+10) ≤ 4 * density (fourShape n) - 1 ∧
    1/12 ≤ Filter.liminf (fun ε => ε * radius 4 1 ε) (𝓝[>] 0) ∧
    Asymptotics.IsTheta (𝓝[>] 0) (radius 4 1) (fun ε => ε⁻¹) := by
  refine ⟨fourShape_card hn, fourKer_rank n, ⟨⟨_,fourRow_mem n,fourRow_ne n,
    fourRow_length n⟩, ?_⟩, four_density n hn, four_liminf, four_theta⟩
  rintro _ ⟨a,ha,hne,rfl⟩
  exact fourLength_le n ha hne

end CoveringTheory
