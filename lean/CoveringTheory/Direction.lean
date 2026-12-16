import CoveringTheory.Projection
import CoveringTheory.DirectionData
import CoveringTheory.RadiusTest

namespace CoveringTheory
open Finset
open scoped RealInnerProductSpace

variable {G V ι : Type*} [AddCommGroup G] [Module.Free ℤ G] [Module.Finite ℤ G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] {L : AddSubgroup G} {j : L →+ V} {P : G →+ V} {T : Finset G}
  (b : Basis ι ℝ V) (e : Basis ι ℤ L) (hj : Function.Injective j) (hjb : ∀ i, j (e i) = b i)
  [DecidableEq (G ⧸ L)]

include hj hjb

theorem projection_scalar (hp : Projects L j P) (hs : T.Nonempty) {η : ℝ}
    (ht : ∀ t : L, t ≠ 0 → width P T (j t) ≤ η * ‖j t‖^2) :
    density (T.image (QuotientAddGroup.mk' L)) ≤
      (1+η)^Module.finrank ℤ L * density T := by
  let A : V →L[ℝ] V := (1+η) • (1 : V →L[ℝ] V)
  have ha : ProjectionBound j P T A := by
    intro t hn a ha c hc
    change _ ≤ ⟪(1+η) • (j t), j t⟫
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,add_mul,one_mul]
    exact add_le_add le_rfl ((le_width P _ ha hc).trans (ht t hn))
  have hd : A.det = (1+η)^Module.finrank ℤ L := by
    change LinearMap.det ((1+η) • (LinearMap.id : V →ₗ[ℝ] V)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one,
      Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis e]
  rw [← hd]
  exact (projection_matrix b e hj hjb hp hs ha).2.1

/-- REV3 directional and diameter estimates with the three extrema attained. -/
theorem projection_direction [Nontrivial L] (hp : Projects L j P) (hs : T.Nonempty) :
    ∃ δ μ η : ℝ, 0 ≤ δ ∧ 0 < μ ∧ 0 ≤ η ∧
      IsGreatest {r | ∃ a ∈ T, ∃ c ∈ T, ‖P (a-c)‖ = r} δ ∧
      IsLeast {r | ∃ t : L, t ≠ 0 ∧ ‖j t‖ = r} μ ∧
      IsGreatest {r | ∃ t : L, t ≠ 0 ∧ width P T (j t) / ‖j t‖^2 = r} η ∧
      η ≤ δ / μ ∧
      density (T.image (QuotientAddGroup.mk' L)) ≤ (1+η)^Module.finrank ℤ L * density T ∧
      (1+η)^Module.finrank ℤ L * density T ≤ (1+δ/μ)^Module.finrank ℤ L * density T := by
  obtain ⟨δ,hd,hδ,hw⟩ := diameter_exists P hs
  obtain ⟨w,hn,hmin⟩ := lattice_minimum b e hj hjb
  have hpw (t : L) (ht : t ≠ 0) : 0 < ‖j t‖ :=
    norm_pos_iff.mpr (fun he => ht (hj (he.trans (map_zero j).symm)))
  obtain ⟨η,he,hη⟩ := direction_max b e hj hjb P hs
  have hle := direction_le hd hw (hpw w hn) hmin hη
  refine ⟨δ, ‖j w‖, η, hd, hpw w hn, he, hδ, ⟨⟨w,hn,rfl⟩,?_⟩,hη,hle,
    projection_scalar b e hj hjb hp hs ?_,?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hmin t ht
  · intro t ht
    exact (div_le_iff₀ (pow_pos (hpw t ht) _)).mp (hη.2 ⟨t,ht,rfl⟩)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl hle) _) ((by positivity : (0:ℝ) ≤ 1 / (T.card:ℝ)).trans
        (density_incidence hs))

end CoveringTheory
