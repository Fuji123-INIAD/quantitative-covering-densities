import CoveringTheory.TripleClassConverse
import CoveringTheory.TripleConversion
import CoveringTheory.FKS

namespace CoveringTheory
open Filter Topology

theorem triple_classified : TripleClassified := fun _ h hn => triple_class h hn

theorem triple_large {ε : ℝ} (he : 1/5 ≤ ε) : radius 3 1 ε = 0 :=
  triple_large_of fks_formula triple_classified he

theorem triple_small {ε : ℝ} (he : 0 < ε) (hs : ε < 1/5) :
    ∃ L : ℤ, IsGreatest {z : ℤ | 5 ≤ z ∧ z % 3 = 2 ∧ (z : ℝ) < 1/ε} L ∧
      radius 3 1 ε = Real.sqrt (2*(L:ℝ)^2-6*L+6) := by
  refine ⟨_,triple_max_int he hs,?_⟩
  rw [Int.cast_natCast]
  exact triple_small_of fks_formula triple_classified he hs

theorem triple_radius_limit :
    Tendsto (fun ε => ε * radius 3 1 ε) (𝓝[>] 0) (𝓝 (Real.sqrt 2)) :=
  triple_limit_of fks_formula triple_classified

theorem product_triple_liminf {l q : ℕ} [NeZero l] [NeZero (3*l)] (hq : 3*l+2-3-l ≤ q) :
    1 / Real.sqrt l * Real.sqrt 2 ≤ liminf (fun ε => ε * radius (3*l) q ε) (𝓝[>] 0) :=
  product_triple_of_formula fks_formula hq

theorem product_triple_theta {l q : ℕ} [NeZero l] [NeZero (3*l)] (hq : 3*l+2-3-l ≤ q) :
    Asymptotics.IsTheta (𝓝[>] 0) (radius (3*l) q) (fun ε => ε⁻¹) := by
  have hl := NeZero.pos l
  exact radius_theta_of_pos (by omega)
    (lt_of_lt_of_le (by positivity) (product_triple_liminf hq))

theorem triple_zero_error : goodRadii 3 1 0 = ∅ := by
  ext B
  simp only [Set.mem_empty_iff_false,iff_false]
  intro hb
  obtain ⟨n,hn⟩ := exists_nat_gt (B / Real.sqrt 2)
  let L := 3*n+5
  have hl : 5 ≤ L := by unfold L;omega
  obtain ⟨K,hs,ha,hr,hd,hg⟩ := triple_witness fks_formula hl (by unfold L;omega)
  have hB : B < tripleLength L := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < Real.sqrt 2),mul_comm] at hn
    apply hn.trans_le
    apply le_trans _ (tripleLength_bounds hl).1
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold L
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht : satTrunc B K ≤ ⊥ := by
    apply satTrunc_le_of_short saturated_bot
    intro a ha
    by_contra h
    exact (not_le.mpr hB) ((hd _ ha.1 h).trans ha.2)
  have he := hb.2 K ⟨hs,ha,hr.le⟩
  have hm := freq_mono (0:Fin 3) ht
  rw [freq_bot] at hm
  norm_num at he hm
  have hp : (0 : ℝ) < 1 / (L:ℝ) := by positivity
  linarith

end CoveringTheory
