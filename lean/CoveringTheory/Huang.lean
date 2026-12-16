import CoveringTheory.HBlockScore
import CoveringTheory.HBlockSelect
import CoveringTheory.HBlockDensity
import CoveringTheory.HuangLimit
import CoveringTheory.FKS

namespace CoveringTheory
open Finset Filter Topology

theorem h_clusters {k n : ℕ} (hk : 4 ≤ k) (hn : 1 ≤ n) (B : ℤ → ℕ) (h : HGap B k n)
    (σ w : ℝ) (hr : HRate k n σ w) (v : ℤ) (hv : 0 < B v) :
    ∃ u : ℤ, u < v ∧ 0 < B u ∧ 0 ≤ ∑ z ∈ Ico u v, hEnergy k σ w (B z) := by
  obtain ⟨i,hi,he⟩ := h_prev h hv
  by_cases hshort : B i < k
  · exact ⟨i,by omega,hi,he ▸ h_short_score h hr hi hshort⟩
  let u := i-((k:ℤ)*n-k+1)
  let t := hExtra k (B i)
  have ht : 0 ≤ t := by unfold t hExtra;omega
  have hkn : (k:ℤ) ≤ (k:ℤ)*n := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn)
  have hu : 0 < B u := by simpa only [Nat.cast_zero,add_zero] using h.2.2 i (by omega) 0 (by omega)
  have hui : u < i := by unfold u;omega
  have huv : u < v := by omega
  have hlen : v-u = (k:ℤ)*n+1+t := by unfold u t hExtra;omega
  have hj : t ≤ ∑ z ∈ Ico u v, hOne (B z) := h_initial_ones h (by unfold u at hui;omega)
  have hx : t ≤ ∑ z ∈ Ico u v, hExtra k (B z) :=
    single_le_sum (f := fun z => hExtra k (B z)) (fun _ _ => by simp [hExtra])
      (mem_Ico.mpr ⟨hui.le,by omega⟩)
  by_cases hp : 1 ≤ ∑ z ∈ Ico u v, hDef k (B z)
  · exact ⟨u,huv,hu,h_score_one h hr hu hv huv.le t ht hlen hj hx hp⟩
  have hz : (∑ z ∈ Ico u v, hDef k (B z)) = 0 := by
    have hn := sum_nonneg (s := Ico u v) (f := fun z => hDef k (B z))
      (fun _ _ => (h_def_bound _ _).2)
    dsimp only at hn
    omega
  have ht' : t = 0 := by
    have hl := h_sum_bound k B (Ico u v)
    rw [hz] at hl
    have hx' : (∑ z ∈ Ico u v, hOne (B z)) ≤ 0 := by
      by_contra! hp'
      exact (not_lt.mpr hl) (mul_pos (by omega) hp')
    omega
  obtain ⟨ha,hs,hx'⟩ := h_extension h hk hn hu hv (by omega) hz
  have hua : u - ((k:ℤ)*n-k+1) < v := by omega
  exact ⟨_,hua,ha,h_score_two h hr ha hv hua.le (by linarith) hs hx'⟩

theorem huang_formula : HuangFormula := by
  intro k n hk hn
  apply le_antisymm (huang_upper hk hn)
  by_cases h : 4 ≤ k
  · exact huang_lower_of_clusters (h_clusters h hn) h hn
  have : k = 3 := by omega
  subst k
  have he : (range (3-1)).image (fun i : ℕ => (i : ℤ)) ∪ {(3:ℤ)*n} =
      tripleSet 1 (3*n-1) := by
    have hh : range (3-1) = {0,1} := by decide
    have hh' : (1:ℤ) + ((3*n-1:ℕ):ℤ) = 3*n := by omega
    ext z
    simp [tripleSet,hh,hh',or_assoc]
  norm_num only [Nat.cast_ofNat]
  rw [he,fks_formula _ _ (by decide) (by omega) (by simp),tripleRatio]
  have h1 : ceilDiv3 (2*1+(3*n-1)) = n + 1 := by unfold ceilDiv3;omega
  have h2 : ceilDiv3 (1+2*(3*n-1)) = 2*n := by unfold ceilDiv3;omega
  rw [h1,h2,show 2*1+(3*n-1) = 3*n+1 by omega,show 1+2*(3*n-1) = 6*n-1 by omega,
    Nat.cast_sub (by omega : 1 ≤ 6*n)]
  push_cast
  rw [show (6:ℝ)*n-1 = 6*n-3+2 by ring]
  exact le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))

theorem maximal_liminf {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    ((k:ℝ)-2) / (2*huangL k) ≤ liminf (fun ε => ε * radius k (k-2) ε) (𝓝[>] 0) :=
  huang_liminf huang_formula hk

end CoveringTheory
