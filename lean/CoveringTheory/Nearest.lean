import CoveringTheory.ProjectionDefs
import Mathlib.Algebra.Module.ZLattice.Basic

/-! Lattice minima in bounded balls. For the strict matrix estimate a nearest
representative in each grid class suffices, including ties. -/
namespace CoveringTheory

variable {W V ι : Type*} [AddCommGroup W] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Fintype ι]
  {j : W →+ V} (b : Basis ι ℝ V) (e : Basis ι ℤ W)
  (hj : Function.Injective j) (hjb : ∀ i, j (e i) = b i)

include hj hjb

theorem lattice_shift_finite (x : V) (R : ℝ) :
    Set.Finite {w : W | ‖x + j w‖ ≤ R} := by
  have h := ZSpan.setFinite_inter b
    (Metric.isBounded_closedBall (x := -x) (r := R))
  refine (h.preimage hj.injOn).subset ?_
  intro w hw
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm]
    exact hw
  · change j w ∈ Submodule.span ℤ (Set.range b)
    rw [← e.sum_repr w, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_zsmul, hjb]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem lattice_ball_finite (R : ℝ) : Set.Finite {w : W | ‖j w‖ ≤ R} := by
  simpa using lattice_shift_finite b e hj hjb 0 R

theorem lattice_minimum [Nontrivial W] :
    ∃ w : W, w ≠ 0 ∧ ∀ t : W, t ≠ 0 → ‖j w‖ ≤ ‖j t‖ := by
  obtain ⟨a,ha⟩ := exists_ne (0 : W)
  let S := {w : W | w ≠ 0 ∧ ‖j w‖ ≤ ‖j a‖}
  have hs : S.Finite :=
    (lattice_ball_finite b e hj hjb ‖j a‖).subset fun _ h => h.2
  obtain ⟨w,hw,hmin⟩ := Set.exists_min_image S (fun t => ‖j t‖) hs ⟨a,ha,le_rfl⟩
  refine ⟨w,hw.1, fun t ht => ?_⟩
  rcases le_total ‖j t‖ ‖j a‖ with h | h
  · exact hmin t ⟨ht,h⟩
  · exact hw.2.trans h

theorem lattice_gap : ∃ μ : ℝ, 0 < μ ∧ ∀ t : W, t ≠ 0 → μ ≤ ‖j t‖ := by
  cases subsingleton_or_nontrivial W with
  | inl h => exact ⟨1, one_pos, fun t ht => (ht (h.elim t 0)).elim⟩
  | inr h =>
    obtain ⟨w,hw,hmin⟩ := lattice_minimum b e hj hjb
    exact ⟨‖j w‖, norm_pos_iff.mpr (fun he => hw (hj (he.trans (map_zero j).symm))), hmin⟩

theorem nearest_exists (x : V) : ∃ w : W, Nearest j (x + j w) := by
  let S := {w : W | ‖x + j w‖ ≤ ‖x‖}
  have hs : S.Finite := lattice_shift_finite b e hj hjb x ‖x‖
  obtain ⟨w,hw,hmin⟩ := Set.exists_min_image S (fun t => ‖x + j t‖) hs
    ⟨0, by simp [S]⟩
  refine ⟨w, fun t => ?_⟩
  rw [add_assoc, ← map_add]
  rcases le_total ‖x + j (w + t)‖ ‖x‖ with h | h
  · exact hmin _ h
  · exact le_trans hw h

theorem nearest_transversal [Module.Free ℤ W] [Module.Finite ℤ W] {D : ℕ}
    (hd : 0 < D) : ∃ F : Finset V, Transversal j D F ∧ ∀ x ∈ F, Nearest j x :=
  transversal_exists_of_pred hj hd (Nearest j) (fun x _ => nearest_exists b e hj hjb x)

end CoveringTheory
