import CoveringTheory.TransferPeriod

/-! Intrinsic grid rationality agrees with rational matrix entries in matching
integer and real bases. -/
namespace CoveringTheory
open Finset

variable {W V G ι κ : Type*} [AddCommGroup W] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup G] [Fintype ι] [Fintype κ]
  (b : Basis ι ℝ V) (e : Basis ι ℤ W) {j : W →+ V}

/-- The lattice embedding sends integer coordinates to their real casts. -/
theorem lattice_repr (hj : ∀ i, j (e i) = b i) (w : W) (i : ι) :
    b.repr (j w) i = (e.repr w i : ℝ) := by
  have h : j w = ∑ l, (e.repr w l : ℝ) • b l := by
    calc
      _ = j (∑ l, e.repr w l • e l) := by rw [e.sum_repr]
      _ = _ := by simp only [map_sum, map_zsmul, hj, Int.cast_smul_eq_zsmul]
  rw [h]
  exact congrFun (b.repr_sum_self (fun l => (e.repr w l : ℝ))) i

theorem grid_rat_iff (hj : ∀ i, j (e i) = b i) (x : V) :
    (∃ D : ℕ, 0 < D ∧ x ∈ grid j D) ↔
      ∀ i, ∃ q : ℚ, b.repr x i = (q : ℝ) := by
  constructor
  · rintro ⟨D,hd,hx⟩ i
    obtain ⟨w,hw⟩ := (mem_grid _ _ _).mp hx
    refine ⟨(e.repr w i : ℚ) / D, ?_⟩
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
      eq_div_iff (Nat.cast_ne_zero.mpr hd.ne'), mul_comm]
    have h := lattice_repr b e hj w i
    rw [hw, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
    exact h
  · intro hx
    choose q hq using hx
    let d := fun i => (q i).den
    refine ⟨∏ i, d i, prod_pos (fun i _ => (q i).den_pos), ?_⟩
    rw [← b.sum_repr x]
    apply AddSubgroup.sum_mem
    intro i hi
    refine grid_dvd (dvd_prod_of_mem d hi) ?_
    refine (mem_grid j _ _).mpr ⟨(q i).num • e i, ?_⟩
    rw [map_zsmul, hj, ← Int.cast_smul_eq_zsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, hq, Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (q i).den_pos.ne')]

theorem rationalOn_iff (hj : ∀ i, j (e i) = b i) (a : Basis κ ℤ G) (P : G →+ V) :
    RationalOn j P ↔ ∀ k i, ∃ q : ℚ, b.repr (P (a k)) i = (q : ℝ) := by
  constructor
  · exact fun h k => (grid_rat_iff b e hj (P (a k))).mp (h (a k))
  · intro h x
    choose d hd hx using fun k => (grid_rat_iff b e hj (P (a k))).mpr (h k)
    refine ⟨∏ k, d k, prod_pos (fun k _ => hd k), ?_⟩
    rw [← a.sum_repr x, map_sum]
    apply AddSubgroup.sum_mem
    intro k hk
    rw [map_zsmul]
    exact AddSubgroup.zsmul_mem _ (grid_dvd (dvd_prod_of_mem d hk) (hx k)) _

end CoveringTheory
