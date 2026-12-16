import CoveringTheory.ScheduleDefs

namespace CoveringTheory
open Finset

theorem correction_step (a : ℕ → ℝ) {q s : ℕ} (hs : s < q) :
    correction a q s = correction a q (s+1) + a (s+1)^2 / 4 := by
  have h : Ioc s q = insert (s+1) (Ioc (s+1) q) := by
    ext i
    simp only [mem_Ioc, mem_insert]
    omega
  unfold correction
  rw [h, sum_insert (by simp)]
  ring

theorem schedule_sq (a : ℕ → ℝ) {q : ℕ} (hq : 1 ≤ q) :
    scheduleBound a q ^ 2 =
      (Icc 1 q).sup' (nonempty_Icc.mpr hq) (fun s => a s ^ 2 + correction a q s) := by
  rw [scheduleBound, dif_pos (nonempty_Icc.mpr hq), Real.sq_sqrt]
  apply le_trans _ (le_sup' (f := fun s => a s ^ 2 + correction a q s)
    (mem_Icc.mpr ⟨le_rfl,hq⟩))
  exact add_nonneg (sq_nonneg _) (div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num))

theorem schedule_nonneg (a : ℕ → ℝ) (q : ℕ) : 0 ≤ scheduleBound a q := by
  unfold scheduleBound
  split
  · exact Real.sqrt_nonneg _
  · exact le_rfl

theorem schedule_lift (a : ℕ → ℝ) {q s : ℕ} (hs : 1 ≤ s) (hq : s ≤ q)
    {x y : ℝ} (hy : 0 ≤ y)
    (ht : y ≤ a s) (h : x^2 ≤ y^2 + correction a q s) : x ≤ scheduleBound a q := by
  have hb : x^2 ≤ scheduleBound a q ^ 2 := by
    rw [schedule_sq a (hs.trans hq)]
    exact (h.trans (add_le_add (pow_le_pow_left₀ hy ht 2) le_rfl)).trans
      (le_sup' (f := fun i => a i^2 + correction a q i) (mem_Icc.mpr ⟨hs,hq⟩))
  nlinarith [schedule_nonneg a q]

variable {k : ℕ}

theorem rowHom_ker (k : ℕ) : (rowHom k).ker = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  by_contra hn
  have h0 : rowVec x = 0 := hx
  have h := rowLength_pos (show x ≠ 0 from hn)
  rw [rowLength_eq_norm,h0,norm_zero] at h
  exact lt_irrefl _ h

theorem rowHom_rat (x : Gamma k) : RatVec (rowHom k x) := by
  intro i
  exact ⟨(x.val i : ℚ),by change ((x.val i : ℤ) : ℝ) = _; simp⟩

theorem rowHom_rounded (K : AddSubgroup (Gamma k)) : Rounded K (rowHom k) 0 := by
  intro x hx
  exact ⟨x,hx,rfl,by rw [rowLength_eq_norm,add_zero]; exact le_rfl⟩

end CoveringTheory
