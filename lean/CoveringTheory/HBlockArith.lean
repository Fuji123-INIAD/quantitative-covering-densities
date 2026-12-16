import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Arithmetic of weighted blocks for the lower bound in Huang's formula.
The cluster estimates use the two integral alternatives for the block count.
All variables in the estimates have already been cast to the reals. -/
namespace CoveringTheory

def HRate (k n σ w : ℝ) : Prop :=
  4 ≤ k ∧ 1 ≤ n ∧ 0 ≤ σ ∧ σ ≤ 1/(k-1) ∧ σ ≤ 2*n/(2*k*n-k+2) ∧
    w = (k-2)/(2*(k-1))

variable {k n σ w r j T t : ℝ}

theorem h_weight_bounds (h : HRate k n σ w) :
    1 ≤ 3*w ∧ w ≤ 1/2 ∧ 1 ≤ w*k ∧ w*k ≤ k-1 := by
  obtain ⟨hk,_,_,_,_,hw⟩ := h
  have hp : 0 < 2*(k-1) := by linarith
  have e := (eq_div_iff hp.ne').mp hw
  have hl : 1 ≤ 3*w := by
    apply le_of_mul_le_mul_right _ hp
    linarith
  have hu : w ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ hp
    linarith
  exact ⟨hl,hu,by nlinarith,by nlinarith⟩

theorem h_single_rate (h : HRate k n σ w) :
    0 ≤ w ∧ w ≤ 1 ∧ σ ≤ w ∧ σ ≤ 1-w := by
  obtain ⟨hl,hu,_,_⟩ := h_weight_bounds h
  have hp : 0 < k-1 := by linarith [h.1]
  have hs : σ ≤ 1/3 := h.2.2.2.1.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith [h.1]))
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem h_double_rate (h : HRate k n σ w) :
    σ*(2*k*n-k+2) ≤ 2*n := by
  have hm : k ≤ k*n := le_mul_of_one_le_right (by linarith [h.1]) h.2.1
  exact (le_div_iff₀ (by linarith [h.1])).mp h.2.2.2.2.1

theorem h_offset_rate (h : HRate k n σ w) :
    σ*(k*n+1) ≤ n+1-w := by
  have hd := h_double_rate h
  obtain ⟨hk,hn,_,hs,_,hw⟩ := h
  have hp : 0 < k-1 := by linarith
  have hm : k ≤ k*n := le_mul_of_one_le_right (by linarith) hn
  have hw' := (eq_div_iff (by linarith : 2*(k-1) ≠ 0)).mp hw
  apply le_of_mul_le_mul_right _ hp
  rcases le_total (2*n) (k-2) with hb | hb
  · have h' := mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp hs)
      (show 0 ≤ k*n+1 by linarith)
    linarith only [h',hb,hw']
  · have h' := mul_le_mul_of_nonneg_right hd (show 0 ≤ (k*n+1)*(k-1) from
      mul_nonneg (by linarith) hp.le)
    have ha := mul_le_mul_of_nonneg_right hb (show 0 ≤ k by linarith)
    have hw'' := congrArg (fun z : ℝ => z*(2*k*n-k+2)) hw'
    dsimp only at hw''
    apply le_of_mul_le_mul_right _ (show 0 < 2*k*n-k+2 by linarith)
    linarith only [h',ha,hw'']

theorem h_cost_above (h : HRate k n σ w) {s u : ℝ}
    (hr : s ≤ r) (hg : 0 ≤ (k-1)*(T-j-u) + k*(r-s)) :
    s+w*u ≤ r+w*(T-j) := by
  have hw := (h_single_rate h).1
  have hu := (h_weight_bounds h).2.2.2
  apply le_of_mul_le_mul_right _ (show 0 < k-1 by linarith [h.1])
  linarith only [mul_nonneg hw hg, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hr)]

theorem h_cost_below (h : HRate k n σ w) {s u : ℝ}
    (hr : r ≤ s) (hg : u+k*(s-r) ≤ T-j) :
    s+w*u ≤ r+w*(T-j) := by
  have hw := (h_single_rate h).1
  have hl := (h_weight_bounds h).2.2.1
  linarith only [mul_le_mul_of_nonneg_left hg hw,
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

theorem h_cluster_one (h : HRate k n σ w) (ht : 0 ≤ t) (hj : t ≤ j) (hx : t ≤ T)
    (hs : (k-1)*j ≤ k*r+T-(k*n+1+t)) (hp : 1 ≤ k*r+T-(k*n+1+t))
    (hr : r ≤ n ∨ n+1 ≤ r) (hz : j=0 ∨ 1 ≤ j) :
    σ*(k*n+1+t) ≤ r + w*(T-j) := by
  have hk := h.1
  have hst := mul_le_mul_of_nonneg_right (h_single_rate h).2.2.1 ht
  have ha : σ*(k*n+1+t) ≤ n+1-w+w*t := by linarith only [h_offset_rate h,hst]
  rcases hr with hr | hr
  · have hg : t+2+k*(n-r) ≤ T-j := by
      rcases hz with hz | hz
      · have ht0 : t = 0 := le_antisymm (hj.trans_eq hz) ht
        rw [ht0] at hp
        rw [ht0,hz]
        linarith only [hp]
      · have := mul_le_mul_of_nonneg_left hz (show 0 ≤ k-2 by linarith)
        linarith only [this,hs,hk]
    refine le_trans ?_ (h_cost_below h hr hg)
    linarith only [ha,(h_weight_bounds h).1]
  · have hg : 0 ≤ (k-1)*(T-j-(t-1)) + k*(r-(n+1)) := by
      have := mul_nonneg (show 0 ≤ k-2 by linarith) (sub_nonneg.mpr hx)
      linarith only [this,hs]
    refine le_trans ?_ (h_cost_above h hr hg)
    linarith only [ha]

theorem h_cluster_two (h : HRate k n σ w) (hj : 1 ≤ j) (hx : 1 ≤ T)
    (hs : (k-1)*j ≤ k*r+T-(2*k*n-k+2)) (hr : r ≤ 2*n-1 ∨ 2*n ≤ r) :
    σ*(2*k*n-k+2) ≤ r+w*(T-j) := by
  have hk := h.1
  refine (h_double_rate h).trans ?_
  rcases hr with hr | hr
  · have hg : 0+k*(2*n-r) ≤ T-j := by
      have := mul_le_mul_of_nonneg_left hj (show 0 ≤ k-2 by linarith)
      linarith only [this,hs]
    simpa using h_cost_below h (show r ≤ 2*n by linarith) hg
  · have hg : 0 ≤ (k-1)*(T-j-0) + k*(r-2*n) := by
      have := mul_nonneg (show 0 ≤ k-2 by linarith) (sub_nonneg.mpr hx)
      linarith only [this,hs]
    simpa using h_cost_above h hr hg

end CoveringTheory
