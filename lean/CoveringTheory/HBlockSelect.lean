import CoveringTheory.HBlockEnergy

namespace CoveringTheory
open Finset
variable {B : ℤ → ℕ} {k n : ℕ} {i u v : ℤ} {σ w : ℝ}

theorem h_short_score (h : HGap B k n) (hr : HRate k n σ w)
    (hi : 0 < B i) (hk : B i < k) :
    0 ≤ ∑ z ∈ Ico i (i + (B i:ℤ)), hEnergy k σ w (B z) := by
  let f := fun b => (hStart b:ℝ) + w*((hExtra k b:ℝ)-(hOne b:ℝ))
  change 0 ≤ ∑ z ∈ _, (f (B z) - σ)
  rw [sum_sub_distrib,h_startsum h f (by simp [f,hStart,hExtra,hOne]) hi,
    sum_const,Int.card_Ico,add_sub_cancel_left,Int.toNat_natCast,nsmul_eq_mul]
  obtain ⟨_,_,hs,h1⟩ := h_single_rate hr
  obtain ⟨hk',_,hσ,hσ',_,_⟩ := hr
  have he : (B i:ℝ) ≤ k - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast hk
  have hv := mul_le_mul_of_nonneg_right he hσ
  rw [le_div_iff₀ (by linarith : (0:ℝ) < k - 1),mul_comm] at hσ'
  by_cases hbi : B i = 1
  · simp [f,hStart,hExtra,hOne,hi,Nat.sub_eq_zero_of_le hk.le,hbi,show 1 ≤ k by omega,
      Nat.sub_eq_zero_of_le (by omega : 1 ≤ k)]
    linarith
  · simp [f,hStart,hExtra,hOne,hi,hbi,Nat.sub_eq_zero_of_le hk.le]
    linarith

theorem h_initial_ones (h : HGap B k n)
    (he : i - ((k:ℤ)*n-k+1) + ((B i-k:ℕ):ℤ) ≤ v) :
    hExtra k (B i) ≤ ∑ z ∈ Ico (i - ((k:ℤ)*n-k+1)) v, hOne (B z) := by
  let a := i - ((k:ℤ)*n-k+1)
  let g := fun j : ℕ => a + j
  have hu : (range (B i-k)).image g ⊆ Ico a v := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [mem_range] at hj
    change a + (B i-k:ℕ) ≤ v at he
    exact mem_Ico.mpr ⟨by unfold g;omega,by unfold g;omega⟩
  have hg : Function.Injective g := by intro x y h; unfold g at h; omega
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun z => hOne (B z)) hu
    (fun _ _ _ => by simp only [hOne]; split <;> omega))
  rw [sum_image hg.injOn]
  have heq : (∑ j ∈ range (B i-k), hOne (B (g j))) = ∑ _ ∈ range (B i-k), (1:ℤ) := by
    apply sum_congr rfl
    intro j hj
    exact if_pos (h_forced_one h (mem_range.mp hj))
  rw [heq,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact le_rfl

theorem h_extension (h : HGap B k n) (hk : 4 ≤ k) (hn : 1 ≤ n)
    (hu : 0 < B u) (hv : 0 < B v) (he : v-u = (k:ℤ)*n+1)
    (hz : (∑ z ∈ Ico u v, hDef k (B z)) = 0) :
    let a := u - ((k:ℤ)*n-k+1)
    0 < B a ∧ 1 ≤ (∑ z ∈ Ico a v, hOne (B z)) ∧
      1 ≤ ∑ z ∈ Ico a v, hExtra k (B z) := by
  let R := (k:ℤ)*n-k+1
  have hkn : (k:ℤ) ≤ (k:ℤ)*n := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn)
  have huv : u < v := by omega
  have hu' : k ≤ B u := by
    have hh := single_le_sum (f := fun z => hDef k (B z)) (s := Ico u v)
      (fun _ _ => (h_def_bound _ _).2) (mem_Ico.mpr ⟨le_rfl,huv⟩)
    dsimp only at hh
    rw [hz,hDef,hStart,if_pos hu,mul_one,hExtra] at hh
    omega
  have ha := h.2.2 _ hu' 0 (Nat.zero_le _)
  rw [Nat.cast_zero,add_zero] at ha
  have hex : ∃ y ∈ Ico u v, k < B y := by
    by_contra hnw
    have hno (z) (hmem : z ∈ Ico u v) : B z ≤ k := le_of_not_gt fun hg => hnw ⟨z,hmem,hg⟩
    have hx : (∑ z ∈ Ico u v, hExtra k (B z)) = 0 :=
      sum_eq_zero fun z hz' => by simp [hExtra,Nat.sub_eq_zero_of_le (hno z hz')]
    rw [h_segment_def h hu hv huv.le, hx, he] at hz
    have hd : (k:ℤ) ∣ 1 :=
      ⟨(∑ z ∈ Ico u v, hStart (B z)) - n, by rw [mul_sub]; linarith⟩
    exact (show ¬ k ∣ 1 by rw [Nat.dvd_one];omega) (by exact_mod_cast hd)
  obtain ⟨y,hy,hy'⟩ := hex
  obtain ⟨hy1,hy2⟩ := mem_Ico.mp hy
  have h1 := h_forced_one h (i := y) (j := 0) (by omega)
  rw [Nat.cast_zero,add_zero] at h1
  have hR : 0 < R := by unfold R;omega
  refine ⟨ha,?_,?_⟩
  · apply le_trans _ (single_le_sum (f := fun z => hOne (B z))
      (fun _ _ => by simp only [hOne]; split <;> omega)
      (show y-R ∈ Ico (u-R) v from mem_Ico.mpr ⟨by omega,by omega⟩))
    exact le_of_eq (if_pos h1).symm
  · apply le_trans _ (single_le_sum (f := fun z => hExtra k (B z))
      (fun _ _ => by simp only [hExtra];omega)
      (show y ∈ Ico (u-R) v from mem_Ico.mpr ⟨by omega,hy2⟩))
    simp only [hExtra]
    omega

end CoveringTheory
