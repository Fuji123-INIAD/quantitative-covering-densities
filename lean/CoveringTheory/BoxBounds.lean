import CoveringTheory.Box
import Mathlib.Analysis.SpecificLimits.Basic

namespace CoveringTheory
open Finset Filter Topology
open scoped Pointwise

variable {r : ℕ} {T G : Type*} [AddCommGroup T] [Fintype T] [AddCommGroup G]
  (e : G ≃+ ((Fin r → ℤ) × T)) {S : Finset G} {D n : ℕ}

/-- Reduction modulo the side length in the free coordinates only. -/
def boxMod (n : ℕ) : G →+ ((Fin r → ZMod n) × T) where
  toFun x := (fun i => ((e x).1 i : ZMod n), (e x).2)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

omit [Fintype T] in
theorem boxMod_ker (x : G) (n : ℕ) :
    x ∈ (boxMod e n).ker ↔ (∀ i, (n:ℤ) ∣ (e x).1 i) ∧ (e x).2 = 0 := by
  rw [AddMonoidHom.mem_ker]
  change ((fun i => ((e x).1 i : ZMod n)), (e x).2) = (0,0) ↔ _
  rw [Prod.mk.injEq, funext_iff]
  simp only [Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem boxMod_onto [NeZero n] (q : (Fin r → ZMod n) × T) :
    ∃ x ∈ box e n, boxMod e n x = q := by
  let x := e.symm (fun i => ((q.1 i).val : ℤ), q.2)
  refine ⟨x, (mem_box e).mpr ?_, ?_⟩
  · intro i
    simp only [x,e.apply_symm_apply]
    exact ⟨by positivity, by exact_mod_cast (q.1 i).val_lt⟩
  · apply Prod.ext
    · funext i
      simp [boxMod,x,ZMod.natCast_zmod_val]
    · simp [boxMod,x]

omit [Fintype T] in
theorem window_le_card [DecidableEq G] (F : Finset G) (hs : S.Nonempty) :
    window F S ≤ F.card := by
  obtain ⟨s,hs⟩ := hs
  refine (window_le (A := F.image (fun x => x-s)) ?_).trans card_image_le
  intro x hx
  exact ⟨s,hs,mem_image_of_mem _ hx⟩

variable [DecidableEq G]

theorem box_upper (hs : S.Nonempty) (hn : 0 < n) :
    density S ≤ (window (box e n) S : ℝ) / (Fintype.card T * (n:ℝ)^r) := by
  classical
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨A,_,ha,he⟩ := window_attained (box e n) hs
  have hp : Function.Surjective (boxMod e n) := by
    intro q
    obtain ⟨x,_,hx⟩ := boxMod_onto e q
    exact ⟨x,hx⟩
  have hc : QuotCover (boxMod e n) S (A.image (boxMod e n)) := by
    intro q
    obtain ⟨x,hx,rfl⟩ := boxMod_onto e q
    obtain ⟨s,hs,hy⟩ := ha x hx
    exact ⟨s,hs,mem_image.mpr ⟨_,hy,map_sub _ _ _⟩⟩
  refine le_trans (csInf_le (fractions_bdd S) (fraction_of_surjective hp hc)) ?_
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    mul_comm, Nat.cast_mul, Nat.cast_pow, ← he]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr card_image_le) (by positivity)

theorem box_upper_le_one (hs : S.Nonempty) (hn : 0 < n) :
    (window (box e n) S : ℝ) / (Fintype.card T * (n:ℝ)^r) ≤ 1 := by
  have ht : 0 < Fintype.card T := Fintype.card_pos
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast (window_le_card (box e n) hs).trans (box_card e n).le

theorem box_boundary (r : ℕ) {x d : ℝ} (hx : 0 < x) (hd : 0 ≤ d) :
    1 - (x/(x+d))^r ≤ r*d/x := by
  have h : -2 ≤ -(d/(x+d)) := by
    have h1 : d/(x+d) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have he : 1 + -(d/(x+d)) = x/(x+d) := by field_simp
  have hp := one_add_mul_le_pow h r
  rw [he] at hp
  calc
    1 - (x/(x+d))^r ≤ r*d/(x+d) := by rw [mul_div_assoc]; linarith only [hp]
    _ ≤ r*d/x := div_le_div_of_nonneg_left (by positivity) hx (by linarith)

theorem box_gap (hs : S.Nonempty) (hn : 0 < n) (D : ℕ) :
    (window (box e n) S : ℝ) / (Fintype.card T * (n:ℝ)^r) -
      (window (box e n) S : ℝ) / (Fintype.card T * ((n:ℝ)+D)^r) ≤ (r:ℝ)*D/n := by
  let b : ℝ := window (box e n) S
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : 0 < (Fintype.card T : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr : (n:ℝ)/((n:ℝ)+D) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  have hpow : 0 ≤ 1 - ((n:ℝ)/((n:ℝ)+D))^r :=
    sub_nonneg.mpr (pow_le_one₀ (by positivity) hr)
  calc
    _ = b / (Fintype.card T * (n:ℝ)^r) * (1 - ((n:ℝ)/((n:ℝ)+D))^r) := by
      unfold b
      rw [div_pow]
      field_simp
      ring
    _ ≤ 1 - ((n:ℝ)/((n:ℝ)+D))^r := mul_le_of_le_one_left hpow (box_upper_le_one e hs hn)
    _ ≤ (r:ℝ)*D/n := box_boundary r hn' (Nat.cast_nonneg D)

theorem box_bounds (hs : S.Nonempty) (hn : 0 < n) (hd : boxSpread e S ≤ D) :
    max (1 / (S.card : ℝ))
      ((window (box e n) S : ℝ) / (Fintype.card T * ((n:ℝ)+D)^r)) ≤ density S ∧
    density S ≤ (window (box e n) S : ℝ) / (Fintype.card T * (n:ℝ)^r) ∧
    (window (box e n) S : ℝ) / (Fintype.card T * (n:ℝ)^r) ≤ 1 ∧
    (window (box e n) S : ℝ) / (Fintype.card T * (n:ℝ)^r) -
      max (1 / (S.card : ℝ))
        ((window (box e n) S : ℝ) / (Fintype.card T * ((n:ℝ)+D)^r)) ≤ (r:ℝ)*D/n := by
  exact ⟨max_le (density_incidence hs) (box_lower e hs hn hd), box_upper e hs hn,
    box_upper_le_one e hs hn, (sub_le_sub_left (le_max_right _ _) _).trans (box_gap e hs hn D)⟩

theorem box_tendsto (hs : S.Nonempty) :
    Tendsto (fun n : ℕ => (window (box e n) S : ℝ) / (Fintype.card T * (n:ℝ)^r))
      atTop (𝓝 (density S)) := by
  let D := boxSpread e S
  have h := tendsto_const_nhds (x := density S) |>.add
    (tendsto_const_div_atTop_nhds_zero_nat ((r:ℝ)*D))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact box_upper e hs hn
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (sub_le_iff_le_add'.mp (box_gap e hs hn D)).trans
      (add_le_add_right (box_lower e hs hn le_rfl) _)

theorem box_lower_tendsto (hs : S.Nonempty) (hd : boxSpread e S ≤ D) :
    Tendsto (fun n : ℕ => (window (box e n) S : ℝ) / (Fintype.card T * ((n:ℝ)+D)^r))
      atTop (𝓝 (density S)) := by
  have h := (box_tendsto e hs).sub (tendsto_const_div_atTop_nhds_zero_nat ((r:ℝ)*D))
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact sub_le_comm.mp (box_gap e hs hn D)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact box_lower e hs hn hd

end CoveringTheory
