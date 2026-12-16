import CoveringTheory.Nearest

/-! REV3 Corollary 3.4. Width, projected diameter and the maximum directional
ratio. Attainment also holds when all directions have width zero. -/

namespace CoveringTheory
open Finset
open scoped RealInnerProductSpace

variable {G W V : Type*} [AddCommGroup G] [AddCommGroup W] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

noncomputable def width (P : G →+ V) (T : Finset G) (v : V) : ℝ := by
  classical
  exact if h : T.Nonempty then (T ×ˢ T).sup' (h.product h)
    (fun z => ⟪P (z.1 - z.2), v⟫) else 0

theorem le_width (P : G →+ V) {T : Finset G} (v : V) {a b : G}
    (ha : a ∈ T) (hb : b ∈ T) : ⟪P (a - b),v⟫ ≤ width P T v := by
  rw [width, dif_pos (show T.Nonempty from ⟨a,ha⟩)]
  exact le_sup' (fun z : G × G => ⟪P (z.1 - z.2),v⟫)
    (show (a,b) ∈ T ×ˢ T from mem_product.mpr ⟨ha,hb⟩)

theorem width_nonneg (P : G →+ V) (T : Finset G) (v : V) : 0 ≤ width P T v := by
  by_cases h : T.Nonempty
  · obtain ⟨a,ha⟩ := h
    simpa using le_width P v ha ha
  · rw [width, dif_neg h]

theorem width_le_of_pairs (P : G →+ V) {T : Finset G} (ht : T.Nonempty) (v : V)
    {r : ℝ} (hr : ∀ a ∈ T, ∀ b ∈ T, ⟪P (a-b),v⟫ ≤ r) : width P T v ≤ r := by
  rw [width, dif_pos ht]
  apply Finset.sup'_le
  intro z hz
  exact hr _ (mem_product.mp hz).1 _ (mem_product.mp hz).2

theorem diameter_exists (P : G →+ V) {T : Finset G} (ht : T.Nonempty) :
    ∃ δ : ℝ, 0 ≤ δ ∧ IsGreatest {r | ∃ a ∈ T, ∃ b ∈ T, ‖P (a-b)‖ = r} δ ∧
      ∀ v, width P T v ≤ δ * ‖v‖ := by
  obtain ⟨p,hp,hmax⟩ := (T ×ˢ T).exists_max_image
    (fun z => ‖P (z.1 - z.2)‖) (ht.product ht)
  refine ⟨_,norm_nonneg (P (p.1 - p.2)), ⟨?_,?_⟩, ?_⟩
  · exact ⟨p.1,(mem_product.mp hp).1,p.2,(mem_product.mp hp).2,rfl⟩
  · rintro _ ⟨a,ha,b,hb,rfl⟩
    exact hmax (a,b) (mem_product.mpr ⟨ha,hb⟩)
  · intro v
    apply width_le_of_pairs P ht v
    intro a ha b hb
    have hi : |⟪P (a-b),v⟫| ≤ ‖P (a-b)‖ * ‖v‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_inner_le_norm _ _
    exact ((le_abs_self _).trans hi).trans
      (mul_le_mul_of_nonneg_right (hmax (a,b) (mem_product.mpr ⟨ha,hb⟩)) (norm_nonneg _))

theorem width_ratio_le {P : G →+ V} {T : Finset G} {δ : ℝ}
    (hw : ∀ v, width P T v ≤ δ * ‖v‖) (v : V) (hv : 0 < ‖v‖) :
    width P T v / ‖v‖ ^ 2 ≤ δ / ‖v‖ := by
  apply (div_le_div_iff₀ (sq_pos_of_pos hv) hv).mpr
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw v) hv.le

theorem direction_le {j : W →+ V} {P : G →+ V} {T : Finset G} {δ μ η : ℝ}
    (hd : 0 ≤ δ) (hw : ∀ v, width P T v ≤ δ * ‖v‖)
    (hm : 0 < μ) (hmin : ∀ t : W, t ≠ 0 → μ ≤ ‖j t‖)
    (heta : IsGreatest {r | ∃ t : W, t ≠ 0 ∧ width P T (j t) / ‖j t‖ ^ 2 = r} η) :
    η ≤ δ / μ := by
  obtain ⟨t,ht,rfl⟩ := heta.1
  exact (width_ratio_le hw _ (hm.trans_le (hmin t ht))).trans
    (div_le_div_of_nonneg_left hd hm (hmin t ht))

variable {ι : Type*} [Fintype ι] [FiniteDimensional ℝ V] [Nontrivial W]

theorem direction_max (b : Basis ι ℝ V) (e : Basis ι ℤ W) {j : W →+ V}
    (hj : Function.Injective j) (hjb : ∀ i, j (e i) = b i)
    (P : G →+ V) {T : Finset G} (ht : T.Nonempty) :
    ∃ η : ℝ, 0 ≤ η ∧
      IsGreatest {r | ∃ t : W, t ≠ 0 ∧ width P T (j t) / ‖j t‖ ^ 2 = r} η := by
  let f : W → ℝ := fun t => width P T (j t) / ‖j t‖ ^ 2
  have hf (t : W) : 0 ≤ f t := div_nonneg (width_nonneg _ _ _) (sq_nonneg _)
  by_cases hp : ∃ t : W, t ≠ 0 ∧ 0 < f t
  · obtain ⟨a,ha,ha'⟩ := hp
    obtain ⟨δ,_,_,hw⟩ := diameter_exists P ht
    let S := {t : W | t ≠ 0 ∧ f a ≤ f t}
    have hs : S.Finite := by
      refine (lattice_ball_finite b e hj hjb (δ / f a)).subset ?_
      intro t ht'
      have hpos : 0 < ‖j t‖ :=
        norm_pos_iff.mpr fun he => ht'.1 (hj (he.trans (map_zero j).symm))
      have h := ht'.2.trans (width_ratio_le hw (j t) hpos)
      exact (le_div_iff₀ ha').mpr ((mul_comm _ _).trans_le ((le_div_iff₀ hpos).mp h))
    obtain ⟨w,hw',hmax⟩ := Set.exists_max_image S f hs ⟨a,ha,le_rfl⟩
    refine ⟨f w,hf w, ⟨w,hw'.1,rfl⟩, ?_⟩
    rintro _ ⟨t,hne,rfl⟩
    rcases le_total (f a) (f t) with h | h
    · exact hmax t ⟨hne,h⟩
    · exact h.trans hw'.2
  · obtain ⟨a,ha⟩ := exists_ne (0 : W)
    refine ⟨f a,hf a, ⟨a,ha,rfl⟩, ?_⟩
    rintro _ ⟨t,hne,rfl⟩
    exact (le_of_not_gt (fun h : 0 < f t => hp ⟨t,hne,h⟩)).trans (hf a)

end CoveringTheory
