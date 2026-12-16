import CoveringTheory

namespace CoveringTheory
open Finset
open scoped Pointwise

theorem test_empty : optimum (∅ : Finset ℕ) {1, 2} (fun x y => x = y) = 0 :=
  optimum_empty _ _

theorem test_reverse : sqLength (root (1 : Fin 2) 0) = 2 :=
  root_sqLength (by decide)

theorem test_zero_relations : Function.Injective
    (quotientMark (⊥ : AddSubgroup (Gamma 3)) 0) := by
  apply (quotientMark_injective_iff _ _).mpr
  intro i j h hr
  have he : root i j = 0 := hr
  have hx := root_sqLength h
  rw [he] at hx
  simp [sqLength] at hx

theorem test_duplicates :
    let d := ({0,2} : Finset ℤ) - {0}
    let p := Int.castAddHom (ZMod 2)
    (hits d p {0} 0).card = 2 ∧ (d.image p).card = 1 := by decide

theorem test_trivial : Optimal (AddMonoidHom.id (ZMod 1)) {0} {0} := by
  constructor
  · intro q
    exact ⟨0, mem_singleton_self _, by simp [Subsingleton.elim q 0]⟩
  · intro b hb
    obtain ⟨_, _, hy⟩ := hb 0
    rw [card_singleton]
    exact card_pos.mpr ⟨_, hy⟩

theorem test_strict :
    let S : Finset ℤ := {0,1}
    let p := Int.castAddHom (ZMod 2)
    let c : Finset (ZMod 2) := {0}
    Optimal p S c ∧ ({0} : Finset ℤ) + S ⊆ S ∧
    ({0} : Finset ℤ).card * c.card < Fintype.card (ZMod 2) * window S S := by
  dsimp only
  have hc : QuotCover (Int.castAddHom (ZMod 2)) ({0,1} : Finset ℤ) {0} := by
    unfold QuotCover
    decide
  refine ⟨⟨hc, ?_⟩, by decide, ?_⟩
  · intro b hb
    obtain ⟨_, _, hy⟩ := hb 0
    rw [card_singleton]
    exact card_pos.mpr ⟨_, hy⟩
  · let S : Finset ℤ := {0,1}
    obtain ⟨A, _, hA, he⟩ := window_attained S (show S.Nonempty from ⟨0, by decide⟩)
    obtain ⟨s, _, hy⟩ := hA 0 (by decide)
    have hpos : 0 < window S S := he ▸ card_pos.mpr (show A.Nonempty from ⟨_, hy⟩)
    rw [ZMod.card, card_singleton, card_singleton]
    change 1 * 1 < 2 * window S S
    omega

/-- All three images F, S and A collapse; W is a singleton. -/
theorem test_collapsing_repair :
    let p := Int.castAddHom (ZMod 2)
    let S : Finset ℤ := {0,2}
    let F : Finset ℤ := {0,2,4,6}
    let A : Finset ℤ := {0,4}
    let W : Finset ℤ := {0}
    (F.image p).card = 1 ∧ (S.image p).card = 1 ∧ (A.image p).card = 1 ∧
      ∀ x, QuotCover p S ((univ \ shift p x W) ∪ shift p x A) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, fun x => ?_⟩
  apply repair (F := ({0,2,4,6} : Finset ℤ))
  · decide
  · unfold LocalCover
    decide
  · intro q
    exact ⟨0, by decide, mem_univ _⟩

theorem test_one_point_group : density ({0} : Finset (ZMod 1)) = 1 := by
  let S : Finset (ZMod 1) := {0}
  have hs : S.Nonempty := ⟨0, mem_singleton_self _⟩
  have hu : LocalCover univ S S := by
    intro x _
    exact ⟨0, mem_singleton_self _, by simp [S, Subsingleton.elim x 0]⟩
  have hle : window univ S ≤ 1 := window_le hu
  obtain ⟨A, _, ha, he⟩ := window_attained univ hs
  obtain ⟨_, _, hy⟩ := ha 0 (mem_univ _)
  have hp : 0 < A.card := card_pos.mpr ⟨_, hy⟩
  have hw : window univ S = 1 := by omega
  rw [density_finite hs, hw, ZMod.card]
  simp

/-- A shortest representative for K = ⊥ can still have
the four-cycle 0–2–1–3–0, with alternating signs on the four directed edges. -/
theorem test_shortest_cycle :
    let a : Edge 4 := ⟨(0,2), by decide⟩
    let b : Edge 4 := ⟨(0,3), by decide⟩
    let c : Edge 4 := ⟨(1,2), by decide⟩
    let d : Edge 4 := ⟨(1,3), by decide⟩
    let u := atom a + atom b + atom c + atom d
    degree u = 4 ∧ supp u = {a,b,c,d} ∧ (supp u).card = 4 ∧
      (rootSum u).val = (fun i => if i.val < 2 then 2 else -2) ∧
      edgeRoot a + edgeRoot d = edgeRoot b + edgeRoot c ∧
      ∀ v, qSum ⊥ v = qSum ⊥ u → 4 ≤ degree v := by
  intro a b c d u
  have hs : supp u = {a,b,c,d} := by
    ext i
    have hit (j : Edge 4) : 0 < (if i = j then (1 : ℕ) else 0) ↔ i = j := by
      by_cases h : i = j <;> simp [h]
    simp [supp, u, atom, or_assoc, hit]
  have hrow : (rootSum u).val = (fun i => if i.val < 2 then 2 else -2) := by
    simp only [u, rootSum_add, rootSum_atom]
    funext i
    revert i
    decide
  refine ⟨by simp [u, degree_add, degree_atom], hs, ?_, hrow, ?_, ?_⟩
  · rw [hs]
    decide
  · apply Subtype.ext
    funext i
    revert i
    decide
  · intro v hv
    change (rootSum v : Gamma 4 ⧸ (⊥ : AddSubgroup (Gamma 4))) = ↑(rootSum u) at hv
    rw [QuotientAddGroup.eq, AddSubgroup.mem_bot, neg_add_eq_zero] at hv
    have hl := l1_rootSum_le v
    rw [hv, l1Length, hrow] at hl
    have hn : (∑ i : Fin 4, (if i.val < 2 then (2 : ℤ) else -2).natAbs) = 8 := by decide
    rw [hn] at hl
    omega

theorem test_opposite_edges :
    let a : Edge 2 := ⟨(0,1), by decide⟩
    let b : Edge 2 := ⟨(1,0), by decide⟩
    a ≠ b ∧ flow (pulse a + pulse b) = 0 ∧ pulse a + pulse b ≠ 0 := by
  intro a b
  refine ⟨by decide, ?_, ?_⟩
  · rw [flow_add,flow_pulse,flow_pulse]
    exact (congrArg (edgeRoot a + ·) (root_reverse (0 : Fin 2) 1)).trans (add_neg_cancel _)
  · intro h
    have := congrFun h a
    revert this
    decide

/- In ℤ with marks {0,1,5}, one step gives S−S and two give (S−S)+(S−S). -/
set_option maxRecDepth 8192 in
theorem test_formal_rank :
    let S : Finset ℤ := {0,1,5}
    let D := S - S
    D.card = 7 ∧ (D + D).card = 19 ∧
      ¬ (2 * ((D + D).card - D.card) ≤ 1 * ((D + D).card - 1)) := by decide

theorem test_top (base : Fin 2) (t : ℕ) :
    volume base ⊤ t = 1 := by
  have eq (x y : Gamma 2 ⧸ (⊤ : AddSubgroup (Gamma 2))) : x = y := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    exact (quotient_eq _ a b).mpr (AddSubgroup.mem_top _)
  have h : layer base ⊤ t = {0} := by
    ext x
    rw [layer_iff_sum, mem_singleton]
    exact ⟨fun _ => eq _ _, fun _ =>
      ⟨0,by simp [degree],eq _ _⟩⟩
  rw [volume,h,card_singleton]

theorem test_zero_radius {k : ℕ} (base : Fin k) (K : AddSubgroup (Gamma k)) :
    volume base K 0 = 1 := by
  have h : layer base K 0 = {0} := by
    classical
    simp [layer,words]
  rw [volume,h,card_singleton]

theorem test_boundary (K : AddSubgroup (Gamma 2)) :
    1 * (volume 0 K 1 - volume 0 K 0) ≤ 1 * (volume 0 K 1 - 1) ∧
      (volume 0 K 2 : ℝ) / volume 0 K 1 ≤ (2 : ℝ) / (2 - 1) :=
  ⟨growth_strong 0 K 1 (by decide), by simpa using growth_ratio 0 K 2 (by decide)⟩

theorem test_zero_support : (supp (0 : Edge 3 → ℕ)).card = 0 := by simp [supp]

/-- Kernel of first coordinate reduction modulo three. -/
def testModThree : AddSubgroup (Gamma 2) where
  carrier := {a | (3 : ℤ) ∣ a.val 0}
  zero_mem' := dvd_zero _
  add_mem' := fun ha hb => dvd_add ha hb
  neg_mem' := fun ha => dvd_neg.mpr ha

theorem test_mod_three_avoids : RootAvoiding testModThree := by
  change ∀ i j : Fin 2, i ≠ j → ¬ (3 : ℤ) ∣ (root i j).val 0
  decide

theorem test_mod_three_multiple :
    (3 : ℕ) • root (0 : Fin 2) 1 ∈ testModThree ∧ root (0 : Fin 2) 1 ∉ testModThree := by
  refine ⟨?_, test_mod_three_avoids _ _ (by decide)⟩
  change (3 : ℤ) ∣ ((3 : ℕ) • root (0 : Fin 2) 1).val 0
  decide

theorem test_mod_three_ne_bot : testModThree ≠ ⊥ := by
  intro h
  have he := test_mod_three_multiple.1
  rw [h, AddSubgroup.mem_bot] at he
  have hx := congrArg (fun a : Gamma 2 => a.val 0) he
  revert hx
  decide

theorem test_mod_three_bits :
    ∀ a ∈ rootBall 2 2, a ∈ testModThree ↔ a ∈ (⊥ : AddSubgroup (Gamma 2)) := by
  intro a ha
  rw [AddSubgroup.mem_bot]
  refine ⟨fun h => ?_, fun h => h.symm ▸ testModThree.zero_mem⟩
  change (3 : ℤ) ∣ a.val 0 at h
  change l1Length a ≤ 2 * 2 at ha
  have hz : ∑ i, a.val i = 0 := a.property
  rw [Fin.sum_univ_two] at hz
  rw [l1Length, Fin.sum_univ_two] at ha
  apply Subtype.ext
  funext i
  have hi : i = 0 ∨ i = 1 := by omega
  change a.val i = 0
  rcases hi with rfl | rfl <;> omega

theorem test_mod_three_torsion :
    ∃ q : Gamma 2 ⧸ testModThree, q ≠ 0 ∧ (3 : ℕ) • q = 0 := by
  refine ⟨QuotientAddGroup.mk' testModThree (root 0 1), ?_, ?_⟩
  · exact fun h => test_mod_three_multiple.2 ((QuotientAddGroup.eq_zero_iff _).mp h)
  · rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr test_mod_three_multiple.1

theorem test_bot_no_three_torsion (q : Gamma 2 ⧸ (⊥ : AddSubgroup (Gamma 2)))
    (h : (3 : ℕ) • q = 0) : q = 0 := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
  rw [← map_nsmul] at h
  have ha : (3 : ℕ) • a = 0 :=
    AddSubgroup.mem_bot.mp ((QuotientAddGroup.eq_zero_iff _).mp h)
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  rw [AddSubgroup.mem_bot]
  apply Subtype.ext
  funext i
  have hi := congrArg (fun b : Gamma 2 => b.val i) ha
  change (3 : ℕ) • a.val i = 0 at hi
  change a.val i = 0
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_smul, two_smul, one_smul] at hi
  omega

theorem test_three_unsaturated :
    root (0 : Fin 2) 1 ∈ hull (testModThree : Set (Gamma 2)) ∧ ¬ Saturated testModThree := by
  have h := mem_hull_of_nsmul (by decide : 0 < 3) test_mod_three_multiple.1
  exact ⟨h,fun hs => test_mod_three_multiple.2 (hs h)⟩

theorem test_same_data :
    winCount 0 testModThree 1 = winCount 0 (⊥ : AddSubgroup (Gamma 2)) 1 :=
  (table_data 0 (by decide : 1 ≤ 1) (show SameTable 1 testModThree ⊥ from test_mod_three_bits)).2.2

theorem test_closed_truncation (K : AddSubgroup (Gamma 2)) {a : Gamma 2} (ha : a ∈ K) :
    a ∈ intTrunc (rowLength a) K ∧ a ∈ satTrunc (rowLength a) K :=
  ⟨short_int _ K ⟨ha,le_rfl⟩,short_sat _ K ⟨ha,le_rfl⟩⟩

theorem test_zero_radius_bound {ε : ℝ} (he : 0 < ε) :
    freq (0 : Fin 2) ⊥ ≤ (1+ε)*freq 0 (satTrunc (elementaryBound 2 ε) (⊥ : AddSubgroup (Gamma 2))) :=
  (elementary_sat 0 saturated_bot (by decide : 2 ≤ 2) he le_rfl).2

theorem test_four_min : fourLength 1 = Real.sqrt 10 := by norm_num [fourLength]

theorem test_four_density : 1/34 ≤ 4 * density (fourShape 1) - 1 := by
  convert four_density 1 (by decide) using 1
  norm_num

theorem test_four_cover :
    ∀ z : ZMod 6, ∃ i : Fin 4, z - (![0,2,5,0] : Fin 4 → ZMod 6) i ∈ ({1,3,4} : Finset _) := by
  decide

theorem test_four_signed :
    forwardRes (![0,2,5,0] : Fin 4 → ZMod 6) {1,3,4} 0 = 1 ∧
    reverseRes (![0,2,5,0] : Fin 4 → ZMod 6) {1,3,4} 0 = -1 := by decide

theorem test_four_collapse :
    forwardRes (fun _ => (0 : ZMod 1)) {0} 0 = 3 := by decide

theorem test_four_equality (r ε : ℝ) (h : 4*r-1 = ε) : r ≤ (1+ε)*(1/4) := by linarith

theorem test_shared_trivial :
    (liftCentres (fun _ : Fin 2 => (0 : ZMod 1)) (fun _ => (0 : ZMod 1))
      (fun _ => 0) {0} 0).card = 1 := by decide

theorem test_shared_collision :
    (liftOffsets (fun i : ZMod 3 => i) (fun i => i) id 1).card = 1 := by decide

theorem test_shared_phase :
    ∀ a y : ZMod 3, y ∈ liftCentres (fun i : ZMod 3 => i) (fun i => i) id {0} a ↔
      y = -a := by decide

theorem test_scale_one : (scalePeriod ℤ 1).index = 1 := by
  rw [scalePeriod_index ℤ 1 (by decide), one_pow]

theorem test_scale_plane : (scalePeriod (ℤ × ℤ) 3).index = 9 := by
  rw [scalePeriod_index _ 3 (by decide)]
  simp [Module.finrank_prod]

theorem test_transfer_nonsaturated :
    (transferPeriod (scalePeriod ℤ 3) (AddMonoidHom.id ℤ) 5).index = 3 := by
  have hk : (AddMonoidHom.id ℤ).ker = ⊥ := by ext; simp
  rw [transferPeriod, hk, AddSubgroup.map_bot, sup_bot_eq, scalePeriod_index ℤ 3 (by decide)]
  simp

theorem test_transfer_grid :
    (1/2 : ℝ) ∈ grid (Int.castAddHom ℝ) 2 ∧ (1/2 : ℝ) ∉ grid (Int.castAddHom ℝ) 1 := by
  simp only [mem_grid, Int.coe_castAddHom, two_nsmul, one_smul]
  constructor
  · exact ⟨1,by norm_num⟩
  · rintro ⟨w, hw⟩
    have h1 : (0:ℤ) < w := by exact_mod_cast (by linarith : (0:ℝ) < w)
    have h2 : w < 1 := by exact_mod_cast (by linarith : (w:ℝ) < 1)
    omega

theorem test_transfer_strict :
    (({0,-1} : Finset ℤ).image (fun _ => (0 : ZMod 1))).card <
      ({0,-1} : Finset ℤ).card := by decide

open scoped RealInnerProductSpace

theorem test_nearest_ties :
    Nearest (Int.castAddHom ℝ) (1/2) ∧ Nearest (Int.castAddHom ℝ) (-(1/2)) ∧
      (1/2 : ℝ) - (-(1/2)) = (Int.castAddHom ℝ) 1 := by
  have aux (s : ℝ) (hs : |s| = 1/2) : Nearest (Int.castAddHom ℝ) s := by
    intro t
    by_cases ht : t = 0
    · simp [ht]
    have h : (1:ℝ) ≤ |(t:ℝ)| := by
      have hpos : 0 < |t| := abs_pos.mpr ht
      exact_mod_cast (show 1 ≤ |t| by omega)
    have hu := norm_sub_le (s + (t:ℝ)) s
    rw [add_sub_cancel_left] at hu
    simp only [Real.norm_eq_abs, Int.coe_castAddHom] at hu ⊢
    linarith
  exact ⟨aux _ (by norm_num),aux _ (by norm_num),by norm_num⟩

theorem test_skew_perturbation {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (S : V →L[ℝ] V) (h : ∀ v, ⟪S v,v⟫ = 0) :
    0 < (1 + S).det := by
  apply coercive_det_pos
  intro v
  change ‖v‖ ^ 2 ≤ ⟪v + S v,v⟫
  rw [inner_add_left, h, real_inner_self_eq_norm_sq, add_zero]

theorem test_width_zero (P : ℤ →+ ℝ) (t : ℝ) : width P {0} t = 0 := by
  apply le_antisymm _ (width_nonneg _ _ _)
  apply width_le_of_pairs _ (singleton_nonempty _) _
  simp

theorem test_schedule_empty (a : ℕ → ℝ) : scheduleBound a 0 = 0 := by
  simp [scheduleBound]

theorem test_schedule_one (a : ℕ → ℝ) (ha : 0 < a 1) : scheduleBound a 1 = a 1 := by
  have h := schedule_sq a (by decide : 1 ≤ 1)
  simp [correction] at h
  nlinarith [schedule_nonneg a 1]

theorem test_schedule_two : correction (fun _ => 2) 2 1 = 1 := by
  rw [correction_step _ (by decide : 1 < 2)]
  norm_num [correction]

theorem test_round_tie : |(1/2 : ℝ) - round (1/2 : ℝ)| = 1/2 := by
  rw [round_eq, show (1/2 : ℝ) + 1/2 = 1 by norm_num]
  norm_num

theorem test_rank_exhaustion (k : ℕ) :
    relationRank (rowHom k).ker = 0 := by rw [rowHom_ker, relationRank_bot]

theorem test_q_zero {ε : ℝ} (he : 0 < ε) : radius 3 0 ε = 0 := radius_zero 3 he

theorem test_q_one {ε : ℝ} (he : 0 < ε) : nonlinearBound 1 ε = Real.sqrt 2 / ε := by
  obtain ⟨h,h'⟩ := compare_small he (by decide : 1 ≤ 1) (by decide)
  rw [h,h']
  simp [threshold]

theorem test_q_seven {ε : ℝ} (he : 0 < ε) : nonlinearBound 7 ε = linearBound 7 ε :=
  (compare_small he (by decide) le_rfl).1

theorem test_q_eight {ε : ℝ} (he : 0 < ε) : nonlinearBound 8 ε < linearBound 8 ε :=
  compare_large he le_rfl

theorem test_C_eight : comparisonC 8 = 65/64 := by
  rw [comparisonC_large (by decide)]
  norm_num

theorem test_box_zero (T : Type) [AddCommGroup T] [Fintype T] :
    (box (r := 0) (T := T) (AddEquiv.refl _) 1).card = Fintype.card T := by
  rw [box_card,pow_zero,mul_one]

theorem test_box_layers :
    (box (r := 2) (T := ZMod 3) (AddEquiv.refl _) 2).card = 12 := by
  norm_num [box_card,ZMod.card]

theorem test_pure_box (n : ℕ) : (box (pureBoxEquiv 1) n).card = n := by
  simp [box_card]

theorem test_shift_singleton (x : ℤ) :
    density ({x} : Finset ℤ) = 1 := by
  letI : AddGroup.FG ℤ := Module.Finite.iff_addGroup_fg.mp inferInstance
  have h : Tiles {x} (Set.univ : Set ℤ) := fun z =>
    ⟨x, ⟨mem_singleton_self _,Set.mem_univ _⟩, fun _ hy => mem_singleton.mp hy.1⟩
  simpa using equality_of_tiling (singleton_nonempty _) h

theorem test_model_point :
    Module.finrank ℤ (Gamma 1 ⧸ (⊥ : AddSubgroup (Gamma 1))) = 0 := by
  simpa [relationRank_bot] using model_rank (0 : Fin 1) ⊥

theorem test_same_mark :
    ¬ RootAvoiding (configMap (fun _ : Fin 2 => (0 : ℤ))).ker := by
  rw [← config_injective]
  exact fun h => (by decide : (0 : Fin 2) ≠ 1) (h (show (0 : ℤ) = 0 from rfl))

theorem test_prime_three : primeC 3 = 6 := by decide

theorem test_prime_five : primeC 5 = 70 := by decide

theorem test_prime_min :
    rowLength (primeRow 3 3) = Real.sqrt 14 := by
  rw [primeRow_length (by decide)]
  norm_num

theorem test_product_single :
    relationRank (productKernel 1 (primeKer 3 3)) = 1 := by
  obtain ⟨hs,_,hr⟩ := primeKer_admissible (by decide : 3 ≤ 3) (by decide : 3 ≤ 3)
  have h := productKernel_rank 1 _ hs
  omega

theorem test_two_even : freq 0 (twoKer 4) = 1/2 := two_even 4 (by decide)

theorem test_two_odd : freq 0 (twoKer 3) = 2/3 := by
  rw [two_odd 3 (by decide)]
  norm_num

theorem test_two_boundary : intRadius 2 1 (1/3) = 0 := two_large le_rfl

theorem test_two_strict : 5 ∉ twoOffenders (1/5) := by
  norm_num [twoOffenders]

theorem test_two_closed :
    intTrunc (Real.sqrt 2 * 3) (twoKer 3) = twoKer 3 := two_trunc_closed (by norm_num)

theorem test_huang_equal :
    freq 0 (huangK 4 1) = 1/3 := by
  rw [huang_freq,huang_branches huang_formula (by decide) (by decide)]
  norm_num

theorem test_huang_other :
    freq 0 (huangK 5 1) = 1/4 := by
  rw [huang_freq,huang_branches huang_formula (by decide) (by decide)]
  norm_num

theorem test_fks_equal : density (tripleSet 1 1) = 1/3 := by
  rw [fks_formula _ _ (by decide) (by decide) (by decide)]
  norm_num [tripleRatio,ceilDiv3]

theorem test_fks_min : density (tripleSet 1 3) = 2/5 := by
  rw [fks_formula _ _ (by decide) (by decide) (by decide)]
  norm_num [tripleRatio,ceilDiv3,min_def]

theorem test_triple_boundary : radius 3 1 (1/5) = 0 := triple_large le_rfl

theorem test_triple_strict : 8 ∉ tripleOffenders (1/8) := by
  norm_num [tripleOffenders]

theorem test_triple_first : tripleLength 5 = Real.sqrt 26 := by
  unfold tripleLength
  norm_num

theorem test_product_six :
    Real.sqrt 2 / Real.sqrt 2 ≤ Filter.liminf (fun ε => ε * radius 6 3 ε)
      (nhdsWithin 0 (Set.Ioi 0)) := by
  simpa only [one_div,inv_mul_eq_div,Nat.cast_ofNat] using
    product_triple_liminf (l := 2) (q := 3) (by decide)

attribute [local instance] membershipTopology

theorem test_zero_X : derivedSet (familyX 2 0) = ∅ := (derived_zero 2).1

theorem test_top_Y : derivedSet (familyY 2 1) = {⊥} :=
  (derived_Y (by decide : 0+1 ≤ 2-1)).trans (zero_Y _)

theorem test_max_saturated : derivedSet (familyX 3 1) = {⊥} :=
  (derived_X (by decide : 0+1 < 3-1)).trans (zero_X _)

theorem test_spectrum_end : derivedSet^[2] (freq (0 : Fin 2) '' familyY 2 1) = ∅ :=
  (rank_spectrum_Y (by decide : 2 ≤ 2) (by decide : 1 ≤ 2-1)).2.2

theorem test_finite_closure : fgSpectrum 2 = closure (finiteSpectrum 2) :=
  finite_spectrum_closure (by decide)

theorem test_finite_max : ∃ q : ℚ, (q : ℝ) ∈ finiteSpectrum 2 ∧
    IsGreatest (fgSpectrum 2) (q : ℝ) := finite_spectrum_max (by decide)

theorem test_no_branches : constrained true 1 (∅ : Finset (BranchCode 3)) = ∅ := by
  simp [constrained]

theorem test_zero_feasible : xCriterion (∅ : RowTests 3) ∅ 0 1 := by
  apply (x_iff (by decide)).mpr
  refine ⟨by decide,⊥,⟨⟨saturated_bot,bot_avoiding 3,(relationRank_bot 3).le⟩,
    rowSpace_le_iff.mpr (by simp),by simp⟩,relationRank_bot 3⟩

theorem test_branch_end :
    derivedSet (closure (freq (0 : Fin 3) '' exactBranch (xBound ∅ ∅) 0)) = ∅ :=
  by simpa using branch_terminal (0 : Fin 3) (by decide) (x_law (by decide) test_zero_feasible)

theorem test_int_branch : yCriterion (∅ : RowTests 2) ∅ 1 1 := by
  refine ⟨le_rfl,?_,by simp,by simp⟩
  rw [coe_empty,AddSubgroup.closure_empty]
  exact ⟨bot_avoiding 2,(relationRank_bot _).le.trans (by decide)⟩

theorem test_search_rank :
    relationRank (presented true (branchWitness true 1 ((0,∅,∅,∅) : BranchCode 3)
      (by unfold capOK; decide) test_zero_feasible).val) = 0 :=
  (branchWitness true 1 ((0,∅,∅,∅) : BranchCode 3) (by unfold capOK; decide) test_zero_feasible).property.2.2

#guard rowDim ({root 0 1,root 1 2,root 0 2,0} : RowTests 3) == 2
#guard !(@decide _ (xCheck (∅ : RowTests 3) {({root 0 1,root 1 2},∅)} 1 1))
#guard @decide _ (xCheck (∅ : RowTests 3) {({root 0 1,root 1 2},∅)} 0 1)
#guard !(@decide _ (intMemDec ({2 • root 0 1} : RowTests 2) (root 0 1)))
#guard @decide _ (intMemDec ({2 • root 0 1,3 • root 0 1} : RowTests 2) (root 0 1))
#guard @decide _ (yCheck (∅ : RowTests 2) ∅ 1 1)
#guard !(@decide _ (yCheck ({root 0 1} : RowTests 2) ∅ 1 1))

theorem test_empty_table : spectrumAlgorithm (0 : Fin 2) true 0
    (by unfold capOK; decide) ∅ 4 = ∅ :=
  (constrained_spectrum 0 (by decide) (by unfold capOK; decide) ∅ (by decide : (0:ℚ) < 4)).1.mpr
    (by simp [constrained])

theorem test_zero_seed (P : RowTests 2) : P.filter (· = 0) ∈ enumeratePatterns true 0 P :=
  independentPatterns_zero 0 P

theorem test_negative_zero (c : BranchCode 2) (K : AddSubgroup (Gamma 2)) :
    ¬ (K ∈ branchSet true 0 c ∧ matchesRows {0} ∅ K) :=
  fun h => not_mem_empty _ ((h.2 0 (mem_singleton_self _)).mpr K.zero_mem)

theorem test_vacuous_gap : LeftGap (0 : Fin 2) true 0 0 1 :=
  ⟨by decide,fun K _ h => by simp only [Rat.cast_zero] at h; exact (not_lt.mpr (freq_nonneg 0 K) h).elim⟩

theorem test_oracle (K : RowTests 2) (h : presented false K ∈ ambientFamily 2 true 0) :
    (oraclePredicateOfGap (by decide) test_vacuous_gap).val K = true :=
  ((oraclePredicateOfGap (by decide) test_vacuous_gap).property K h).mpr
    (by rw [Rat.cast_zero]; exact freq_nonneg _ _)

#guard tableInterval (0 : Fin 2) true 4 ∅ == (1/2,2/3)
#guard tableInterval (0 : Fin 2) false 4 ∅ == (1/2,2/3)
#guard readInteger (∅ : Finset (RowTests 2)) ∅ == false
#guard readInteger ({∅} : Finset (RowTests 2)) ∅ == true
#guard menuAlgorithm (0 : Fin 2) true 0 2 4 == ∅
#guard spectrumAlgorithm (0 : Fin 2) true 0 (by unfold capOK; decide)
    {(0,∅,∅,∅)} 4 == {(∅,1/2,2/3)}
#guard gapCheck (0 : Fin 2) true 0 0 {∅} (tableInterval 0 true) 4
#guard @decide _ (presentLe false ({2 • root 0 1} : RowTests 2) {root 0 1})

theorem test_two_types_one_site :
    weightCost (fun i : Fin 2 => if i = 0 then (2 : ℝ) else 3)
      (fun _ => ({0} : Finset ℤ)) = 5 := by
  norm_num [weightCost,Fin.sum_univ_succ]

theorem test_free_type :
    typedDensity (fun _ : Fin 2 => ({0} : Finset ℤ))
      (fun i => if i = 0 then 0 else Real.sqrt 2) = 0 := by
  refine weighted_zero_type (i := 0) ?_ ?_ ?_
  · intro i
    split <;> positivity
  · exact singleton_nonempty _
  · simp

theorem test_empty_shape :
    typedDensity (fun i : Fin 2 => if i = 0 then (∅ : Finset ℤ) else {0})
      (fun _ => 0) = 0 := by
  letI : AddGroup.FG ℤ := Module.Finite.iff_addGroup_fg.mp inferInstance
  apply weighted_free
  exact ⟨0,shapeUnion_mem.mpr ⟨1,by simp⟩⟩

theorem test_weighted_real (w : Fin 2 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (S : Fin 2 → Finset ℤ) (hs : (shapeUnion S).Nonempty) :
    typedDensity S w ≤ typedWindow (({0} : Finset ℤ) + shapeUnion S) S w := by
  letI : AddGroup.FG ℤ := Module.Finite.iff_addGroup_fg.mp inferInstance
  simpa using (weighted_window hw hs (singleton_nonempty (0 : ℤ))).2

theorem test_free_period (S : Fin 2 → Finset ℤ) :
    separateTypedFractions S (fun _ => 0) = typedFractions S (fun _ => 0) :=
  weighted_period S _

theorem test_min_dimension (c : BranchCode 3) :
    relationRank (branchMin true c) = Module.finrank ℚ (rowSpace (jointRows c.2.1 c.2.2.1)) :=
  branch_min_rank c

end CoveringTheory
