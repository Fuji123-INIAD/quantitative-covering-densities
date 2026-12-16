import CoveringTheory.Density
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! REV3 Appendix A.1, arbitrary centre sets and fixed Følner sequences. -/
namespace CoveringTheory
open Filter Topology Finset
open scoped Pointwise symmDiff

variable {G : Type*}

noncomputable def centresIn (E : Finset G) (C : Set G) : Finset G := by
  classical
  exact E.filter (· ∈ C)

theorem mem_centresIn {E : Finset G} {C : Set G} {x : G} :
    x ∈ centresIn E C ↔ x ∈ E ∧ x ∈ C := by
  classical
  exact mem_filter

noncomputable def sample (E : Finset G) (C : Set G) : ℝ :=
  ((centresIn E C).card : ℝ) / E.card

noncomputable def lowerDensity (D : ℕ → Finset G) (C : Set G) : ℝ :=
  liminf (fun n => sample (D n) C) atTop

variable {D : ℕ → Finset G} {S : Finset G} {C : Set G}

theorem sample_nonneg (E : Finset G) (C : Set G) : 0 ≤ sample E C :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem sample_le_one {E : Finset G} (he : E.Nonempty) (C : Set G) : sample E C ≤ 1 := by
  rw [sample, div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr he)), one_mul]
  exact Nat.cast_le.mpr (card_le_card (fun x hx => (mem_centresIn.mp hx).1))

theorem le_lowerDensity_iff (hd : ∀ n, (D n).Nonempty) (C : Set G) (r : ℝ) :
    r ≤ lowerDensity D C ↔ ∀ y < r, ∀ᶠ n in atTop, y < sample (D n) C := by
  have hi : IsBoundedUnder (· ≤ ·) atTop (fun n => sample (D n) C) :=
    ⟨1, show ∀ᶠ n in atTop, sample (D n) C ≤ 1 from
      Eventually.of_forall (fun n => sample_le_one (hd n) C)⟩
  have lo : IsBoundedUnder (· ≥ ·) atTop (fun n => sample (D n) C) :=
    ⟨0, show ∀ᶠ n in atTop, 0 ≤ sample (D n) C from
      Eventually.of_forall (fun n => sample_nonneg (D n) C)⟩
  exact le_liminf_iff hi.isCoboundedUnder_ge lo

theorem lowerDensity_le_of_error (hd : ∀ n, (D n).Nonempty) {A B : Set G}
    (h : Tendsto (fun n => sample (D n) A - sample (D n) B) atTop (𝓝 0)) :
    lowerDensity D A ≤ lowerDensity D B := by
  apply (le_lowerDensity_iff hd B _).mpr
  intro y hy
  obtain ⟨z,hyz,hz⟩ := exists_between hy
  have ha := (le_lowerDensity_iff hd A _).mp le_rfl z hz
  filter_upwards [ha, h.eventually_lt_const (sub_pos.mpr hyz)] with n hn hn'
  linarith only [hn, hn']

variable [AddCommGroup G]

def SetCover (S : Finset G) (C : Set G) : Prop :=
  ∀ x, ∃ s ∈ S, x - s ∈ C

variable [DecidableEq G]

def Folner (D : ℕ → Finset G) : Prop :=
  (∀ n, (D n).Nonempty) ∧ ∀ a : G,
    Tendsto (fun n => (((D n).image (fun x => a+x) ∆ D n).card : ℝ) / (D n).card)
      atTop (𝓝 0)

theorem setCover_translate (S : Finset G) (C : Set G) (a : G) :
    SetCover (S.image (fun s => s+a)) {x | a+x ∈ C} ↔ SetCover S C := by
  constructor
  · intro h x
    obtain ⟨_, ht, hx⟩ := h x
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact ⟨s, hs, by simpa [sub_add_eq_sub_sub, add_comm a] using hx⟩
  · intro h x
    obtain ⟨s, hs, hx⟩ := h x
    exact ⟨s+a, mem_image_of_mem _ hs, by simpa [sub_add_eq_sub_sub, add_comm a] using hx⟩

theorem centresIn_translate (E : Finset G) (C : Set G) (a : G) :
    (centresIn E {x | a+x ∈ C}).card =
      (centresIn (E.image (fun x => a+x)) C).card := by
  rw [← card_image_of_injective (centresIn E {x | a+x ∈ C})
    (show Function.Injective (fun x => a+x) from fun _ _ h => add_left_cancel h)]
  congr 1
  ext x
  simp only [mem_image, mem_centresIn, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, ⟨hy,hc⟩, rfl⟩
    exact ⟨⟨y,hy,rfl⟩, hc⟩
  · rintro ⟨⟨y, hy, rfl⟩, hc⟩
    exact ⟨y, ⟨hy,hc⟩, rfl⟩

omit [AddCommGroup G] in
theorem centresIn_le_diff (E F : Finset G) (C : Set G) :
    (centresIn E C).card ≤ (centresIn F C).card + (E ∆ F).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  obtain ⟨hx,hc⟩ := mem_centresIn.mp hx
  by_cases hf : x ∈ F
  · exact mem_union_left _ (mem_centresIn.mpr ⟨hf,hc⟩)
  · exact mem_union_right _ (mem_symmDiff.mpr (Or.inl ⟨hx,hf⟩))

theorem sample_translate_error (hd : Folner D) (C : Set G) (a : G) :
    Tendsto (fun n => sample (D n) {x | a+x ∈ C} - sample (D n) C) atTop (𝓝 0) := by
  have hl := (hd.2 a).neg
  rw [neg_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl (hd.2 a)
  · intro n
    dsimp only [sample]
    rw [centresIn_translate, ← sub_div, ← neg_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h := centresIn_le_diff (D n) ((D n).image (fun x => a+x)) C
    rw [symmDiff_comm] at h
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    rw [Nat.cast_add] at h'
    linarith only [h']
  · intro n
    dsimp only [sample]
    rw [centresIn_translate, ← sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [sub_le_iff_le_add, add_comm]
    exact_mod_cast centresIn_le_diff ((D n).image (fun x => a+x)) (D n) C

theorem lowerDensity_translate (hd : Folner D) (C : Set G) (a : G) :
    lowerDensity D {x | a+x ∈ C} = lowerDensity D C := by
  have ht := sample_translate_error hd C a
  refine le_antisymm (lowerDensity_le_of_error hd.1 ht) (lowerDensity_le_of_error hd.1 ?_)
  simpa only [neg_sub, neg_zero] using ht.neg

variable {Q : Type*} [AddCommGroup Q] [Fintype Q]

omit [DecidableEq G] in
theorem sample_periodic_sum {E : Finset G} (he : E.Nonempty)
    (p : G →+ Q) (c : Finset Q) :
    (∑ q : Q, sample E {x | q + p x ∈ c}) = (c.card : ℝ) := by
  classical
  have he' : (E.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr he)).ne'
  have h (q : Q) : centresIn E {x | q + p x ∈ c} = hits E p c q := by
    ext x
    simp only [mem_centresIn, hits, mem_filter, Set.mem_setOf_eq]
  simp only [sample, h, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, sum_hits, Nat.cast_mul]
  rw [mul_comm (E.card : ℝ), mul_assoc, mul_inv_cancel₀ he', mul_one]

theorem folner_periodic (hd : Folner D) {p : G →+ Q} (hp : Function.Surjective p) (c : Finset Q) :
    Tendsto (fun n => sample (D n) {x | p x ∈ c}) atTop
      (𝓝 ((c.card : ℝ) / Fintype.card Q)) := by
  let C := {x | p x ∈ c}
  have ht (q : Q) :
      Tendsto (fun n => sample (D n) {x | q + p x ∈ c} - sample (D n) C) atTop (𝓝 0) := by
    obtain ⟨a,rfl⟩ := hp q
    simpa only [C, Set.mem_setOf_eq, map_add] using sample_translate_error hd C a
  have hs := tendsto_finset_sum
    (f := fun q n => sample (D n) {x | q + p x ∈ c} - sample (D n) C)
    (a := fun _ => (0 : ℝ)) univ (fun q _ => ht q)
  simp only [sum_sub_distrib, sample_periodic_sum (hd.1 _) p c, sum_const, card_univ,
    nsmul_eq_mul, mul_zero] at hs
  have hq : (Fintype.card Q : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hlim := (tendsto_const_nhds (x := (c.card : ℝ))).sub hs
  simpa only [sub_sub_cancel, sub_zero, mul_comm (Fintype.card Q : ℝ),
    mul_div_cancel_right₀ _ hq] using hlim.div_const (Fintype.card Q : ℝ)

theorem folner_eventually_full [Fintype G] (hd : Folner D) :
    ∀ᶠ n in atTop, D n = univ := by
  have hall : ∀ᶠ n in atTop, ∀ x, x ∈ D n := by
    apply eventually_all.mpr
    intro x
    have ht := folner_periodic hd (p := AddMonoidHom.id G) Function.surjective_id ({x} : Finset G)
    have hp : (0 : ℝ) < (({x} : Finset G).card : ℝ) / Fintype.card G := by
      rw [card_singleton]
      exact div_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)
    filter_upwards [ht.eventually_const_lt hp] with n hn
    by_contra hx
    have hempty : centresIn (D n) {y | AddMonoidHom.id G y ∈ ({x} : Finset G)} = ∅ := by
      ext y
      simp [mem_centresIn]
      rintro hy rfl
      exact hx hy
    rw [sample, hempty, card_empty, Nat.cast_zero, zero_div] at hn
    exact lt_irrefl _ hn
  exact hall.mono (fun _ hn => eq_univ_of_forall hn)

/-- The expanded test window only needs its original centres and a boundary
indexed by the finitely many differences of two marks. -/
theorem window_le_centres_boundary (hc : SetCover S C) (E : Finset G) :
    window (E + S) S ≤ (centresIn E C).card +
      ∑ a ∈ S - S, (E.image (fun x => a+x) ∆ E).card := by
  let B := fun a : G => E.image (fun x => a+x) ∆ E
  have hlocal : LocalCover (E + S) S (centresIn E C ∪ (S - S).biUnion B) := by
    intro y hy
    obtain ⟨t,ht,hct⟩ := hc y
    refine ⟨t,ht,?_⟩
    by_cases he : y - t ∈ E
    · exact mem_union_left _ (mem_centresIn.mpr ⟨he,hct⟩)
    obtain ⟨x,hx,s,hs,rfl⟩ := mem_add.mp hy
    refine mem_union_right _ (mem_biUnion.mpr ⟨s-t, mem_sub.mpr ⟨s,hs,t,ht,rfl⟩, ?_⟩)
    exact mem_symmDiff.mpr (Or.inl ⟨mem_image.mpr
      ⟨x,hx, by rw [add_comm (s-t), add_sub_assoc]⟩, he⟩)
  exact (window_le hlocal).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

theorem folner_cover_bound [AddGroup.FG G] (hd : Folner D) (hs : S.Nonempty) (hc : SetCover S C) :
    density S ≤ lowerDensity D C := by
  let r := fun (a : G) (n : ℕ) =>
    (((D n).image (fun x => a+x) ∆ D n).card : ℝ) / (D n).card
  have hb : Tendsto (fun n => ∑ a ∈ S - S, r a n) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finset_sum (f := r) (a := fun _ => (0 : ℝ))
      (S - S) (fun a _ => hd.2 a)
  apply (le_lowerDensity_iff hd.1 _ _).mpr
  intro y hy
  filter_upwards [hb.eventually_lt_const (sub_pos.mpr hy)] with n hn
  have hu : density S ≤ sample (D n) C + ∑ a ∈ S - S, r a n := by
    refine (expanded (hd.1 n) hs).2.trans ?_
    simp only [sample, r, div_eq_mul_inv, ← sum_mul, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact_mod_cast window_le_centres_boundary hc (D n)
  linarith only [hn, hu]

theorem fractions_subset_lowerDensity (hd : Folner D) (S : Finset G) :
    fractions S ⊆ {r | ∃ C : Set G, SetCover S C ∧ r = lowerDensity D C} := by
  rintro _ ⟨P,fi,c,hc,rfl⟩
  have hp := QuotientAddGroup.mk'_surjective P
  exact ⟨{x | QuotientAddGroup.mk' P x ∈ c}, (pullback_iff hp).mp hc,
    (folner_periodic hd hp c).liminf_eq.symm⟩

/-- REV3 Proposition A.1, equality of the two density conventions. -/
theorem folner_density [AddGroup.FG G] (hd : Folner D) (hs : S.Nonempty) :
    sInf {r | ∃ C : Set G, SetCover S C ∧ r = lowerDensity D C} = density S := by
  have hsub := fractions_subset_lowerDensity hd S
  have hlo : density S ∈ lowerBounds {r | ∃ C : Set G, SetCover S C ∧ r = lowerDensity D C} := by
    rintro _ ⟨C,hc,rfl⟩
    exact folner_cover_bound hd hs hc
  refine le_antisymm (le_csInf (fractions_nonempty hs) ?_)
    (le_csInf ((fractions_nonempty hs).mono hsub) hlo)
  exact fun _ hr => csInf_le ⟨_,hlo⟩ (hsub hr)

end CoveringTheory
