import CoveringTheory.TransferGrid

/-! Grid classes are obtained by reducing the numerators modulo DW.
A representative may be required to satisfy any predicate attainable in each class. -/
namespace CoveringTheory
open Finset

variable {W V : Type*} [AddCommGroup W] [AddCommGroup V] [Module ℝ V]
  {j : W →+ V} {D : ℕ}

noncomputable def gridPoint (j : W →+ V) (D : ℕ) (w : W) : V := (D : ℝ)⁻¹ • j w

theorem gridPoint_scale (j : W →+ V) (hd : 0 < D) (w : W) :
    D • gridPoint j D w = j w := by
  rw [gridPoint, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hd.ne')]

theorem gridPoint_injective (hj : Function.Injective j) (hd : 0 < D) :
    Function.Injective (gridPoint j D) := by
  intro a b h
  apply hj
  rw [← gridPoint_scale j hd a, ← gridPoint_scale j hd b, h]

theorem gridPoint_mem (j : W →+ V) (hd : 0 < D) (w : W) :
    gridPoint j D w ∈ grid j D :=
  (mem_grid j D _).mpr ⟨w, (gridPoint_scale j hd w).symm⟩

theorem gridPoint_exists (hd : 0 < D) {x : V} (hx : x ∈ grid j D) :
    ∃ w : W, gridPoint j D w = x := by
  obtain ⟨w, hw⟩ := (mem_grid j D _).mp hx
  exact ⟨w, by rw [gridPoint, hw, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr hd.ne')]⟩

theorem gridPoint_add_period (j : W →+ V) (hd : 0 < D) (w t : W) :
    gridPoint j D (w + D • t) = gridPoint j D w + j t := by
  rw [gridPoint, map_add, map_nsmul, smul_add, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr hd.ne'), gridPoint]

theorem gridPeriod_eq (D : ℕ) (w u : W) :
    QuotientAddGroup.mk' (scalePeriod W D) w =
    QuotientAddGroup.mk' (scalePeriod W D) u ↔ ∃ t : W, w + D • t = u := by
  rw [eq_comm, quotient_eq]
  constructor
  · rintro ⟨t, ht⟩
    change D • t = u - w at ht
    exact ⟨t, by rw [ht, add_sub_cancel]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by change D • t = w + D • t - w; rw [add_sub_cancel_left]⟩

variable [Module.Free ℤ W] [Module.Finite ℤ W]

theorem transversal_card {F : Finset V} (hj : Function.Injective j) (hd : 0 < D)
    (hf : Transversal j D F) : F.card = D ^ Module.finrank ℤ W := by
  classical
  let q := QuotientAddGroup.mk' (scalePeriod W D)
  choose u hu using (fun x : ↥F => gridPoint_exists hd (hf.1 x.val x.property))
  have hinj : Function.Injective (fun x : ↥F => q (u x)) := by
    intro x y h
    obtain ⟨t, ht⟩ := (gridPeriod_eq D _ _).mp h
    have he : x.val + j t = y.val := by
      rw [← hu x, ← gridPoint_add_period j hd, ht, hu]
    have hz : t = 0 := (hf.2 x.val (hf.1 x.val x.property)).unique
      (he ▸ y.property) (by simp)
    apply Subtype.ext
    simpa [hz] using he
  have hsurj : Function.Surjective (fun x : ↥F => q (u x)) := by
    intro r
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective (scalePeriod W D) r
    obtain ⟨t, ht, _⟩ := hf.2 _ (gridPoint_mem j hd w)
    let x : ↥F := ⟨_, ht⟩
    refine ⟨x, ((gridPeriod_eq D w (u x)).mpr ⟨t, ?_⟩).symm⟩
    apply gridPoint_injective hj hd
    rw [gridPoint_add_period j hd, hu]
  have e := Equiv.ofBijective _ (show Function.Bijective (fun x : ↥F => q (u x)) from ⟨hinj,hsurj⟩)
  rw [← scalePeriod_index W D hd, AddSubgroup.index_eq_card, ← Nat.card_congr e,
    Nat.card_eq_fintype_card, Fintype.card_coe]

theorem transversal_exists_of_pred (hj : Function.Injective j) (hd : 0 < D)
    (R : V → Prop) (hR : ∀ x ∈ grid j D, ∃ t : W, R (x + j t)) :
    ∃ F : Finset V, Transversal j D F ∧ ∀ x ∈ F, R x := by
  classical
  letI := scalePeriod_finite W D hd
  letI : Fintype (W ⧸ scalePeriod W D) := Fintype.ofFinite _
  let q := QuotientAddGroup.mk' (scalePeriod W D)
  have he (r : W ⧸ scalePeriod W D) : ∃ w : W, q w = r ∧ R (gridPoint j D w) := by
    obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective (scalePeriod W D) r
    obtain ⟨t,ht⟩ := hR _ (gridPoint_mem j hd w)
    exact ⟨w + D • t, ((gridPeriod_eq D _ _).mpr ⟨t,rfl⟩).symm,
      by rwa [gridPoint_add_period j hd]⟩
  choose u hu hgood using he
  let F := univ.image (fun r => gridPoint j D (u r))
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨r,_,rfl⟩ := mem_image.mp hx
    exact gridPoint_mem j hd _
  · intro x hx
    obtain ⟨w,rfl⟩ := gridPoint_exists hd hx
    obtain ⟨t,ht⟩ := (gridPeriod_eq D _ _).mp (hu (q w)).symm
    refine ⟨t, ?_, ?_⟩
    · change gridPoint j D w + j t ∈ F
      rw [← gridPoint_add_period j hd, ht]
      exact mem_image_of_mem _ (mem_univ (q w))
    · intro s hs
      rw [← gridPoint_add_period j hd] at hs
      obtain ⟨r,_,hr⟩ := mem_image.mp hs
      have hur := gridPoint_injective hj hd hr
      have hqr : q w = r := ((gridPeriod_eq D _ _).mpr ⟨s,hur.symm⟩).trans (hu r)
      apply hj
      apply add_left_cancel (a := gridPoint j D w)
      rw [← gridPoint_add_period j hd, ← gridPoint_add_period j hd, ht, hqr, hur]
  · intro x hx
    obtain ⟨r,_,rfl⟩ := mem_image.mp hx
    exact hgood r

theorem transversal_exists (hj : Function.Injective j) (hd : 0 < D) :
    ∃ F : Finset V, Transversal j D F := by
  obtain ⟨F,hF,_⟩ := transversal_exists_of_pred hj hd (fun _ => True) (fun _ _ => ⟨0,trivial⟩)
  exact ⟨F,hF⟩

end CoveringTheory
