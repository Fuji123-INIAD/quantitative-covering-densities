import CoveringTheory.Configuration
import CoveringTheory.RadiusTest

/-! REV3 §5.3. Keep the exceptional mark independent in the auxiliary
configuration and specialize its second coordinate to kn. -/
namespace CoveringTheory
open Finset

def huangSplit (k : ℕ) (i : Fin k) : ℤ × ℤ :=
  if i.val = k-1 then (0,1) else (i.val,0)

def huangCollapse (m : ℤ) : ℤ × ℤ →+ ℤ where
  toFun z := z.1 + m * z.2
  map_zero' := by simp
  map_add' := by intros; simp [mul_add]; ring

def huangA (k n : ℕ) (i : Fin k) : ℤ := huangCollapse ((k : ℤ)*n) (huangSplit k i)

def huangK (k n : ℕ) := (configMap (huangA k n)).ker

def huangJ (k : ℕ) := (configMap (huangSplit k)).ker

variable {k n : ℕ}

theorem huangA_apply (k n : ℕ) (i : Fin k) :
    huangA k n i = if i.val = k-1 then (k : ℤ)*n else (i.val : ℤ) := by
  unfold huangA huangSplit
  split <;> simp [huangCollapse]

theorem huang_specialize (n : ℕ) (a : Gamma k) :
    configMap (huangA k n) a = huangCollapse ((k : ℤ)*n) (configMap (huangSplit k) a) := by
  change (∑ i, a.val i • huangA k n i) =
    huangCollapse ((k : ℤ)*n) (∑ i, a.val i • huangSplit k i)
  rw [map_sum]
  simp only [map_zsmul, huangA]

theorem huang_subset (k n : ℕ) : huangJ k ≤ huangK k n := by
  intro a ha
  change configMap (huangSplit k) a = 0 at ha
  change configMap (huangA k n) a = 0
  rw [huang_specialize, ha, map_zero]

theorem huang_injective (k : ℕ) (hn : 1 ≤ n) : Function.Injective (huangA k n) := by
  have hkn : (k : ℤ) ≤ (k : ℤ)*n := by
    exact_mod_cast Nat.le_mul_of_pos_right k hn
  intro i j h
  apply Fin.ext
  rw [huangA_apply, huangA_apply] at h
  split at h <;> split at h <;> omega

variable [NeZero k]

def huangLast (k : ℕ) [NeZero k] : Fin k := ⟨k-1, Nat.sub_lt (NeZero.pos _) Nat.one_pos⟩

theorem huang_image (k n : ℕ) [NeZero k] :
    univ.image (huangA k n) =
      ((range (k-1)).image (fun i : ℕ => (i : ℤ))) ∪ {(k : ℤ)*n} := by
  ext z
  rw [mem_union, mem_singleton]
  constructor
  · intro hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    rw [huangA_apply]
    split
    · exact Or.inr rfl
    · exact Or.inl (mem_image.mpr ⟨i.val, mem_range.mpr (by omega), rfl⟩)
  · rintro (hz|rfl)
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      have hi' := mem_range.mp hi
      refine mem_image.mpr ⟨⟨i,by omega⟩, mem_univ _, ?_⟩
      rw [huangA_apply, if_neg hi'.ne]
    · exact mem_image.mpr ⟨huangLast k, mem_univ _, by simp [huangA_apply, huangLast]⟩

theorem huang_freq (k n : ℕ) [NeZero k] :
    freq 0 (huangK k n) =
      density (((range (k-1)).image (fun i : ℕ => (i : ℤ))) ∪ {(k : ℤ)*n}) := by
  letI : AddGroup.FG ℤ := Module.Finite.iff_addGroup_fg.mp inferInstance
  rw [huangK, config_density, huang_image]

theorem huangSplit_zero (hk : 3 ≤ k) : huangSplit k 0 = 0 := by
  simp [huangSplit, show 0 ≠ k-1 by omega]

theorem huangSplit_one (hk : 3 ≤ k) : huangSplit k 1 = (1,0) := by
  have h : (1 : Fin k).val = 1 := by
    change 1 % k = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [huangSplit, if_neg (show (1 : Fin k).val ≠ k-1 by omega), h, Nat.cast_one]

theorem huangSplit_last (k : ℕ) [NeZero k] : huangSplit k (huangLast k) = (0,1) := by
  simp [huangSplit, huangLast]

theorem huangSplit_surjective (hk : 3 ≤ k) : Function.Surjective (configMap (huangSplit k)) := by
  rintro ⟨x,y⟩
  refine ⟨x • root 1 0 + y • root (huangLast k) 0, ?_⟩
  rw [map_add, map_zsmul, map_zsmul, config_root, config_root,
    huangSplit_zero hk, huangSplit_one hk, huangSplit_last, sub_zero, sub_zero]
  ext <;> simp

theorem huangA_surjective (hk : 3 ≤ k) (n : ℕ) : Function.Surjective (configMap (huangA k n)) := by
  intro x
  obtain ⟨a,ha⟩ := huangSplit_surjective hk (x,0)
  exact ⟨a, by rw [huang_specialize, ha]; simp [huangCollapse]⟩

theorem huangK_rank (hk : 3 ≤ k) (n : ℕ) : relationRank (huangK k n) = k-2 := by
  have h := model_rank 0 (huangK k n)
  let e := QuotientAddGroup.quotientKerEquivOfSurjective _ (huangA_surjective hk n)
  unfold huangK at h ⊢
  rw [e.toIntLinearEquiv.finrank_eq, Module.finrank_self] at h
  omega

theorem huangJ_rank (hk : 3 ≤ k) : relationRank (huangJ k) = k-3 := by
  have h := model_rank 0 (huangJ k)
  let e := QuotientAddGroup.quotientKerEquivOfSurjective _ (huangSplit_surjective hk)
  unfold huangJ at h ⊢
  rw [e.toIntLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self] at h
  omega

theorem huang_family (hk : 3 ≤ k) (hn : 1 ≤ n) : huangK k n ∈ familyX k (k-2) :=
  ⟨config_saturated _, (config_injective _).mp (huang_injective k hn), (huangK_rank hk n).le⟩

theorem huangJ_freq (k : ℕ) [NeZero k] : freq 0 (huangJ k) = 1 / (k : ℝ) := by
  refine le_antisymm ?_ ((freq_bot k).symm.le.trans (freq_mono _ bot_le))
  letI : AddGroup.FG (ℤ × ℤ) := Module.Finite.iff_addGroup_fg.mp inferInstance
  rw [huangJ, config_density]
  let p := (Int.castAddHom (ZMod k)).comp (huangCollapse ((k-1 : ℕ) : ℤ))
  have hp (i : Fin k) : p (huangSplit k i) = i.val := by
    have he : huangCollapse ((k-1 : ℕ) : ℤ) (huangSplit k i) = (i.val : ℤ) := by
      unfold huangSplit
      split
      · rename_i h
        simp [huangCollapse, h]
      · simp [huangCollapse]
    change (↑(huangCollapse ((k-1 : ℕ) : ℤ) (huangSplit k i)) : ZMod k) = _
    rw [he, Int.cast_natCast]
  have h (z : ZMod k) : ∃ i, p (huangSplit k i) = z :=
    ⟨⟨z.val,z.val_lt⟩, (hp _).trans (ZMod.natCast_zmod_val z)⟩
  have hs : Function.Surjective p := by
    intro z
    obtain ⟨i,hi⟩ := h z
    exact ⟨_,hi⟩
  have hc : QuotCover p (univ.image (huangSplit k)) {0} := by
    intro z
    obtain ⟨i,hi⟩ := h z
    exact ⟨_,mem_image_of_mem _ (mem_univ i), by simp [hi]⟩
  simpa [ZMod.card] using csInf_le (fractions_bdd _) (fraction_of_surjective hs hc)

end CoveringTheory
