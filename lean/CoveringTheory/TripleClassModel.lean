import CoveringTheory.Configuration
import CoveringTheory.FourDensity
import CoveringTheory.RadiusBound
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Int.Basic

/-! Sort a rank-one model for three distinct marks. The equation in the
sorted coordinates retains the original labelling through the permutation. -/
namespace CoveringTheory
open Finset

theorem triple_sorted {s : Fin 3 → ℤ} (hi : Function.Injective s) :
    ∃ (σ : Equiv.Perm (Fin 3)) (a b : ℕ), 0 < a ∧ 0 < b ∧
      s (σ 1) = s (σ 0) + a ∧ s (σ 2) = s (σ 0) + a + b := by
  have hc : (univ.image s).card = 3 := by rw [card_image_of_injective _ hi]; simp
  let f := (univ.image s).orderEmbOfFin hc
  have h (i : Fin 3) : ∃ j, s j = f i := by
    have hm : f i ∈ univ.image s := ((univ.image s).orderIsoOfFin hc i).property
    obtain ⟨j,_,hj⟩ := mem_image.mp hm
    exact ⟨j,hj⟩
  choose g hg using h
  have hin : Function.Injective g := by
    intro i j he
    exact f.injective ((hg i).symm.trans ((congrArg s he).trans (hg j)))
  let σ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hin)
  have h₁ : s (σ 0) < s (σ 1) := by
    change s (g 0) < s (g 1)
    rw [hg, hg]
    exact f.strictMono (by decide)
  have h₂ : s (σ 1) < s (σ 2) := by
    change s (g 1) < s (g 2)
    rw [hg, hg]
    exact f.strictMono (by decide)
  exact ⟨σ,(s (σ 1) - s (σ 0)).toNat,(s (σ 2) - s (σ 1)).toNat,by omega,
    by omega, by omega, by omega⟩

theorem triple_coordinates (σ : Equiv.Perm (Fin 3)) (w : Gamma 3) :
    w.val (σ 0) + w.val (σ 1) + w.val (σ 2) = 0 := by
  have he : ∑ i, w.val i = 0 := w.property
  rw [← Equiv.sum_comp σ w.val, Fin.sum_univ_three] at he
  exact he

theorem triple_equation {s : Fin 3 → ℤ} {σ : Equiv.Perm (Fin 3)} {a b : ℕ}
    (h₁ : s (σ 1) = s (σ 0) + a) (h₂ : s (σ 2) = s (σ 0) + a + b)
    (w : Gamma 3) :
    configMap s w = w.val (σ 2) * b - w.val (σ 0) * a := by
  change ∑ i, w.val i • s i = _
  rw [← Equiv.sum_comp σ, Fin.sum_univ_three, h₁, h₂]
  simp only [smul_eq_mul]
  linear_combination (s (σ 0) + (a:ℤ)) * triple_coordinates σ w

theorem triple_density {s : Fin 3 → ℤ} {σ : Equiv.Perm (Fin 3)} {a b : ℕ}
    (h₁ : s (σ 1) = s (σ 0) + a) (h₂ : s (σ 2) = s (σ 0) + a + b) :
    density (univ.image s) = density ({0,(a:ℤ),(a:ℤ)+b} : Finset ℤ) := by
  rw [← density_translate (univ.image s) (-s (σ 0)), image_image]
  apply congrArg density
  ext z
  rw [mem_image]
  simp only [mem_univ, true_and, Function.comp_apply, mem_insert, mem_singleton]
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := σ.surjective j
    fin_cases i <;> simp [h₁,h₂]
    omega
  · rintro (rfl|rfl|rfl)
    · exact ⟨σ 0, by omega⟩
    · exact ⟨σ 1, by omega⟩
    · exact ⟨σ 2, by omega⟩

theorem triple_model {K : AddSubgroup (Gamma 3)} (hk : K ∈ familyX 3 1)
    (hne : K ≠ ⊥) :
    ∃ (a b : ℕ) (σ : Equiv.Perm (Fin 3)), 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
      freq 0 K = density ({0,(a:ℤ),(a:ℤ)+b} : Finset ℤ) ∧
      ∀ w : Gamma 3, w ∈ K ↔ w.val (σ 2) * b = w.val (σ 0) * a := by
  letI := (model_free_iff K).mpr hk.1
  letI := gamma_quotient_fg K
  letI : Module.Finite ℤ (Gamma 3 ⧸ K) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have hr : Module.finrank ℤ (Gamma 3 ⧸ K) = Module.finrank ℤ ℤ := by
    rw [Module.finrank_self]
    have hh := model_rank (0 : Fin 3) K
    have hz : relationRank K ≠ 0 := fun h => hne (rank_zero_eq h)
    have := hk.2.2
    omega
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hr
  let s := fun i => e (quotientMark K 0 i)
  have hi : Function.Injective s := e.injective.comp ((quotientMark_injective_iff K 0).mpr hk.2.1)
  obtain ⟨σ,a,b,ha,hb,h₁,h₂⟩ := triple_sorted hi
  have hmap (w : Gamma 3) : e (QuotientAddGroup.mk' K w) =
      w.val (σ 2) * b - w.val (σ 0) * a := by
    rw [← triple_equation h₁ h₂, ← model_map K 0]
    change e (∑ i, w.val i • quotientMark K 0 i) = ∑ i, w.val i • s i
    rw [map_sum]
    exact sum_congr rfl (fun _ _ => map_zsmul e _ _)
  refine ⟨a,b,σ,ha,hb,?_,?_,?_⟩
  · obtain ⟨w,hw⟩ := (e.surjective.comp (QuotientAddGroup.mk'_surjective K)) 1
    have hc : IsCoprime (a:ℤ) (b:ℤ) := by
      refine ⟨-w.val (σ 0),w.val (σ 2),?_⟩
      rw [neg_mul, add_comm, ← sub_eq_add_neg, ← hmap]
      exact hw
    simpa using Int.isCoprime_iff_nat_coprime.mp hc
  · exact (freq_equiv_image 0 e.toAddEquiv).trans (triple_density h₁ h₂)
  · intro w
    rw [← sub_eq_zero, ← hmap, map_eq_zero_iff e e.injective]
    exact (QuotientAddGroup.eq_zero_iff _).symm

end CoveringTheory
