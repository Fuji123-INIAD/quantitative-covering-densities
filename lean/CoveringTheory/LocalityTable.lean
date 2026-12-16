import CoveringTheory.FiniteTable
import CoveringTheory.MarkedWindow

namespace CoveringTheory
open Finset
open scoped Pointwise Classical
variable {k : ℕ} (base : Fin k) {K J : AddSubgroup (Gamma k)}

def SameTable (t : ℕ) (K J : AddSubgroup (Gamma k)) :=
  ∀ a ∈ rootBall k (2*t), a ∈ K ↔ a ∈ J

theorem words_difference {t : ℕ} {a b : Gamma k}
    (ha : a ∈ words base t) (hb : b ∈ words base t) :
    a-b ∈ rootBall k (2*t) := by
  have ha' : l1Length a ≤ 2*t := (mem_words base t a).mp ha
  have hb' : l1Length b ≤ 2*t := (mem_words base t b).mp hb
  have h : l1Length (a-b) ≤ l1Length a + l1Length b := by
    unfold l1Length
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    change (a.val i - b.val i).natAbs ≤ _
    omega
  change l1Length (a-b) ≤ 2*(2*t)
  omega

theorem fibres_of_table {t : ℕ} (h : SameTable t K J) :
    SameFibres (words base t) (QuotientAddGroup.mk' K) (QuotientAddGroup.mk' J) := by
  intro a ha b hb
  rw [quotient_eq,quotient_eq]
  exact h _ (words_difference base ha hb)

def demandRows (base : Fin k) (t : ℕ) := words base (t-1) + marks base

theorem demandRows_sub (t : ℕ) (ht : 1 ≤ t) :
    demandRows base t - marks base = words base t := by
  cases t with
  | zero => omega
  | succ n => rw [demandRows, Nat.add_sub_cancel, words]

theorem row_inclusions (t : ℕ) (ht : 1 ≤ t) :
    words base (t-1) ⊆ demandRows base t ∧ demandRows base t ⊆ words base t := by
  have hz : (0 : Gamma k) ∈ marks base := by
    apply mem_image.mpr
    refine ⟨base,mem_univ _,?_⟩
    apply Subtype.ext
    exact sub_self (unitRow base)
  constructor
  · intro a ha
    exact mem_add.mpr ⟨a,ha,0,hz,add_zero _⟩
  · intro x hx
    rw [← demandRows_sub base t ht]
    exact mem_sub.mpr ⟨x,hx,0,hz,sub_zero _⟩

theorem demand_image (K : AddSubgroup (Gamma k)) (t : ℕ) :
    (demandRows base t).image (QuotientAddGroup.mk' K) = demands base K t := by
  rw [demandRows, image_add]
  rfl

/-- Simultaneous transport on inner points, demands and candidates. -/
theorem table_equivalence {t : ℕ} (ht : 1 ≤ t) (h : SameTable t K J) :
    ∃ f : (Gamma k ⧸ K) → (Gamma k ⧸ J),
      Set.BijOn f ↑(layer base K (t-1)) ↑(layer base J (t-1)) ∧
      Set.BijOn f ↑(demands base K t) ↑(demands base J t) ∧
      Set.BijOn f ↑(layer base K t) ↑(layer base J t) ∧
      ∀ x ∈ demands base K t, ∀ y ∈ layer base K t,
        x-y ∈ shape base K ↔ f x - f y ∈ shape base J := by
  have hf := fibres_of_table base h
  obtain ⟨f,he⟩ := recode_exists hf
  obtain ⟨hi,hd⟩ := row_inclusions base t ht
  rw [← demand_image, ← demand_image]
  refine ⟨f,recode_bij hf he (hi.trans hd), recode_bij hf he hd,
    recode_bij hf he (Finset.Subset.refl _), ?_⟩
  intro x hx y hy
  exact recode_incidence hf he hd (by rw [demandRows_sub base t ht]) hx hy

theorem table_data {t : ℕ} (ht : 1 ≤ t) (h : SameTable t K J) :
    volume base K (t-1) = volume base J (t-1) ∧
    volume base K t = volume base J t ∧ winCount base K t = winCount base J t := by
  have hf := fibres_of_table base h
  obtain ⟨hi,hd⟩ := row_inclusions base t ht
  refine ⟨recode_card hf (hi.trans hd),recode_card hf (Finset.Subset.refl _),?_⟩
  rw [winCount,winCount,← demand_image,← demand_image]
  exact table_window hf hd (demandRows_sub base t ht)
    ⟨_,mem_image_of_mem _ (mem_univ base)⟩

end CoveringTheory
