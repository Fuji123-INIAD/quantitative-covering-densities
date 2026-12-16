import CoveringTheory.FKSAverage
import CoveringTheory.FKSLocal
import CoveringTheory.FKSUpper

namespace CoveringTheory
open Finset
variable {a b : ℕ}

theorem triple_card (ha : 0 < a) (hb : 0 < b) : (tripleSet a b).card = 3 := by
  have hn : (0:ℤ) ≠ a := by omega
  have hn' : (0:ℤ) ≠ (a:ℤ) + b := by omega
  have h : (a:ℤ) ≠ (a:ℤ) + b := by omega
  simp [tripleSet,hn,hn',h]

theorem fks_lower_two (ha : 0 < a) (hb : 0 < b) (hr : (2*a+b)%3 = 2) :
    tripleRatio a b ≤ density (tripleSet a b) := by
  apply le_csInf (fractions_nonempty ⟨0,by simp [tripleSet]⟩)
  rintro _ ⟨P,fi,c,hc,rfl⟩
  apply le_trans (min_le_left _ _)
  apply (div_le_div_iff₀ (by positivity : 0 < ((2*a+b : ℕ) : ℝ))
    (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  rw [mul_comm (c.card : ℝ)]
  exact_mod_cast fks_average _ _ hr hc (fks_local a b)

theorem fks_formula : FKSFormula := by
  intro a b ha hb hc
  apply le_antisymm (fks_upper ha hb hc)
  by_cases h : (2*a+b)%3 = 0
  · have lo := density_incidence (show (tripleSet a b).Nonempty from ⟨0,by simp [tripleSet]⟩)
    rw [triple_card ha hb] at lo
    norm_num at lo
    linarith [triple_ratio_zero ha hb h]
  by_cases hr : (2*a+b)%3 = 2
  · exact fks_lower_two ha hb hr
  rw [triple_reflect,triple_symm]
  exact fks_lower_two hb ha (by omega)

end CoveringTheory
