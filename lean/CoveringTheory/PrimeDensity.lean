import CoveringTheory.PrimeCount
import CoveringTheory.PrimeRow

namespace CoveringTheory
open Finset
open scoped Classical

def primeC (p : ℕ) := Nat.choose (2*p-2) (p-1)

theorem primeC_pos (p : ℕ) : 0 < primeC p :=
  Nat.choose_pos (by omega)

variable {p n : ℕ} [NeZero p]

theorem prime_density (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 1 ≤ n) :
    2 / ((p:ℝ) * primeC p * n + (2*p-2)) ≤ p * freq 0 (primeKer p (p*n)) - 1 := by
  let K := primeKer p (p*n)
  let d : ℝ := (p:ℝ) * primeC p * n + (2*p-2)
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp3
  have hp0 : (0:ℝ) < p := by linarith
  have hd : 0 < d := add_pos_of_nonneg_of_pos (by positivity) (by linarith)
  rw [le_sub_iff_add_le,mul_comm (p:ℝ) (freq _ _),← div_le_iff₀ hp0]
  apply le_csInf (fractions_nonempty (shape_nonempty 0 K))
  rintro _ ⟨P,fi,c,hc,rfl⟩
  let f := QuotientAddGroup.mk' P
  let A := f ∘ quotientMark K 0
  have h0 : A 0 = 0 := by
    have h : root (0 : Fin p) 0 = 0 := Subtype.ext (sub_self _)
    change f (QuotientAddGroup.mk' K (root 0 0)) = 0
    rw [h,map_zero,map_zero]
  have h2 : A 2 = (p*n) • A 1 := by
    simp only [A,Function.comp_apply,K,primeKer_relation,map_nsmul]
  have hcov (t) : ∃ i, t - A i ∈ c := by
    obtain ⟨s,hs,ht⟩ := hc t
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨i,ht⟩
  have h := prime_count hp hp3 hn A c h0 h2 hcov
  have hh : 2 * (Fintype.card ((Gamma p ⧸ K) ⧸ P) : ℝ) ≤
      d * (p * (c.card:ℝ) - Fintype.card ((Gamma p ⧸ K) ⧸ P)) := by
    unfold d primeC
    rw [mul_right_comm (p:ℝ),← add_sub_assoc]
    exact h
  rw [div_le_div_iff₀ hp0 (Nat.cast_pos.mpr Fintype.card_pos),add_mul,one_mul,
    ← le_sub_iff_add_le,div_mul_eq_mul_div,div_le_iff₀ hd]
  linarith only [hh]

end CoveringTheory
