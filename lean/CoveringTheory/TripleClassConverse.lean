import CoveringTheory.TripleClass
import Mathlib.Data.Matrix.Notation

namespace CoveringTheory

/-- Every coprime pair occurs, with the identity labelling in increasing order. -/
theorem triple_converse {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : Nat.Coprime a b) :
    ∃ K ∈ familyX 3 1, relationRank K = 1 ∧
      freq 0 K = density ({0,(a:ℤ),(a:ℤ)+b} : Finset ℤ) ∧
      K = AddSubgroup.zmultiples (triplePrimitive (Equiv.refl _) a b) ∧
      ∀ B : ℝ, satTrunc B K = if Real.sqrt (2*((a:ℝ)^2 + a*b + (b:ℝ)^2)) ≤ B
        then K else ⊥ := by
  let s : Fin 3 → ℤ := ![0,(a:ℤ),(a:ℤ)+b]
  let σ := Equiv.refl (Fin 3)
  have h₁ : s (σ 1) = s (σ 0) + a := by simp [s,σ]
  have h₂ : s (σ 2) = s (σ 0) + a + b := by simp [s,σ]
  have hi : Function.Injective s := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [s] <;> omega
  have he : (configMap s).ker = AddSubgroup.zmultiples (triplePrimitive σ a b) := by
    apply triplePrimitive_kernel ha hc
    intro w
    rw [AddMonoidHom.mem_ker, triple_equation h₁ h₂, sub_eq_zero]
  have hr : relationRank (configMap s).ker = 1 := by
    rw [he]
    apply single_rank
    intro h
    have hz := (triplePrimitive_coords σ a b).2.2
    rw [h] at hz
    exact (Nat.cast_ne_zero.mpr ha.ne' : (a:ℤ) ≠ 0) hz.symm
  refine ⟨_,⟨config_saturated s,(config_injective s).mp hi,hr.le⟩,hr,?_,he,?_⟩
  · letI : AddGroup.FG ℤ := Module.Finite.iff_addGroup_fg.mp inferInstance
    exact (config_density s 0).trans (triple_density h₁ h₂)
  · intro B
    rw [he, single_satTrunc (he ▸ config_saturated s), triplePrimitive_length]

end CoveringTheory
