import CoveringTheory.Configuration
import CoveringTheory.PrimeRow
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace CoveringTheory
open Finset

def tripleMarks (b : ℕ) : Fin 3 → ℤ := ![0,1,(b:ℤ)]

theorem tripleMarks_image (b : ℕ) : univ.image (tripleMarks b) = {0,1,(b:ℤ)} := by
  have h : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  rw [h]
  simp [tripleMarks]

theorem tripleMarks_ker (b : ℕ) :
    (configMap (tripleMarks b)).ker = primeKer 3 b := by
  ext x
  rw [primeKer,AddSubgroup.mem_zmultiples_iff,AddMonoidHom.mem_ker]
  have hh : configMap (tripleMarks b) (primeRow 3 b) = 0 := by
    rw [primeRow,map_sub,map_nsmul,config_root,config_root]
    simp [tripleMarks]
  constructor
  · intro he
    have hz : ∑ i, x.val i = 0 := x.property
    change (∑ i, x.val i • tripleMarks b i) = 0 at he
    simp [Fin.sum_univ_succ,tripleMarks] at he hz
    refine ⟨x.val 2,Subtype.ext ?_⟩
    funext i
    change x.val 2 * (primeRow 3 b).val i = x.val i
    fin_cases i <;> simp [primeRow_val,unitRow] <;> linarith
  · rintro ⟨z,rfl⟩
    rw [map_zsmul,hh,smul_zero]

theorem tripleWitness_freq {L : ℕ} (hl : 5 ≤ L) :
    freq 0 (primeKer 3 (L-1)) = density ({0,1,(1:ℤ)+(L-2:ℕ)} : Finset ℤ) := by
  letI : AddGroup.FG ℤ := Module.Finite.iff_addGroup_fg.mp inferInstance
  rw [← tripleMarks_ker, config_density, tripleMarks_image]
  have he : ((L-1:ℕ) : ℤ) = 1 + (L-2:ℕ) := by omega
  rw [he]

theorem tripleWitness_length {L : ℕ} (hl : 5 ≤ L) :
    rowLength (primeRow 3 (L-1)) = Real.sqrt (2*(L:ℝ)^2 - 6*L + 6) := by
  rw [primeRow_length (by decide),Nat.cast_sub (by omega : 1 ≤ L),Nat.cast_one]
  congr 1
  ring

end CoveringTheory
