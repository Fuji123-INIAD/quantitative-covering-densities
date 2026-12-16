import CoveringTheory.TripleClassModel
import CoveringTheory.SingleRow

namespace CoveringTheory

theorem single_satTrunc {k : ℕ} {x : Gamma k}
    (hs : Saturated (AddSubgroup.zmultiples x)) (B : ℝ) :
    satTrunc B (AddSubgroup.zmultiples x) =
      if rowLength x ≤ B then AddSubgroup.zmultiples x else ⊥ := by
  split
  · rename_i h
    refine le_antisymm (satTrunc_le _ hs) ?_
    intro y hy
    obtain ⟨z,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    exact (satTrunc B _).zsmul_mem (short_sat _ _ ⟨AddSubgroup.mem_zmultiples _,h⟩) z
  · rename_i h
    apply le_bot_iff.mp
    apply satTrunc_le_of_short saturated_bot
    intro w hw
    by_contra hn
    exact h ((single_min hw.1 hn).trans hw.2)

def triplePrimitive (σ : Equiv.Perm (Fin 3)) (a b : ℕ) : Gamma 3 :=
  (b:ℤ) • root (σ 0) (σ 1) + (a:ℤ) • root (σ 2) (σ 1)

theorem triplePrimitive_coords (σ : Equiv.Perm (Fin 3)) (a b : ℕ) :
    (triplePrimitive σ a b).val (σ 0) = (b:ℤ) ∧
    (triplePrimitive σ a b).val (σ 1) = -(a:ℤ)-b ∧
    (triplePrimitive σ a b).val (σ 2) = (a:ℤ) := by
  simp [triplePrimitive, root, unitRow, smul_eq_mul]
  ring

theorem triplePrimitive_length (σ : Equiv.Perm (Fin 3)) (a b : ℕ) :
    rowLength (triplePrimitive σ a b) = Real.sqrt (2*((a:ℝ)^2 + a*b + (b:ℝ)^2)) := by
  obtain ⟨h₀,h₁,h₂⟩ := triplePrimitive_coords σ a b
  unfold rowLength sqLength
  rw [← Equiv.sum_comp σ, Fin.sum_univ_three, h₀, h₁, h₂]
  push_cast
  congr 1
  ring

theorem triplePrimitive_kernel {K : AddSubgroup (Gamma 3)} {σ : Equiv.Perm (Fin 3)}
    {a b : ℕ} (ha : 0 < a) (hc : Nat.Coprime a b)
    (he : ∀ w : Gamma 3, w ∈ K ↔ w.val (σ 2) * b = w.val (σ 0) * a) :
    K = AddSubgroup.zmultiples (triplePrimitive σ a b) := by
  obtain ⟨h₀,h₁,h₂⟩ := triplePrimitive_coords σ a b
  have hp : IsCoprime (a:ℤ) (b:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc)
  apply le_antisymm
  · intro w hw
    have h := (he w).mp hw
    have hd : (a:ℤ) ∣ w.val (σ 2) := by
      apply hp.dvd_of_dvd_mul_left
      rw [mul_comm, h]
      exact dvd_mul_left _ _
    obtain ⟨z,hz⟩ := hd
    have h₀' : z * (b:ℤ) = w.val (σ 0) := by
      apply mul_right_cancel₀ (show (a:ℤ) ≠ 0 from Nat.cast_ne_zero.mpr ha.ne')
      rw [← h, hz]
      ring
    have h₁' : z * (-(a:ℤ)-b) = w.val (σ 1) := by
      linear_combination -triple_coordinates σ w - h₀' + hz
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨z,Subtype.ext ?_⟩
    funext j
    obtain ⟨i,rfl⟩ := σ.surjective j
    change z * (triplePrimitive σ a b).val (σ i) = w.val (σ i)
    fin_cases i
    · exact (congrArg (z * ·) h₀).trans h₀'
    · exact (congrArg (z * ·) h₁).trans h₁'
    · exact (congrArg (z * ·) h₂).trans ((mul_comm _ _).trans hz.symm)
  · intro w hw
    obtain ⟨z,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
    apply K.zsmul_mem
    rw [he, h₀, h₂, mul_comm]

theorem triple_class_full {K : AddSubgroup (Gamma 3)} (hk : K ∈ familyX 3 1)
    (hne : K ≠ ⊥) :
    ∃ (a b : ℕ) (σ : Equiv.Perm (Fin 3)), 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
      freq 0 K = density ({0,(a:ℤ),(a:ℤ)+b} : Finset ℤ) ∧
      K = AddSubgroup.zmultiples (triplePrimitive σ a b) ∧
      ∀ B : ℝ, satTrunc B K = if Real.sqrt (2*((a:ℝ)^2 + a*b + (b:ℝ)^2)) ≤ B
        then K else ⊥ := by
  obtain ⟨a,b,σ,ha,hb,hc,hf,he⟩ := triple_model hk hne
  have heq := triplePrimitive_kernel ha hc he
  refine ⟨a,b,σ,ha,hb,hc,hf,heq,?_⟩
  intro B
  rw [heq, single_satTrunc (heq ▸ hk.1), triplePrimitive_length]

theorem triple_class {K : AddSubgroup (Gamma 3)} (hk : K ∈ familyX 3 1)
    (hne : K ≠ ⊥) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
      freq 0 K = density ({0,(a:ℤ),(a:ℤ)+b} : Finset ℤ) ∧
      ∀ B : ℝ, Real.sqrt (2*((a:ℝ)^2 + a*b + (b:ℝ)^2)) ≤ B → satTrunc B K = K := by
  obtain ⟨a,b,_,ha,hb,hc,hf,_,ht⟩ := triple_class_full hk hne
  exact ⟨a,b,ha,hb,hc,hf,fun B hB => (ht B).trans (if_pos hB)⟩

end CoveringTheory
