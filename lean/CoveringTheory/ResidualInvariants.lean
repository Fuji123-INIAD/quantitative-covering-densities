import CoveringTheory.KernelStep
import CoveringTheory.RealHull

namespace CoveringTheory
open scoped RealInnerProductSpace

variable {k : ℕ}

theorem gs_preserve (Q : Gamma k →+ RowSpace k) {g v : RowSpace k}
    (h : ∀ x, ⟪Q x,v⟫ = 0) (hg : ⟪g,v⟫ = 0) (x : Gamma k) :
    ⟪gsStep Q g x,v⟫ = 0 := by
  rw [gsStep_apply,inner_sub_left,real_inner_smul_left,h,hg,mul_zero,sub_zero]

theorem round_preserves_new (Q : Gamma k →+ RowSpace k) (g : RowSpace k)
    {x z : Gamma k} (h : Q x = Q z) :
    gsCoeff (Q x) g = gsCoeff (Q z) g ∧ gsStep Q g x = gsStep Q g z := by
  rw [gsStep_apply,gsStep_apply,h]
  exact ⟨rfl,rfl⟩

theorem saturated_residual {J K : AddSubgroup (Gamma k)} (h : J ≤ K) (hk : Saturated K)
    (x : Gamma k ⧸ J) (n : ℕ) (hn : 0 < n)
    (hx : n • x ∈ K.map (QuotientAddGroup.mk' J)) : x ∈ K.map (QuotientAddGroup.mk' J) := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective J x
  rw [← map_nsmul] at hx
  obtain ⟨z,hz,he⟩ := hx
  have hs := h ((quotient_eq _ _ _).mp he)
  have hny : n • y ∈ K := by simpa using K.sub_mem hz hs
  exact ⟨y,(saturated_iff_nsmul K).mp hk y n hn hny,rfl⟩

theorem step_real_kernel {Q : Gamma k →+ RowSpace k} {z x : Gamma k}
    (hq : ∀ y, RatVec (Q y)) (hz : Q z ≠ 0) :
    x ∈ (gsStep Q (Q z)).ker ↔
    rowVec x ∈ Submodule.span ℝ (rowVec '' insert z (Q.ker : Set (Gamma k))) := by
  rw [step_kernel hq hz,mem_hull_iff_real]

end CoveringTheory
