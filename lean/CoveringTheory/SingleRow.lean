import CoveringTheory.ModelRank
import CoveringTheory.RadiusTest

namespace CoveringTheory
variable {k : ℕ} {x a : Gamma k}

theorem single_span (x : Gamma k) :
    rationalSpan (AddSubgroup.zmultiples x : Set (Gamma k)) =
      Submodule.span ℚ {ratRow x} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨z,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
    refine Submodule.mem_span_singleton.mpr ⟨(z : ℚ), ?_⟩
    change (z : ℚ) • ratRowHom k x = ratRowHom k (z • x)
    rw [map_zsmul,Int.cast_smul_eq_zsmul]
  · apply Submodule.span_le.mpr
    rintro _ rfl
    exact Submodule.subset_span ⟨_,AddSubgroup.mem_zmultiples x,rfl⟩

theorem single_rank (hx : x ≠ 0) : relationRank (AddSubgroup.zmultiples x) = 1 := by
  rw [relationRank,single_span]
  exact finrank_span_singleton (fun h => hx (ratRow_injective (h.trans ratRow_zero.symm)))

theorem single_saturated {i : Fin k} (hi : x.val i = 1) :
    Saturated (AddSubgroup.zmultiples x) := by
  intro a ha
  rw [mem_hull,single_span,Submodule.mem_span_singleton] at ha
  obtain ⟨q,hq⟩ := ha
  have he := congrFun hq i
  simp [ratRow,hi] at he
  apply AddSubgroup.mem_zmultiples_iff.mpr
  refine ⟨a.val i,ratRow_injective ?_⟩
  change ratRowHom k (a.val i • x) = ratRow a
  rw [map_zsmul,← Int.cast_smul_eq_zsmul ℚ,← he]
  exact hq

theorem single_min (ha : a ∈ AddSubgroup.zmultiples x) (hne : a ≠ 0) :
    rowLength x ≤ rowLength a := by
  obtain ⟨z,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
  have hz : z ≠ 0 := by
    rintro rfl
    exact hne (zero_smul _ _)
  have hz' : (1 : ℝ) ≤ |(z : ℝ)| := by
    have hpos : 0 < |z| := abs_pos.mpr hz
    exact_mod_cast (show (1 : ℤ) ≤ |z| by omega)
  have hm : rowVec (z • x) = (z : ℝ) • rowVec x := by
    change rowHom k (z • x) = (z : ℝ) • rowHom k x
    rw [map_zsmul,Int.cast_smul_eq_zsmul]
  rw [rowLength_eq_norm,rowLength_eq_norm,hm,norm_smul,Real.norm_eq_abs]
  exact le_mul_of_one_le_left (norm_nonneg _) hz'

theorem single_avoiding (hx : Real.sqrt 2 < rowLength x) :
    RootAvoiding (AddSubgroup.zmultiples x) := by
  intro i j h ha
  have hh := rowLength_root h
  have hn : root i j ≠ 0 := by
    intro he
    rw [he,rowLength_zero] at hh
    exact (by positivity : (0 : ℝ) < Real.sqrt 2).ne hh
  exact (not_le.mpr hx) ((single_min ha hn).trans_eq hh)

end CoveringTheory
