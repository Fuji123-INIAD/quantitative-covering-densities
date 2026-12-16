import CoveringTheory.Algorithms

namespace CoveringTheory
variable {k j : ℕ} {b : Fin k} {x : Bool} {e : ℚ}

theorem interval_constant (hk : 2 ≤ k) (he : 0 < e) {S T : RowTests k}
    (h : ∀ a ∈ tableRows b e, a ∈ presented x S ↔ a ∈ presented x T) :
    tableInterval b x e S = tableInterval b x e T := by
  have hp : 1 ≤ tableSteps k e := by
    rw [tableSteps_eq]
    have := steps_gt hk (show 0 < (e : ℝ)/2 by positivity)
    omega
  have ht : SameTable (tableSteps k e) (presented x S) (presented x T) :=
    fun a ha => h a ((mem_words b _ a).mpr ha)
  obtain ⟨hv,hw,hb⟩ := table_data b hp ht
  rw [tableInterval_eq,tableInterval_eq,hv,hw,hb]

theorem all_pattern_intervals (hk : 2 ≤ k) (he : 0 < e) {P : RowTests k}
    (hp : tableRows b e ⊆ P) {K : AddSubgroup (Gamma k)} (hK : K ∈ ambientFamily k x j) :
    ∃ S ∈ enumeratePatterns x j P, presented x S ≤ K ∧ matchesRows P S K ∧
      (tableInterval b x e S).2 - (tableInterval b x e S).1 ≤ e/2 ∧
      ∀ J, matchesRows P S J → freq b J ∈
        Set.Icc ((tableInterval b x e S).1 : ℝ) ((tableInterval b x e S).2 : ℝ) := by
  rw [enumeratePatterns_eq]
  obtain ⟨S,hS,hm,hl⟩ := full_cover P hK
  obtain ⟨_,hv,hs⟩ := full_sound hS
  obtain ⟨_,_,hw,hi⟩ := tableInterval_law b x hk e he S (ambient_iff.mp hv).2.1
  exact ⟨S,hS,hl,hm,hw,fun J hJ => hi J fun a ha => (hJ a (hp ha)).symm.trans (hs a (hp ha))⟩

theorem integer_spectrum (b : Fin k) (hk : 2 ≤ k) (hj : capOK k x j)
    (F : Finset (BranchCode k)) (he : 0 < e) :
    SpectrumLaw b false (constrained x j F) e (integerTable b x (spectrumAlgorithm b x j hj F e)) :=
  integer_table_law he (constrained_spectrum b hk hj F he)

end CoveringTheory
