import CoveringTheory.TripleInput
import CoveringTheory.TripleMax

namespace CoveringTheory
open Filter Topology

theorem product_triple_of_formula (hf : FKSFormula) {l q : ℕ} [NeZero l] [NeZero (3*l)]
    (hq : 3*l+2-3-l ≤ q) :
    1 / Real.sqrt l * Real.sqrt 2 ≤ liminf (fun ε => ε * radius (3*l) q ε) (𝓝[>] 0) := by
  have hk : 2 ≤ 3*l := by have := NeZero.pos l; omega
  obtain ⟨hi,lo⟩ := radius_scaled_bounded hk q
  apply (le_liminf_iff hi.isCoboundedUnder_ge lo).mpr
  intro y hy
  rw [one_div,inv_mul_eq_div] at hy
  filter_upwards [four_small,(triple_limit.div_const (Real.sqrt l)).eventually_const_lt hy]
    with ε h hlt
  have hl := (triple_max h.1 (by linarith [h.2])).1
  rw [mul_div_assoc] at hlt
  exact hlt.trans_le (mul_le_mul_of_nonneg_left (product_triple_lower hf hq h.1 hl) h.1.le)

def TripleClassified : Prop :=
  ∀ K : AddSubgroup (Gamma 3), K ∈ familyX 3 1 → K ≠ ⊥ →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ freq 0 K = density (tripleSet a b) ∧
      ∀ B : ℝ, Real.sqrt (2*((a:ℝ)^2 + a*b + (b:ℝ)^2)) ≤ B → satTrunc B K = K

theorem triple_good (hf : FKSFormula) (hclass : TripleClassified)
    {ε B : ℝ} (he : 0 < ε) (hb : 0 ≤ B)
    (hall : ∀ L ∈ tripleOffenders ε, tripleLength L ≤ B) : B ∈ goodRadii 3 1 ε := by
  refine ⟨hb,?_⟩
  intro K hk
  have hf0 := freq_mono (0 : Fin 3) (bot_le : ⊥ ≤ satTrunc B K)
  rw [freq_bot] at hf0
  norm_num at hf0
  by_cases h : ε < 3 * freq 0 K - 1
  · have hn : K ≠ ⊥ := by
      intro ht
      rw [ht,freq_bot] at h
      norm_num at h
      linarith
    obtain ⟨a,b,ha,hb,hc,heq,htr⟩ := hclass K hk hn
    rw [heq,hf a b ha hb hc] at h
    obtain ⟨L,hl,hh⟩ := triple_offender ha hb hc he h
    have ht := htr B (hh.trans (hall L hl))
    rw [ht] at hf0 ⊢
    nlinarith
  · nlinarith

theorem triple_large_of (hf : FKSFormula) (hclass : TripleClassified) {ε : ℝ}
    (he : 1/5 ≤ ε) : radius 3 1 ε = 0 := by
  have hp : 0 < ε := by linarith
  apply le_antisymm _ (radius_bounds _ _ _ (by decide) hp).1
  apply csInf_le (goodRadii_bdd 3 1 ε)
  exact triple_good hf hclass hp le_rfl (by simp [triple_no he])

theorem triple_small_of (hf : FKSFormula) (hclass : TripleClassified) {ε : ℝ}
    (he : 0 < ε) (hs : ε < 1/5) :
    radius 3 1 ε = tripleLength (sSup (tripleOffenders ε)) := by
  have hm := triple_max he hs
  apply le_antisymm _ (triple_lower hf he hm.1)
  exact csInf_le (goodRadii_bdd 3 1 ε) (triple_good hf hclass he (Real.sqrt_nonneg _)
    (fun _ h => tripleLength_mono h.1 (hm.2 h)))

theorem triple_limit_of (hf : FKSFormula) (hclass : TripleClassified) :
    Tendsto (fun ε => ε * radius 3 1 ε) (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
  apply triple_limit.congr'
  filter_upwards [four_small] with ε h
  rw [triple_small_of hf hclass h.1 (by linarith [h.2])]

end CoveringTheory
