import CoveringTheory.MenuDecision
import CoveringTheory.IndependentPatterns
namespace CoveringTheory
open Finset
variable {k : ℕ} {b : Fin k} {x : Bool} {j : ℕ} {α : ℚ} {M : Finset (RowTests k)}
variable {r : IntervalData k}
attribute [local instance] membershipTopology

def gapTests (b : Fin k) (e : ℚ) (M : Finset (RowTests k)) :=
  tableRows b e ∪ M.biUnion id

def gapCheck (b : Fin k) (x : Bool) (j : ℕ) (α : ℚ) (M : Finset (RowTests k))
    (r : IntervalData k) (e : ℚ) : Bool :=
  decide (∀ S ∈ enumeratePatterns x j (gapTests b e M),
    readMenu x M S = true ∨ (r e S).2 ≤ α - e)

theorem menu_bits (hm : ExactMenu b x j α M) (e : ℚ) {K L : AddSubgroup (Gamma k)}
    (hk : K ∈ ambientFamily k x j) (hl : L ∈ ambientFamily k x j)
    (ht : ∀ a ∈ gapTests b e M, a ∈ K ↔ a ∈ L) :
    (α : ℝ) ≤ freq b K ↔ (α : ℝ) ≤ freq b L := by
  rw [hm.2.2 _ hk,hm.2.2 _ hl]
  refine exists_congr fun S => and_congr_right fun hs => ?_
  rw [presented_le (ambient_iff.mp hk).1,presented_le (ambient_iff.mp hl).1]
  exact forall_congr' fun a => forall_congr' fun ha =>
    ht a (mem_union_right _ (mem_biUnion.mpr ⟨S,hs,ha⟩))

theorem gapCheck_sound (hl : IntervalLaw b x r) (hm : ExactMenu b x j α M)
    {e : ℚ} (he : 0 < e) (h : gapCheck b x j α M r e = true) : LeftGap b x j α e := by
  rw [gapCheck,decide_eq_true_eq,enumeratePatterns_eq] at h
  refine ⟨he,?_⟩
  intro K hK hlow
  obtain ⟨S,hS,hmK,_⟩ := full_cover (gapTests b e M) hK
  obtain ⟨_,hs,hmS⟩ := full_sound hS
  have ht : ∀ a ∈ gapTests b e M, a ∈ K ↔ a ∈ presented x S :=
    fun a ha => (hmK a ha).symm.trans (hmS a ha)
  rcases h S hS with h | h
  · exact (not_le.mpr hlow ((menu_bits hm e hK hs ht).mpr ((readMenu_ok hm S hs).mp h))).elim
  · have hi := (hl e he S (ambient_iff.mp hs).2.1).2.2.2 K
      (fun a ha => ht a (mem_union_left _ ha))
    exact hi.2.trans (by exact_mod_cast h)

def gapPrecision (n : ℕ) : ℚ := (1/2 : ℚ)^n

theorem gapPrecision_pos (n : ℕ) : 0 < gapPrecision n := pow_pos (by norm_num) _

theorem gapCheck_stops (hk : 2 ≤ k) (hl : IntervalLaw b x r) (hm : ExactMenu b x j α M) :
    ∃ n, gapCheck b x j α M r (gapPrecision n) = true := by
  letI := membership_compact (Gamma k)
  have hc : IsCompact (ambientFamily k x j) := by
    cases x
    · exact (closed_Y k j).isCompact
    · exact (closed_X k j).isCompact
  obtain ⟨η,hη,hmiss⟩ := freq_gap b hk hc α
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (half_pos hη) (by norm_num : (1/2 : ℝ) < 1)
  let e := gapPrecision n
  have he : 0 < e := gapPrecision_pos _
  have hn' : (e : ℝ) < η/2 := by simpa [e,gapPrecision] using hn
  refine ⟨n,decide_eq_true ?_⟩
  rw [enumeratePatterns_eq]
  intro S hs
  have hv := (full_sound hs).2.1
  by_cases h : (α : ℝ) ≤ freq b (presented x S)
  · exact Or.inl ((readMenu_ok hm S hv).mpr h)
  right
  have hlow : freq b (presented x S) ≤ (α : ℝ) - η :=
    le_of_not_gt fun ht => hmiss _ hv ⟨ht,lt_of_not_ge h⟩
  have hr := (ambient_iff.mp hv).2.1
  have hw : ((r e S).2 : ℝ) - (r e S).1 ≤ (e : ℝ)/2 := by
    exact_mod_cast (hl e he S hr).2.2.1
  have hf := (interval_self hl he hr).1
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_sub]
  change ((r e S).2 : ℝ) ≤ (α : ℝ) - (e : ℝ)
  linarith

def gapOfMenu (hk : 2 ≤ k) (hl : IntervalLaw b x r) (hm : ExactMenu b x j α M) :
    {e : ℚ // LeftGap b x j α e} :=
  let h := gapCheck_stops hk hl hm
  ⟨gapPrecision (Nat.find h),gapCheck_sound hl hm (gapPrecision_pos _) (Nat.find_spec h)⟩

end CoveringTheory
