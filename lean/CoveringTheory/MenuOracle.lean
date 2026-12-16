import CoveringTheory.MenuApprox

/-! A left gap turns the approximate menu into an exact one. With a
threshold predicate, test all minimal candidates at successive dyadic
precisions until every candidate is high. The empty menu passes too. -/
namespace CoveringTheory
attribute [local instance] membershipTopology
variable {k : ℕ} {b : Fin k} {x : Bool} {j : ℕ} {r : IntervalData k}
  {M : Finset (RowTests k)} {α δ ε : ℚ} {f : RowTests k → Bool}

theorem approx_exact_of_gap (ha : ApproxMenu b x j α δ M) (hg : LeftGap b x j α δ) :
    ExactMenu b x j α M := by
  refine ⟨ha.1,ha.2.1,?_⟩
  intro K hK
  refine ⟨(ha.2.2 K hK).1, ?_⟩
  intro h
  exact le_of_not_gt (fun hl => (not_le.mpr ((ha.2.2 K hK).2 h)) (hg.2 K hK hl))

def menuOfGap (hl : IntervalLaw b x r) (hg : LeftGap b x j α δ) :
    {M : Finset (RowTests k) // ExactMenu b x j α M} :=
  ⟨approxMenu b x j r α δ, approx_exact_of_gap (approx_menu hl j α hg.1) hg⟩

theorem approx_exact_of_high (ha : ApproxMenu b x j α ε M) (hf : PredicateLaw b x j α f)
    (hs : ∀ S ∈ M, f S = true) : ExactMenu b x j α M := by
  refine ⟨ha.1,ha.2.1,?_⟩
  intro K hK
  refine ⟨(ha.2.2 K hK).1, ?_⟩
  rintro ⟨S,hS,hle⟩
  exact ((hf S (ha.1 S hS)).mp (hs S hS)).trans (freq_mono b hle)

def menuPrecision (n : ℕ) : ℚ := (1/2 : ℚ)^n

theorem menu_precision_pos (n : ℕ) : 0 < menuPrecision n := pow_pos (by norm_num) n

theorem menu_dyadic_gap (b : Fin k) (x : Bool) (j : ℕ) (α : ℚ) (hk : 2 ≤ k) :
    ∃ n, LeftGap b x j α (menuPrecision n) := by
  letI := membership_compact (Gamma k)
  have hs : IsCompact (ambientFamily k x j) := by
    cases x
    · exact (closed_Y k j).isCompact
    · exact (closed_X k j).isCompact
  obtain ⟨η,hη,hg⟩ := freq_gap b hk hs α
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hη (show (1/2 : ℝ) < 1 by norm_num)
  have he : (menuPrecision n : ℝ) < η := by
    simpa only [menuPrecision, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hn
  refine ⟨n,menu_precision_pos n,?_⟩
  intro K hK hlt
  by_contra! h
  exact hg K hK ⟨by linarith only [he,h], hlt⟩

theorem menu_trial_exists (hk : 2 ≤ k) (hl : IntervalLaw b x r) (hf : PredicateLaw b x j α f) :
    ∃ n, ∀ S ∈ approxMenu b x j r α (menuPrecision n), f S = true := by
  obtain ⟨n,hg⟩ := menu_dyadic_gap b x j α hk
  have hm := approx_exact_of_gap (approx_menu hl j α hg.1) hg
  refine ⟨n,?_⟩
  intro S hS
  have hs := hm.1 S hS
  exact (hf S hs).mpr ((hm.2.2 _ hs).mpr ⟨S,hS,le_rfl⟩)

def menuOfPredicate (hk : 2 ≤ k) (hl : IntervalLaw b x r) (hf : PredicateLaw b x j α f) :
    {M : Finset (RowTests k) // ExactMenu b x j α M} :=
  let h := menu_trial_exists hk hl hf
  let n := Nat.find h
  ⟨approxMenu b x j r α (menuPrecision n),
    approx_exact_of_high (approx_menu hl j α (menu_precision_pos n)) hf (Nat.find_spec h)⟩

end CoveringTheory
