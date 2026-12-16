import CoveringTheory.LocalityTable
import CoveringTheory.Truncation
import CoveringTheory.RadiusArithmetic

namespace CoveringTheory
variable {k : ℕ} (base : Fin k) {K J : AddSubgroup (Gamma k)} {ε B : ℝ}

/-- REV3 loc:interval, valid even if marks coincide. -/
theorem elementary_interval (K : AddSubgroup (Gamma k)) (t : ℕ) (ht : k - 1 < t) :
    ((winCount base K t : ℝ) / volume base K t ≤ freq base K ∧
     freq base K ≤ (winCount base K t : ℝ) / volume base K (t-1)) ∧
    (volume base K t : ℝ) / volume base K (t-1) ≤
      (t : ℝ) / ((t : ℝ) - ((k-1 : ℕ) : ℝ)) :=
  ⟨marked_interval base K t (by omega),growth_ratio base K t ht⟩

theorem table_compare (hk : 2 ≤ k) (he : 0 < ε)
    (h : SameTable (elementarySteps k ε) K J) : freq base K ≤ (1+ε)*freq base J := by
  let t := elementarySteps k ε
  have ht : k-1 < t := steps_gt hk he
  obtain ⟨_,hu,hb⟩ := table_data base (by omega : 1 ≤ t) h
  have hl := (marked_interval base J t (by omega)).1
  rw [← hb, ← hu] at hl
  exact interval_compare (volume_pos base K t) (volume_pos base K (t-1))
    hl (marked_interval base K t (by omega)).2 ((growth_ratio base K t ht).trans (steps_ratio hk he))

theorem local_compare (hk : 2 ≤ k) (he : 0 < ε) (hB : elementaryBound k ε ≤ B)
    (h : ∀ a, rowLength a ≤ B → (a ∈ K ↔ a ∈ J)) :
    freq base K ≤ (1+ε)*freq base J :=
  table_compare base hk he (fun a ha => h a ((ball_length _ ha).trans hB))

theorem truncation_compare (hk : 2 ≤ k) (he : 0 < ε) (hB : elementaryBound k ε ≤ B)
    (h : J ≤ K) (hs : shortRows B K ⊆ J) :
    freq base J ≤ freq base K ∧ freq base K ≤ (1+ε)*freq base J :=
  ⟨freq_mono base h, local_compare base hk he hB
    (fun _ ha => ⟨fun hm => hs ⟨hm,ha⟩,fun hm => h hm⟩)⟩

/-- REV3 loc:elementary, integer generation. -/
theorem elementary_int (K : AddSubgroup (Gamma k)) (hk : 2 ≤ k) (he : 0 < ε)
    (hB : elementaryBound k ε ≤ B) :
    freq base (intTrunc B K) ≤ freq base K ∧ freq base K ≤ (1+ε)*freq base (intTrunc B K) :=
  truncation_compare base hk he hB (intTrunc_le B K) (short_int B K)

/-- REV3 loc:elementary, rational saturation. -/
theorem elementary_sat (hs : Saturated K) (hk : 2 ≤ k) (he : 0 < ε)
    (hB : elementaryBound k ε ≤ B) :
    freq base (satTrunc B K) ≤ freq base K ∧ freq base K ≤ (1+ε)*freq base (satTrunc B K) :=
  truncation_compare base hk he hB (satTrunc_le B hs) (short_sat B K)

def familyY (k j : ℕ) : Set (AddSubgroup (Gamma k)) :=
  {K | RootAvoiding K ∧ relationRank K ≤ j}

def familyX (k q : ℕ) : Set (AddSubgroup (Gamma k)) :=
  {K | Saturated K ∧ K ∈ familyY k q}

variable (k q : ℕ) [NeZero k] (ε : ℝ)

def goodRadii : Set ℝ :=
  {B | 0 ≤ B ∧ ∀ K ∈ familyX k q, freq 0 K ≤ (1+ε)*freq 0 (satTrunc B K)}

def goodIntRadii : Set ℝ :=
  {B | 0 ≤ B ∧ ∀ K ∈ familyY k q, freq 0 K ≤ (1+ε)*freq 0 (intTrunc B K)}

noncomputable def radius : ℝ := sInf (goodRadii k q ε)

noncomputable def intRadius : ℝ := sInf (goodIntRadii k q ε)

theorem goodRadii_bdd : BddBelow (goodRadii k q ε) := ⟨0,fun _ h => h.1⟩

theorem goodIntRadii_bdd : BddBelow (goodIntRadii k q ε) := ⟨0,fun _ h => h.1⟩

theorem goodRadii_elementary (hk : 2 ≤ k) (he : 0 < ε) :
    elementaryBound k ε ∈ goodRadii k q ε :=
  ⟨bound_nonneg k ε,fun _ hK => (elementary_sat 0 hK.1 hk he le_rfl).2⟩

theorem goodIntRadii_elementary (hk : 2 ≤ k) (he : 0 < ε) :
    elementaryBound k ε ∈ goodIntRadii k q ε :=
  ⟨bound_nonneg k ε,fun K _ => (elementary_int 0 K hk he le_rfl).2⟩

theorem radius_bounds (hk : 2 ≤ k) (he : 0 < ε) :
    0 ≤ radius k q ε ∧ radius k q ε ≤ elementaryBound k ε := by
  have h := goodRadii_elementary k q ε hk he
  exact ⟨le_csInf ⟨_,h⟩ fun _ h' => h'.1, csInf_le (goodRadii_bdd k q ε) h⟩

theorem intRadius_bounds (hk : 2 ≤ k) (he : 0 < ε) :
    0 ≤ intRadius k q ε ∧ intRadius k q ε ≤ elementaryBound k ε := by
  have h := goodIntRadii_elementary k q ε hk he
  exact ⟨le_csInf ⟨_,h⟩ fun _ h' => h'.1, csInf_le (goodIntRadii_bdd k q ε) h⟩

theorem radius_lower (hk : 2 ≤ k) (he : 0 < ε) {D : ℝ}
    (h : ∀ B ∈ goodRadii k q ε, D ≤ B) : D ≤ radius k q ε :=
  le_csInf ⟨_,goodRadii_elementary k q ε hk he⟩ h

theorem intRadius_lower (hk : 2 ≤ k) (he : 0 < ε) {D : ℝ}
    (h : ∀ B ∈ goodIntRadii k q ε, D ≤ B) : D ≤ intRadius k q ε :=
  le_csInf ⟨_,goodIntRadii_elementary k q ε hk he⟩ h

end CoveringTheory
