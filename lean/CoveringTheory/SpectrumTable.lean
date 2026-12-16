import CoveringTheory.IntervalSpec
import CoveringTheory.Solutions
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! REV3 C.2. Each entry stores a constrained realizer alongside the
two rational endpoints. The finite search uses the full table. -/
namespace CoveringTheory
open Finset

abbrev SpectrumData (k : ℕ) := Finset (RowTests k × ℚ × ℚ)

variable {k j : ℕ} {b : Fin k} {x : Bool} {r : IntervalData k} {e : ℚ}
  {D : Set (AddSubgroup (Gamma k))} {T : SpectrumData k}

def spectrumTable (b : Fin k) (x : Bool) (j : ℕ) (hj : capOK k x j)
    (F : Finset (BranchCode k)) (e : ℚ) (r : IntervalData k) : SpectrumData k :=
  (solutions x j hj (tableRows b e) F).image fun Q => (Q,r e Q)

def spectrumUnion (T : SpectrumData k) : Set ℝ :=
  ⋃ p ∈ T, Set.Icc (p.2.1 : ℝ) (p.2.2 : ℝ)

def SpectrumApprox (U A : Set ℝ) (e : ℚ) : Prop :=
  A ⊆ U ∧ (∀ y ∈ U, ∃ z ∈ A, dist y z ≤ (e:ℝ)/2) ∧
    Metric.hausdorffDist A U ≤ (e:ℝ)/2 ∧ Metric.hausdorffDist A U < (e:ℝ)

def SpectrumLaw (b : Fin k) (x : Bool) (D : Set (AddSubgroup (Gamma k)))
    (e : ℚ) (T : SpectrumData k) : Prop :=
  (T = ∅ ↔ D = ∅) ∧
  (∀ p ∈ T, presented x p.1 ∈ D ∧ (1:ℚ)/k ≤ p.2.1 ∧ p.2.2 ≤ 1 ∧
    p.2.2 - p.2.1 ≤ e/2 ∧ freq b (presented x p.1) ∈ Set.Icc (p.2.1 : ℝ) (p.2.2 : ℝ)) ∧
  SpectrumApprox (spectrumUnion T) (freq b '' D) e ∧
  SpectrumApprox (spectrumUnion T) (closure (freq b '' D)) e

theorem spectrum_approx {A U : Set ℝ} (he : 0 < e) (ha : A ⊆ U)
    (hu : ∀ y ∈ U, ∃ z ∈ A, dist y z ≤ (e:ℝ)/2) : SpectrumApprox U A e := by
  have hp : (0:ℝ) < e := by exact_mod_cast he
  have hd : Metric.hausdorffDist A U ≤ (e:ℝ)/2 :=
    Metric.hausdorffDist_le_of_mem_dist (half_pos hp).le
      (fun y hy => ⟨y,ha hy,by rw [dist_self]; exact (half_pos hp).le⟩) hu
  exact ⟨ha,hu,hd,hd.trans_lt (half_lt_self hp)⟩

theorem spectrum_law (he : 0 < e)
    (hs : ∀ p ∈ T, presented x p.1 ∈ D ∧ (1:ℚ)/k ≤ p.2.1 ∧ p.2.2 ≤ 1 ∧
      p.2.2 - p.2.1 ≤ e/2 ∧ freq b (presented x p.1) ∈ Set.Icc (p.2.1 : ℝ) (p.2.2 : ℝ))
    (hc : freq b '' D ⊆ spectrumUnion T) : SpectrumLaw b x D e T := by
  have ht : ∀ y ∈ spectrumUnion T, ∃ z ∈ freq b '' D, dist y z ≤ (e:ℝ)/2 := by
    intro y hy
    obtain ⟨p,hp,hy₁,hy₂⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨hk,_,_,hw,h₁,h₂⟩ := hs p hp
    have hl : (p.2.2:ℝ) - p.2.1 ≤ (e:ℝ)/2 := by exact_mod_cast hw
    refine ⟨_,⟨_,hk,rfl⟩,?_⟩
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have hcl : IsClosed (spectrumUnion T) := isClosed_biUnion_finset (fun _ _ => isClosed_Icc)
  refine ⟨?_,hs,spectrum_approx he hc ht,spectrum_approx he (closure_minimal hc hcl) ?_⟩
  · constructor
    · intro h
      ext K
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hk
      obtain ⟨p,hp,_⟩ := Set.mem_iUnion₂.mp (hc ⟨K,hk,rfl⟩)
      simp [h] at hp
    · intro h
      ext p
      simp only [Finset.not_mem_empty, iff_false]
      intro hp
      have hm := (hs p hp).1
      simp [h] at hm
  · intro y hy
    obtain ⟨z,hz,hd⟩ := ht y hy
    exact ⟨z,subset_closure hz,hd⟩

theorem spectrum_table (hl : IntervalLaw b x r) (hj : capOK k x j)
    (F : Finset (BranchCode k)) (he : 0 < e) :
    SpectrumLaw b x (constrained x j F) e (spectrumTable b x j hj F e r) := by
  apply spectrum_law he
  · intro p hp
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hp
    have h := solutions_sound hj hQ
    have ha := (ambient_iff.mp (constrained_ambient h)).2.1
    obtain ⟨h₁,h₂,hw,_⟩ := hl e he Q ha
    exact ⟨h,h₁,h₂,hw,interval_self hl he ha⟩
  · rintro _ ⟨K,hK,rfl⟩
    obtain ⟨Q,hQ,hc⟩ := solutions_cover hj (tableRows b e) hK
    have ha := (ambient_iff.mp (constrained_ambient (solutions_sound hj hQ))).2.1
    exact Set.mem_iUnion₂.mpr ⟨(Q,r e Q),mem_image_of_mem (fun q => (q,r e q)) hQ,
      (hl e he Q ha).2.2.2 K hc⟩

/-- The first interval encloses the infimum and the second the supremum. -/
def spectrumBounds (T : SpectrumData k) (hT : T.Nonempty) : (ℚ × ℚ) × (ℚ × ℚ) :=
  ((T.inf' hT (fun p => p.2.1), T.inf' hT (fun p => p.2.2)),
    (T.sup' hT (fun p => p.2.1), T.sup' hT (fun p => p.2.2)))

def SpectrumEncloses (A : Set ℝ) (e : ℚ) (P : (ℚ × ℚ) × (ℚ × ℚ)) : Prop :=
  sInf A ∈ Set.Icc (P.1.1 : ℝ) (P.1.2 : ℝ) ∧ P.1.2 - P.1.1 ≤ e/2 ∧
  sSup A ∈ Set.Icc (P.2.1 : ℝ) (P.2.2 : ℝ) ∧ P.2.2 - P.2.1 ≤ e/2

theorem spectrum_bounds_of (h : SpectrumLaw b x D e T) (hT : T.Nonempty)
    {A : Set ℝ} (ha : freq b '' D ⊆ A) (hc : A ⊆ spectrumUnion T) :
    SpectrumEncloses A e (spectrumBounds T hT) := by
  let lo := fun p : RowTests k × ℚ × ℚ => p.2.1
  let hi := fun p : RowTests k × ℚ × ℚ => p.2.2
  have hl (y : ℝ) (hy : y ∈ A) : ((T.inf' hT lo : ℚ) : ℝ) ≤ y := by
    obtain ⟨p,hp,hp₁,_⟩ := Set.mem_iUnion₂.mp (hc hy)
    exact le_trans (Rat.cast_le.mpr (inf'_le lo hp)) hp₁
  have hu (y : ℝ) (hy : y ∈ A) : y ≤ ((T.sup' hT hi : ℚ) : ℝ) := by
    obtain ⟨p,hp,_,hp₂⟩ := Set.mem_iUnion₂.mp (hc hy)
    exact hp₂.trans (Rat.cast_le.mpr (le_sup' hi hp))
  have hb : BddBelow A := ⟨_,fun _ hy => hl _ hy⟩
  have ht : BddAbove A := ⟨_,fun _ hy => hu _ hy⟩
  have realizer (p) (hp : p ∈ T) : freq b (presented x p.1) ∈ A :=
    ha ⟨_,(h.2.1 p hp).1,rfl⟩
  obtain ⟨p,hp,hp'⟩ := exists_mem_eq_inf' hT hi
  obtain ⟨q,hq,hq'⟩ := exists_mem_eq_sup' hT lo
  have hn : A.Nonempty := ⟨_,realizer p hp⟩
  refine ⟨⟨le_csInf hn hl,?_⟩,?_,⟨?_,csSup_le hn hu⟩,?_⟩
  · change sInf A ≤ ((T.inf' hT hi : ℚ) : ℝ)
    rw [hp']
    exact (csInf_le hb (realizer p hp)).trans (h.2.1 p hp).2.2.2.2.2
  · obtain ⟨a,ha,ha'⟩ := exists_mem_eq_inf' hT lo
    change T.inf' hT hi - T.inf' hT lo ≤ _
    rw [ha']
    exact (sub_le_sub_right (inf'_le hi ha) (lo a)).trans (h.2.1 a ha).2.2.2.1
  · change ((T.sup' hT lo : ℚ) : ℝ) ≤ sSup A
    rw [hq']
    exact (h.2.1 q hq).2.2.2.2.1.trans (le_csSup ht (realizer q hq))
  · obtain ⟨a,ha,ha'⟩ := exists_mem_eq_sup' hT hi
    change T.sup' hT hi - T.sup' hT lo ≤ _
    rw [ha']
    exact (sub_le_sub_left (le_sup' lo ha) (hi a)).trans (h.2.1 a ha).2.2.2.1

theorem spectrum_bounds (h : SpectrumLaw b x D e T) (hT : T.Nonempty) :
    SpectrumEncloses (freq b '' D) e (spectrumBounds T hT) ∧
    SpectrumEncloses (closure (freq b '' D)) e (spectrumBounds T hT) :=
  ⟨spectrum_bounds_of h hT Set.Subset.rfl h.2.2.1.1,
    spectrum_bounds_of h hT subset_closure h.2.2.2.1⟩

end CoveringTheory
