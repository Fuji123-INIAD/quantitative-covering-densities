import CoveringTheory.CompactOrder
import CoveringTheory.MembershipClosed
import CoveringTheory.ElementaryRadius

/-! REV3 B.1. Finite membership cylinders control the marked density. -/
namespace CoveringTheory
open Filter Topology Finset
attribute [local instance] membershipTopology

variable {k : ℕ} (b : Fin k)

theorem freq_le_one (K : AddSubgroup (Gamma k)) : freq b K ≤ 1 := by
  classical
  let P : AddSubgroup (Gamma k ⧸ K) := ⊤
  letI : Fintype ((Gamma k ⧸ K) ⧸ P) := Fintype.ofFinite _
  obtain ⟨s,hs⟩ := shape_nonempty b K
  apply csInf_le (fractions_bdd (shape b K))
  refine ⟨P,inferInstance,univ,fun _ => ⟨s,hs,mem_univ _⟩,?_⟩
  rw [card_univ, div_self (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

theorem freq_table_bound (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε)
    {K J : AddSubgroup (Gamma k)} (h : SameTable (elementarySteps k ε) K J) :
    dist (freq b J) (freq b K) ≤ ε := by
  have h' : SameTable (elementarySteps k ε) J K := fun a ha => (h a ha).symm
  rw [Real.dist_eq, abs_le]
  constructor
  · linarith only [table_compare b hk he h,
      mul_le_mul_of_nonneg_left (freq_le_one b J) he.le]
  · linarith only [table_compare b hk he h',
      mul_le_mul_of_nonneg_left (freq_le_one b K) he.le]

theorem freq_continuous (hk : 2 ≤ k) : Continuous (freq b) := by
  rw [continuous_iff_continuousAt]
  intro K
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht := half_pos he
  apply membership_nhds_of (words b (2 * elementarySteps k (ε/2)))
  intro J hJ
  exact (freq_table_bound b hk ht (K := K) (J := J)
    (fun a ha => hJ a ((mem_words b _ _).mpr ha))).trans_lt (half_lt_self he)

variable (hk : 2 ≤ k) {S : Set (AddSubgroup (Gamma k))}

include hk in
theorem freq_max (hs : S.Nonempty) : ∃ K ∈ S, ∀ J ∈ S, freq b J ≤ freq b K := by
  letI := membership_compact (Gamma k)
  exact order_max cone_open (fun _ _ h => freq_mono b h)
    (freq_continuous b hk).upperSemicontinuous hs

theorem freq_subtype_cone (K : S) : IsOpen (Set.Ici K) :=
  (cone_open K.val).preimage continuous_subtype_val

include hk in
theorem freq_antichain (hs : IsCompact S) (α : ℝ) :
    ∃! A : Set S, A.Finite ∧ IsAntichain (· ≤ ·) A ∧
      ∀ K : S, α ≤ freq b K.val ↔ ∃ J ∈ A, J ≤ K := by
  letI := isCompact_iff_compactSpace.mp hs
  have hc : Continuous (fun K : S => freq b K.val) :=
    (freq_continuous b hk).comp continuous_subtype_val
  exact order_antichain freq_subtype_cone (fun _ _ h => freq_mono b h)
    hc.upperSemicontinuous α

include hk in
theorem freq_gap (hs : IsCompact S) (α : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ K ∈ S, freq b K ∉ Set.Ioo (α-η) α := by
  letI := isCompact_iff_compactSpace.mp hs
  have hc : Continuous (fun K : S => freq b K.val) :=
    (freq_continuous b hk).comp continuous_subtype_val
  obtain ⟨η,hη,h⟩ := order_gap freq_subtype_cone (fun _ _ h => freq_mono b h)
    hc.upperSemicontinuous α
  exact ⟨η,hη,fun K hK => h ⟨K,hK⟩⟩

include hk in
theorem freq_reverse (S : Set (AddSubgroup (Gamma k))) :
    (freq b '' S).WellFoundedOn (· > ·) := by
  letI := membership_compact (Gamma k)
  exact (order_reverse cone_open (fun _ _ h => freq_mono b h)
    (freq_continuous b hk).upperSemicontinuous).subset (Set.image_subset_range _ _)

include hk in
theorem freq_spectrum (hs : IsCompact S) :
    (freq b '' S).Countable ∧ IsCompact (freq b '' S) ∧ (freq b '' S).WellFoundedOn (· > ·) := by
  letI := membership_countable k
  exact ⟨S.to_countable.image _, hs.image (freq_continuous b hk), freq_reverse b hk S⟩

end CoveringTheory
