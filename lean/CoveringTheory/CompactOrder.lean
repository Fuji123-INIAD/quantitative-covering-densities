import Mathlib.Data.Fintype.Order
import Mathlib.Order.Antichain
import Mathlib.Order.WellFoundedSet
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.Semicontinuous
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-! REV3 B.1. Open principal upper sets and thresholds on a compact space.
The topology need not be the order topology. -/
namespace CoveringTheory

section
variable {X : Type*} [PartialOrder X] [TopologicalSpace X] {g : X → ℝ}

theorem order_lower (ho : ∀ x : X, IsOpen (Set.Ici x)) (hg : Monotone g) :
    LowerSemicontinuous g := by
  intro x a hx
  exact Filter.mem_of_superset ((ho x).mem_nhds (Set.mem_Ici.mpr le_rfl))
    fun y hy => hx.trans_le (hg hy)

theorem order_continuous (ho : ∀ x : X, IsOpen (Set.Ici x))
    (hg : Monotone g) (hu : UpperSemicontinuous g) : Continuous g :=
  continuous_iff_lower_upperSemicontinuous.mpr ⟨order_lower ho hg,hu⟩

omit [TopologicalSpace X] in
theorem order_minimal {α : ℝ} {A : Set X} (ha : IsAntichain (· ≤ ·) A)
    (hc : ∀ y, α ≤ g y ↔ ∃ x ∈ A, x ≤ y) :
    A = {x | Minimal (fun y => α ≤ g y) x} := by
  ext x
  constructor
  · intro hx
    refine ⟨(hc x).mpr ⟨x,hx,le_rfl⟩,?_⟩
    intro y hy hyx
    obtain ⟨z,hz,hzy⟩ := (hc y).mp hy
    exact (ha.eq hz hx (hzy.trans hyx)).symm.le.trans hzy
  · rintro ⟨hx,hmin⟩
    obtain ⟨z,hz,hzx⟩ := (hc x).mp hx
    have h : z = x := le_antisymm hzx (hmin ((hc z).mpr ⟨z,hz,le_rfl⟩) hzx)
    exact h ▸ hz

variable [CompactSpace X]

theorem order_antichain (ho : ∀ x : X, IsOpen (Set.Ici x)) (hg : Monotone g)
    (hu : UpperSemicontinuous g) (α : ℝ) :
    ∃! A : Set X, A.Finite ∧ IsAntichain (· ≤ ·) A ∧
      ∀ y, α ≤ g y ↔ ∃ x ∈ A, x ≤ y := by
  let S := {x | α ≤ g x}
  have hs : IsCompact S := (hu.isClosed_preimage α).isCompact
  obtain ⟨F,hF,hfin,hc⟩ := hs.elim_finite_subcover_image (b := S) (c := Set.Ici)
    (fun i _ => ho i) (fun x hx => Set.mem_iUnion₂.mpr ⟨x,hx,le_rfl⟩)
  have cover (x : X) (hx : α ≤ g x) : ∃ y ∈ F, y ≤ x := by
    obtain ⟨y,hy,hyx⟩ := Set.mem_iUnion₂.mp (hc hx)
    exact ⟨y,hy,hyx⟩
  let A := {x | Minimal (fun y => α ≤ g y) x}
  refine ⟨A,⟨?_,?_,?_⟩,fun B hb => order_minimal hb.2.1 hb.2.2⟩
  · apply hfin.subset
    intro x hx
    obtain ⟨y,hy,hyx⟩ := cover x hx.1
    exact le_antisymm hyx (hx.2 (hF hy) hyx) ▸ hy
  · intro x hx y hy hne hxy
    exact hne (le_antisymm hxy (hy.2 hx.1 hxy))
  · intro x
    constructor
    · intro hx
      obtain ⟨y,hy,hyx⟩ := cover x hx
      obtain ⟨z,hzy,hz,hmin⟩ := hfin.exists_minimal_le hy
      refine ⟨z,⟨hF hz,?_⟩,hzy.trans hyx⟩
      intro w hw hwz
      obtain ⟨v,hv,hvw⟩ := cover w hw
      exact (hmin hv (hvw.trans hwz)).trans hvw
    · rintro ⟨y,hy,hyx⟩
      exact hy.1.trans (hg hyx)

theorem order_max (ho : ∀ x : X, IsOpen (Set.Ici x)) (hg : Monotone g)
    (hu : UpperSemicontinuous g) {S : Set X} (hs : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, g y ≤ g x := by
  obtain ⟨x,hx,hm⟩ := isClosed_closure.isCompact.exists_isMaxOn hs.closure
    (order_continuous ho hg hu).continuousOn
  obtain ⟨y,hyx,hy⟩ := mem_closure_iff.mp hx (Set.Ici x) (ho x) (Set.mem_Ici.mpr le_rfl)
  exact ⟨y,hy,fun _ hz => (hm (subset_closure hz)).trans (hg hyx)⟩

theorem order_reverse (ho : ∀ x : X, IsOpen (Set.Ici x)) (hg : Monotone g)
    (hu : UpperSemicontinuous g) : (Set.range g).WellFoundedOn (· > ·) := by
  rw [Set.wellFoundedOn_range, WellFounded.wellFounded_iff_has_min]
  intro S hs
  obtain ⟨x,hx,hm⟩ := order_max ho hg hu hs
  exact ⟨x,hx,fun y hy => not_lt.mpr (hm y hy)⟩

theorem order_gap (ho : ∀ x : X, IsOpen (Set.Ici x)) (hg : Monotone g)
    (hu : UpperSemicontinuous g) (α : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ x, g x ∉ Set.Ioo (α-η) α := by
  by_cases hs : {x | g x < α}.Nonempty
  · obtain ⟨x,hx,hm⟩ := order_max ho hg hu hs
    refine ⟨α-g x, sub_pos.mpr hx, ?_⟩
    intro y hy
    exact (not_lt.mpr (hm y hy.2)) (by simpa using hy.1)
  · exact ⟨1,zero_lt_one,fun y hy => hs ⟨y,hy.2⟩⟩

end

/-- A continuous image of a compact set can only have accumulation values
coming from accumulation points. No separation assumption on X is needed. -/
theorem derived_image {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → ℝ}
    (hs : IsCompact S) (hf : Continuous f) : derivedSet (f '' S) ⊆ f '' derivedSet S := by
  intro y hy
  let D := S \ f ⁻¹' {y}
  have hc : IsClosed (f '' (S ∩ closure D)) :=
    ((hs.inter_right isClosed_closure).image hf).isClosed
  have hi : f '' S \ {y} ⊆ f '' (S ∩ closure D) := by
    rintro _ ⟨⟨x,hx,rfl⟩,hne⟩
    exact ⟨x,⟨hx,subset_closure (show x ∈ D from ⟨hx,hne⟩)⟩,rfl⟩
  rw [mem_derivedSet, accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt] at hy
  obtain ⟨x,⟨_,hx⟩,he⟩ := closure_minimal hi hc hy
  refine ⟨x,?_,he⟩
  rw [mem_derivedSet, accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt]
  apply closure_mono _ hx
  rintro z ⟨hz,hne⟩
  exact ⟨hz,fun h => hne ((congrArg f (show z = x from h)).trans he)⟩

end CoveringTheory
