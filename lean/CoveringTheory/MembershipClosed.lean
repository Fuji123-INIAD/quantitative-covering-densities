import CoveringTheory.Membership
import Mathlib.Topology.Metrizable.Urysohn

/-! REV3 Appendix B.1. Compactness of the membership space, finite
generation of cones, and closedness of the two rank filtrations. -/
namespace CoveringTheory
open Filter Topology
open scoped Classical

attribute [local instance] membershipTopology

theorem membership_metrizable (G : Type*) [AddCommGroup G] [Countable G] :
    TopologicalSpace.MetrizableSpace (AddSubgroup G) :=
  (membership_embedding G).metrizableSpace

theorem membership_closed_all {X : Type*} [TopologicalSpace X] {ι : Sort*}
    {P : ι → X → Prop} (h : ∀ i, IsClosed {x | P i x}) :
    IsClosed {x | ∀ i, P i x} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h

theorem membership_closed_imp {X : Type*} [TopologicalSpace X] {P Q : X → Prop}
    (h : IsOpen {x | P x}) (g : IsClosed {x | Q x}) : IsClosed {x | P x → Q x} := by
  rw [show {x | P x → Q x} = {x | P x}ᶜ ∪ {x | Q x} by ext; simp [imp_iff_not_or]]
  exact h.isClosed_compl.union g

theorem membership_range (G : Type*) [AddCommGroup G] :
    Set.range (membershipIndicator (G := G)) =
      {f : G → Bool | f 0 = true ∧ (∀ x, f x = true → f (-x) = true) ∧
        ∀ x y, f x = true → f y = true → f (x+y) = true} := by
  ext f
  constructor
  · rintro ⟨K,rfl⟩
    simp only [Set.mem_setOf_eq, membershipIndicator, decide_eq_true_eq]
    exact ⟨K.zero_mem, fun _ => K.neg_mem, fun _ _ => K.add_mem⟩
  · rintro ⟨hz,hn,ha⟩
    let K : AddSubgroup G :=
      { carrier := {x | f x = true}
        zero_mem' := hz
        neg_mem' := fun {x} => hn x
        add_mem' := fun {x y} => ha x y }
    refine ⟨K, ?_⟩
    funext x
    rw [Bool.eq_iff_iff]
    exact decide_eq_true_eq (p := x ∈ K) |>.to_iff

theorem membership_compact (G : Type*) [AddCommGroup G] : CompactSpace (AddSubgroup G) := by
  refine IsClosedEmbedding.compactSpace ⟨membership_embedding G, ?_⟩
  have ht (x : G) : IsClopen {f : G → Bool | f x = true} :=
    (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply x)
  rw [membership_range, Set.setOf_and, Set.setOf_and]
  refine (ht 0).isClosed.inter (IsClosed.inter ?_ ?_)
  · exact membership_closed_all (fun x => membership_closed_imp (ht x).isOpen (ht (-x)).isClosed)
  · exact membership_closed_all (fun x => membership_closed_all (fun y =>
      membership_closed_imp (ht x).isOpen
        (membership_closed_imp (ht y).isOpen (ht (x+y)).isClosed)))

variable {k : ℕ}

theorem membership_fg (K : AddSubgroup (Gamma k)) : K.FG := by
  letI := gamma_finite k
  exact (AddGroup.fg_iff_addSubgroup_fg K).mp (Module.Finite.iff_addGroup_fg.mp (lattice_finite K))

theorem membership_countable (k : ℕ) : Countable (AddSubgroup (Gamma k)) := by
  let f := fun F : Finset (Gamma k) => AddSubgroup.closure (F : Set (Gamma k))
  have h : Function.Surjective f := fun K => membership_fg K
  exact h.countable

theorem cone_open (K : AddSubgroup (Gamma k)) : IsOpen (Set.Ici K) := by
  obtain ⟨F,hF⟩ := membership_fg K
  apply isOpen_iff_mem_nhds.mpr
  intro J hJ
  apply membership_nhds_of F
  intro L hL
  change K ≤ J at hJ
  change K ≤ L
  rw [← hF, AddSubgroup.closure_le] at hJ ⊢
  exact fun a ha => (hL a ha).mp (hJ ha)

theorem cone_closed (K : AddSubgroup (Gamma k)) : IsClosed (Set.Ici K) := by
  rw [show Set.Ici K = {J | ∀ a : K, a.val ∈ J} by
    ext J; exact ⟨fun h a => h a.property, fun h a ha => h ⟨a,ha⟩⟩]
  exact membership_closed_all fun a => (membership_clopen a.val).isClosed

theorem membership_rank_mono {K J : AddSubgroup (Gamma k)} (h : K ≤ J) :
    relationRank K ≤ relationRank J :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))

theorem membership_rank_closed (k j : ℕ) :
    IsClosed {K : AddSubgroup (Gamma k) | relationRank K ≤ j} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro K hK
  apply mem_of_superset ((cone_open K).mem_nhds (show K ∈ Set.Ici K by simp))
  intro J hJ hj
  change K ≤ J at hJ
  exact hK ((membership_rank_mono hJ).trans hj)

theorem membership_saturated_closed (k : ℕ) :
    IsClosed {K : AddSubgroup (Gamma k) | Saturated K} := by
  simp only [saturated_iff_nsmul]
  refine membership_closed_all (fun a => membership_closed_all (fun n =>
    membership_closed_all (fun _ => ?_)))
  exact membership_closed_imp (membership_clopen (n • a)).isOpen (membership_clopen a).isClosed

theorem closed_Y (k j : ℕ) : IsClosed (familyY k j) := by
  rw [familyY, Set.setOf_and]
  refine IsClosed.inter ?_ (membership_rank_closed k j)
  unfold RootAvoiding
  exact membership_closed_all (fun i => membership_closed_all (fun l =>
    membership_closed_all (fun _ => (membership_clopen (root i l)).compl.isClosed)))

theorem closed_X (k j : ℕ) : IsClosed (familyX k j) :=
  (membership_saturated_closed k).inter (closed_Y k j)

end CoveringTheory
