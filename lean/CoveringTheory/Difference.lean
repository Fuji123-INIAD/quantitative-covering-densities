import CoveringTheory.Ambient
import CoveringTheory.SmallExpansion
import CoveringTheory.KernelStep

namespace CoveringTheory
open Finset
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S : Finset G} {a : G}

def diffGroup (S : Finset G) : AddSubgroup G := AddSubgroup.closure (↑(S - S) : Set G)

def normalized (ha : a ∈ S) : Finset (diffGroup S) :=
  S.attach.image fun x => ⟨x.val - a,
    AddSubgroup.subset_closure (mem_sub.mpr ⟨x.val,x.property,a,ha,rfl⟩ : x.val - a ∈ S - S)⟩

theorem normalized_mem (ha : a ∈ S) {y : diffGroup S} :
    y ∈ normalized ha ↔ ∃ x ∈ S, x - a = y.val := by
  unfold normalized
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact ⟨x.val,x.property,rfl⟩
  · rintro ⟨x,hx,h⟩
    exact mem_image.mpr ⟨⟨x,hx⟩,mem_attach _ _,Subtype.ext h⟩

theorem normalized_zero (ha : a ∈ S) : 0 ∈ normalized ha :=
  (normalized_mem ha).mpr ⟨_,ha,sub_self _⟩

theorem normalized_generates (ha : a ∈ S) :
    AddSubgroup.closure (normalized ha : Set (diffGroup S)) = ⊤ := by
  let L := AddSubgroup.closure (normalized ha : Set (diffGroup S))
  have h (x : G) (hx : x ∈ S) : x - a ∈ L.map (diffGroup S).subtype :=
    ⟨⟨x-a,AddSubgroup.subset_closure (mem_sub.mpr ⟨x,hx,a,ha,rfl⟩ : x-a ∈ S-S)⟩,
      AddSubgroup.subset_closure ((normalized_mem ha).mpr ⟨x,hx,rfl⟩), rfl⟩
  have hi : diffGroup S ≤ L.map (diffGroup S).subtype := by
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
    simpa only [sub_sub_sub_cancel_right] using
      (L.map (diffGroup S).subtype).sub_mem (h x hx) (h y hy)
  apply top_unique
  intro x _
  obtain ⟨y,hy,he⟩ := hi x.property
  exact (Subtype.ext he : y = x) ▸ hy

theorem ambient_difference [AddGroup.FG G] (ha : a ∈ S) :
    density S = density (normalized ha) := by
  rw [← ambient _ (diffGroup S).subtype_injective ⟨_,normalized_zero ha⟩]
  have h : (normalized ha).image (diffGroup S).subtype = S.image (fun x => x + -a) := by
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨x,hx,he⟩ := (normalized_mem ha).mp hy
      exact mem_image.mpr ⟨_,hx,(sub_eq_add_neg _ _).symm.trans he⟩
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      rw [← sub_eq_add_neg]
      exact mem_image.mpr ⟨⟨x-a,AddSubgroup.subset_closure
        (mem_sub.mpr ⟨x,hx,a,ha,rfl⟩ : x-a ∈ S-S)⟩,
        (normalized_mem ha).mpr ⟨x,hx,rfl⟩,rfl⟩
  rw [h,density_translate]

theorem normalized_deletion [AddGroup.FG G] {T : Finset G} {b : G}
    (ha : a ∈ S) (hb : b ∈ T) (h : T ⊆ S) :
    density (normalized ha) ≤ density (normalized hb) := by
  rw [← ambient_difference ha,← ambient_difference hb]
  exact density_deletion ⟨_,hb⟩ h

end CoveringTheory
