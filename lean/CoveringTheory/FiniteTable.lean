import CoveringTheory.LocalExchange

namespace CoveringTheory
open Finset
open scoped Pointwise

variable {G Q R : Type*} [AddCommGroup G] [AddCommGroup Q] [AddCommGroup R]

def SameFibres (T : Finset G) (p : G →+ Q) (q : G →+ R) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, p a = p b ↔ q a = q b

variable {T D S : Finset G} {p : G →+ Q} {q : G →+ R}

theorem fibres_symm (h : SameFibres T p q) : SameFibres T q p :=
  fun a ha b hb => (h a ha b hb).symm

/-- A map on represented elements. The value off the image plays no role. -/
theorem recode_exists (h : SameFibres T p q) :
    ∃ f : Q → R, ∀ a ∈ T, f (p a) = q a := by
  classical
  let r (y : Q) := ∃ b ∈ T, p b = y
  refine ⟨fun y => if hy : r y then q hy.choose else 0, ?_⟩
  intro a ha
  have hr : r (p a) := ⟨a,ha,rfl⟩
  simp only [dif_pos hr]
  exact (h _ hr.choose_spec.1 _ ha).mp hr.choose_spec.2

variable [DecidableEq Q] [DecidableEq R]

theorem recode_bij (h : SameFibres T p q) {f : Q → R} (hf : ∀ a ∈ T, f (p a) = q a)
    {U : Finset G} (hu : U ⊆ T) :
    Set.BijOn f ↑(U.image p) ↑(U.image q) := by
  constructor
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    rw [hf a (hu ha)]
    exact mem_image_of_mem _ ha
  constructor
  · intro y hy z hz he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    rw [hf a (hu ha),hf b (hu hb)] at he
    exact (h _ (hu ha) _ (hu hb)).mpr he
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact ⟨_,mem_image_of_mem p ha,hf _ (hu ha)⟩

theorem recode_card (h : SameFibres T p q) {U : Finset G} (hu : U ⊆ T) :
    (U.image p).card = (U.image q).card := by
  obtain ⟨f,hf⟩ := recode_exists h
  have hb := recode_bij h hf hu
  have hi : (U.image p).image f = U.image q := by
    apply Finset.coe_injective
    rw [coe_image,hb.image_eq]
  rw [← hi,card_image_of_injOn hb.injOn]

variable [DecidableEq G]

theorem recode_incidence (h : SameFibres T p q) {f : Q → R} (hf : ∀ a ∈ T, f (p a) = q a)
    (hd : D ⊆ T) (hc : D - S ⊆ T) {x y : Q} (hx : x ∈ D.image p) (hy : y ∈ T.image p) :
    x - y ∈ S.image p ↔ f x - f y ∈ S.image q := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  rw [hf _ (hd ha),hf _ hb,mem_image,mem_image]
  apply exists_congr
  intro s
  refine and_congr_right fun hs => ?_
  have eq := h (a-s) (hc (mem_sub.mpr ⟨a,ha,s,hs,rfl⟩)) b hb
  rw [map_sub,map_sub] at eq
  simpa only [eq_sub_iff_add_eq,sub_eq_iff_eq_add,eq_comm,add_comm] using eq

theorem table_window_le (h : SameFibres T p q) (hd : D ⊆ T) (hc : D - S = T)
    (hs : S.Nonempty) :
    window (D.image q) (S.image q) ≤ window (D.image p) (S.image p) := by
  obtain ⟨f,hf⟩ := recode_exists h
  obtain ⟨A,ha,hcov,he⟩ := window_attained (D.image p) (hs.image p)
  have sub : A ⊆ T.image p := by
    intro y hy
    obtain ⟨_,hx,_,hz,rfl⟩ := mem_sub.mp (ha hy)
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
    obtain ⟨s,hs',rfl⟩ := mem_image.mp hz
    rw [← map_sub,← hc]
    exact mem_image_of_mem _ (mem_sub.mpr ⟨_,ha',_,hs',rfl⟩)
  rw [← he]
  refine le_trans (window_le (A := A.image f) (serves_iff.mp ?_)) card_image_le
  intro x hx
  obtain ⟨z,hz,rfl⟩ := (recode_bij h hf hd).surjOn hx
  obtain ⟨y,hy,hr⟩ := serves_iff.mpr hcov z hz
  exact ⟨_,mem_image_of_mem _ hy,(recode_incidence h hf hd (show D - S ⊆ T by rw [hc]) hz (sub hy)).mp hr⟩

theorem table_window (h : SameFibres T p q) (hd : D ⊆ T) (hc : D - S = T)
    (hs : S.Nonempty) :
    window (D.image p) (S.image p) = window (D.image q) (S.image q) :=
  le_antisymm (table_window_le (fibres_symm h) hd hc hs) (table_window_le h hd hc hs)

end CoveringTheory
