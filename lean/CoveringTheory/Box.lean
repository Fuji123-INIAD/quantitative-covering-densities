import CoveringTheory.RadiusTest

/-! Finite boxes with all finite-group layers retained (REV3 Appendix A.1).
Using an additive equivalence handles pure lattices and abstract decompositions. -/
namespace CoveringTheory
open Finset
open scoped Pointwise

variable {r : ℕ} {T G : Type*} [AddCommGroup T] [Fintype T] [AddCommGroup G]

def pureBoxEquiv (r : ℕ) : (Fin r → ℤ) ≃+ ((Fin r → ℤ) × PUnit) where
  toEquiv := (Equiv.prodPUnit _).symm
  map_add' _ _ := rfl

variable (e : G ≃+ ((Fin r → ℤ) × T))

def boxEmbedding (n : ℕ) : ((Fin r → Fin n) × T) ↪ G where
  toFun x := e.symm ((fun i => ((x.1 i).val : ℤ)), x.2)
  inj' := by
    intro x y he
    have h := e.symm.injective he
    refine Prod.ext ?_ (Prod.mk.inj h).2
    funext i
    apply Fin.ext
    exact_mod_cast congrFun (Prod.mk.inj h).1 i

def box (n : ℕ) : Finset G := univ.map (boxEmbedding e n)

theorem mem_box {n : ℕ} {x : G} :
    x ∈ box e n ↔ ∀ i, 0 ≤ (e x).1 i ∧ (e x).1 i < n := by
  rw [box, mem_map]
  constructor
  · rintro ⟨⟨f,t⟩,_,rfl⟩ i
    simp only [boxEmbedding, Function.Embedding.coeFn_mk, e.apply_symm_apply]
    exact ⟨by positivity, by exact_mod_cast (f i).isLt⟩
  · intro h
    let f : Fin r → Fin n := fun i => ⟨((e x).1 i).toNat, by have := h i; omega⟩
    refine ⟨(f,(e x).2),mem_univ _,e.injective ?_⟩
    simp only [boxEmbedding, Function.Embedding.coeFn_mk, e.apply_symm_apply]
    exact Prod.ext (funext fun i => Int.toNat_of_nonneg (h i).1) rfl

theorem box_card (n : ℕ) : (box e n).card = Fintype.card T * n^r := by
  simp [box, Fintype.card_fun, mul_comm]

theorem box_nonempty {n : ℕ} (hn : 0 < n) : (box e n).Nonempty := by
  exact ⟨0, (mem_box e).mpr (by simp [hn])⟩

/-- Maximum coordinate spread, as a maximum over ordered pairs.
The empty maximum is zero, covering rank zero too. -/
def boxSpread (S : Finset G) : ℕ :=
  univ.sup fun i => (S ×ˢ S).sup fun p => ((e p.1).1 i - (e p.2).1 i).toNat

variable {S : Finset G} {D n : ℕ}

omit [Fintype T] in
theorem boxSpread_le :
    boxSpread e S ≤ D ↔ ∀ i, ∀ x ∈ S, ∀ y ∈ S, (e x).1 i - (e y).1 i ≤ D := by
  simp [boxSpread, Finset.sup_le_iff, Prod.forall, Int.toNat_le]
  exact ⟨fun h i x hx y hy => h i x y hx hy, fun h i x y hx hy => h i x hx y hy⟩

omit [Fintype T] in
theorem box_projection_max (hs : S.Nonempty) (i : Fin r) :
    ∃ x ∈ S, ∀ y ∈ S, (e y).1 i ≤ (e x).1 i :=
  S.exists_max_image (fun x => (e x).1 i) hs

omit [Fintype T] in
theorem boxSpread_extrema [NeZero r] (hs : S.Nonempty) :
    ∃ i, ∃ x ∈ S, ∃ y ∈ S,
      (∀ z ∈ S, (e y).1 i ≤ (e z).1 i ∧ (e z).1 i ≤ (e x).1 i) ∧
      (boxSpread e S : ℤ) = (e x).1 i - (e y).1 i := by
  let d := fun i (p : G × G) => ((e p.1).1 i - (e p.2).1 i).toNat
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun i => (S ×ˢ S).sup (d i)) univ_nonempty
  obtain ⟨⟨x,y⟩,hp,hp'⟩ := (S ×ˢ S).exists_max_image (d i) (hs.product hs)
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have hub := (boxSpread_le e (S := S)).mp le_rfl
  have hle : boxSpread e S ≤ ((e x).1 i - (e y).1 i).toNat := by
    apply Finset.sup_le_iff.mpr
    intro j hj
    exact (hi j hj).trans (Finset.sup_le_iff.mpr hp')
  have he : (boxSpread e S : ℤ) = (e x).1 i - (e y).1 i := by
    have hge := hub i x hx y hy
    have hxy : (e y).1 i ≤ (e x).1 i := by
      have hmx := hub i y hy x hx
      omega
    omega
  refine ⟨i,x,hx,y,hy,?_,he⟩
  intro z hz
  have hxz := hub i x hx z hz
  have hzy := hub i z hz y hy
  omega

variable [DecidableEq G]

theorem box_sub_card (hs : S.Nonempty) (n : ℕ) (hd : boxSpread e S ≤ D) :
    (box e n - S).card ≤ Fintype.card T * (n+D)^r := by
  choose m hm hmax using box_projection_max e hs
  let t : G := e.symm (fun i => (e (m i)).1 i, 0)
  rw [← box_card e]
  apply card_le_card_of_injOn (fun z => z + t) _ (add_left_injective t).injOn
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
  apply (mem_box e).mpr
  intro i
  have h := (mem_box e).mp hx i
  have ha := hmax i y hy
  have hb := (boxSpread_le e).mp hd i _ (hm i) y hy
  simp only [t, map_add, map_sub, Prod.fst_add, Prod.fst_sub, Pi.add_apply, Pi.sub_apply,
    e.apply_symm_apply]
  omega

theorem box_lower (hs : S.Nonempty) (hn : 0 < n) (hd : boxSpread e S ≤ D) :
    (window (box e n) S : ℝ) / (Fintype.card T * ((n:ℝ)+D)^r) ≤ density S := by
  have hb := box_nonempty e hn
  have hp : 0 < (box e n - S).card := card_pos.mpr (hb.sub hs)
  refine le_trans ?_ (density_lower hb hs)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast box_sub_card e hs n hd

end CoveringTheory
