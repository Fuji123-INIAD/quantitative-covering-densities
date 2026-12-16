import CoveringTheory.WeightedCore

/-! Weighted local exchange. A removed centre and its replacement need
not have the same type. The cost comparison uses optimality only after
summing the repaired configuration over all types. -/
namespace CoveringTheory
open Finset
open scoped Pointwise

variable {I G Q : Type*} [Fintype I] [AddCommGroup G] [DecidableEq G]
  [AddCommGroup Q] [DecidableEq Q] {w : I → ℝ} {p : G →+ Q}
  {S A : I → Finset G} {C : I → Finset Q} {E F : Finset G}

theorem weighted_repair (h : E + shapeUnion S ⊆ F) (ha : typedCover F S A)
    (hc : typedQuot p S C) (x : Q) :
    typedQuot p S (fun i => (C i \ shift p x E) ∪ shift p x (A i)) := by
  intro q
  obtain ⟨i,s,hs,hy⟩ := hc q
  by_cases hm : q - p s ∈ shift p x E
  · obtain ⟨u,hu,he⟩ := mem_image.mp hm
    have hq : x + p (u+s) = q := by
      rw [map_add, ← add_assoc, he, sub_add_cancel]
    have hf : u + s ∈ F := h (mem_add.mpr ⟨u,hu,s,shapeUnion_mem.mpr ⟨i,hs⟩,rfl⟩)
    obtain ⟨j,t,ht,hz⟩ := ha _ hf
    exact ⟨j,t,ht,mem_union_right _ (mem_image.mpr
      ⟨_,hz,by rw [map_sub, ← add_sub_assoc, hq]⟩)⟩
  · exact ⟨i,s,hs,mem_union_left _ (mem_sdiff.mpr ⟨hy,hm⟩)⟩

theorem weighted_removed (hw : ∀ i, 0 ≤ w i) (h : E + shapeUnion S ⊆ F)
    (ho : typedOptimal p S w C) (x : Q) :
    weightCost w (fun i => C i ∩ shift p x E) ≤ typedWindow F S w := by
  obtain ⟨i,s,hs,_⟩ := ho.1 0
  obtain ⟨A,_,ha,he⟩ := typed_window_exists F w
    (show (shapeUnion S).Nonempty from ⟨s,shapeUnion_mem.mpr ⟨i,hs⟩⟩)
  let B := fun j => (C j \ shift p x E) ∪ shift p x (A j)
  let R := fun j => C j ∩ shift p x E
  have hd (j : I) : (B j).card + (R j).card ≤ (C j).card + (A j).card := by
    have hi : (shift p x (A j)).card ≤ (A j).card := card_image_le
    have hu := card_union_le (C j \ shift p x E) (shift p x (A j))
    have ht := card_sdiff_add_card_inter (C j) (shift p x E)
    unfold B R
    omega
  rw [← he]
  apply le_of_add_le_add_left (a := weightCost w C)
  refine le_trans (add_le_add (ho.2 B (weighted_repair h ha ho.1 x)) le_rfl) ?_
  change weightCost w B + weightCost w R ≤ _
  simp only [weightCost, ← sum_add_distrib, ← mul_add]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hd j) (hw j)

theorem weighted_upper [Fintype Q] (hw : ∀ i, 0 ≤ w i) (h : E + shapeUnion S ⊆ F)
    (hp : Set.InjOn p ↑E) (ho : typedOptimal p S w C) :
    (E.card : ℝ) * weightCost w C ≤ (Fintype.card Q : ℝ) * typedWindow F S w := by
  have hs := sum_le_sum (s := univ) (fun x _ => weighted_removed hw h ho x)
  rw [sum_const, card_univ, nsmul_eq_mul] at hs
  refine le_trans (le_of_eq ?_) hs
  unfold weightCost
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, ← Nat.cast_sum, sum_inter_shift E p (C i) hp, Nat.cast_mul, mul_left_comm]

end CoveringTheory
