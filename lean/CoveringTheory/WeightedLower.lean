import CoveringTheory.WeightedCore

namespace CoveringTheory
open Finset
open scoped Pointwise
variable {I G Q : Type*} [Fintype I] [AddCommGroup G] [DecidableEq G]
  [AddCommGroup Q] [DecidableEq Q] {w : I → ℝ} {p : G →+ Q}
  {S : I → Finset G} {C : I → Finset Q}

/-- A translated periodic cover supplies a feasible local solution.
The same union of candidate offsets can be used for every type. -/
theorem typed_hits (F : Finset G) (hc : typedQuot p S C) (x : Q) :
    typedCover F S (fun i => hits (F - shapeUnion S) p (C i) x) := by
  intro f hf
  obtain ⟨i,s,hs,hy⟩ := hc (x+p f)
  exact ⟨i,s,hs,mem_filter.mpr ⟨mem_sub.mpr ⟨f,hf,s,shapeUnion_mem.mpr ⟨i,hs⟩,rfl⟩,
    by rwa [map_sub, ← add_sub_assoc]⟩⟩

variable [Fintype Q]

omit [DecidableEq G] in
theorem weight_sum_hits (W : Finset G) (p : G →+ Q) (C : I → Finset Q) (w : I → ℝ) :
    (∑ x : Q, weightCost w (fun i => hits W p (C i) x)) = W.card * weightCost w C := by
  unfold weightCost
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, ← Nat.cast_sum, sum_hits, Nat.cast_mul, mul_left_comm]

theorem weighted_lower (F : Finset G) (hw : ∀ i, 0 ≤ w i) (hc : typedQuot p S C) :
    (Fintype.card Q : ℝ) * typedWindow F S w ≤
      ((F - shapeUnion S).card : ℝ) * weightCost w C := by
  rw [← weight_sum_hits _ p]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun x _ => typed_window_le hw (typed_hits F hc x))

end CoveringTheory
