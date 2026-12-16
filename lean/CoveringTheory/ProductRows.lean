import CoveringTheory.Configuration
import Mathlib.Logic.Equiv.Fin.Basic

/-! Row and column sums in the product construction of REV3 §5.5. -/
namespace CoveringTheory
open Finset
variable {p l : ℕ}

theorem product_sum {M : Type*} [AddCommMonoid M] (f : Fin (p*l) → M) :
    ∑ a, f a = ∑ i : Fin p, ∑ j : Fin l, f (finProdFinEquiv (i,j)) := by
  rw [← Equiv.sum_comp finProdFinEquiv f, Fintype.sum_prod_type]

def productRows (w : Gamma (p*l)) : Gamma p :=
  ⟨fun i => ∑ j : Fin l, w.val (finProdFinEquiv (i,j)), by
    change ∑ i : Fin p, ∑ j : Fin l, w.val (finProdFinEquiv (i,j)) = 0
    rw [← product_sum]
    exact w.property⟩

def productCols (w : Gamma (p*l)) : Gamma l :=
  ⟨fun j => ∑ i : Fin p, w.val (finProdFinEquiv (i,j)), by
    change ∑ j : Fin l, ∑ i : Fin p, w.val (finProdFinEquiv (i,j)) = 0
    rw [sum_comm, ← product_sum]
    exact w.property⟩

theorem product_sq_length (w : Gamma (p*l)) :
    sqLength (productRows w) ≤ (l:ℤ) * sqLength w := by
  unfold sqLength
  rw [product_sum (p := p) (l := l) (fun i => (w.val i)^2), mul_sum]
  apply sum_le_sum
  intro i _
  simpa [productRows] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin l => (1:ℤ))
    (fun j => w.val (finProdFinEquiv (i,j)))

theorem product_length (w : Gamma (p*l)) :
    rowLength (productRows w) ≤ Real.sqrt l * rowLength w := by
  rw [rowLength, rowLength, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by exact_mod_cast product_sq_length w)

variable [NeZero p] [NeZero l]

/-- Put one row in the first column and one column in the first row. -/
theorem product_lift (x : Gamma p) (y : Gamma l) :
    ∃ w : Gamma (p*l), productRows w = x ∧ productCols w = y := by
  let v : Fin (p*l) → ℤ := fun a =>
    (if (finProdFinEquiv.symm a).2 = 0 then x.val (finProdFinEquiv.symm a).1 else 0) +
    (if (finProdFinEquiv.symm a).1 = 0 then y.val (finProdFinEquiv.symm a).2 else 0)
  have hx : ∑ i, x.val i = 0 := x.property
  have hy : ∑ j, y.val j = 0 := y.property
  have hr (i : Fin p) : ∑ j : Fin l, v (finProdFinEquiv (i,j)) = x.val i := by
    simp only [v, Equiv.symm_apply_apply]
    by_cases hi : i = 0 <;> simp [hi, sum_add_distrib, hy]
  have hc (j : Fin l) : ∑ i : Fin p, v (finProdFinEquiv (i,j)) = y.val j := by
    simp only [v, Equiv.symm_apply_apply]
    by_cases hj : j = 0 <;> simp [hj, sum_add_distrib, hx]
  have hv : v ∈ zeroSum (p*l) := by
    change ∑ i, v i = 0
    rw [product_sum v]
    simpa only [hr] using hx
  exact ⟨⟨v,hv⟩, Subtype.ext (funext hr), Subtype.ext (funext hc)⟩

end CoveringTheory
