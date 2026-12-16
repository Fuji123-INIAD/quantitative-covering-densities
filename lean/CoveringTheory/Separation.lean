import CoveringTheory.FiniteQuotient
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Data.DFinsupp.FiniteInfinite

namespace CoveringTheory
open Finset

variable {G : Type*} [AddCommGroup G]

/-- Passing to the kernel quotient keeps all distinctions made by a finite map. -/
theorem separate_of_map {Q : Type*} [AddCommGroup Q] [Finite Q]
    (p : G →+ Q) (W : Finset G) (hp : Set.InjOn p ↑W) :
    ∃ P : AddSubgroup G, P.FiniteIndex ∧ Set.InjOn (QuotientAddGroup.mk' P) ↑W := by
  letI : Finite (G ⧸ p.ker) :=
    Finite.of_injective _ (QuotientAddGroup.kerLift_injective p)
  refine ⟨p.ker, AddSubgroup.finiteIndex_of_finite_quotient, ?_⟩
  intro a ha b hb h
  exact hp ha hb (congrArg (QuotientAddGroup.kerLift p) h)

/-- Reduce the free coordinates modulo one more than the largest difference.
The torsion coordinate passes through unchanged. -/
theorem separate_finite [AddGroup.FG G] (W : Finset G) :
    ∃ P : AddSubgroup G, P.FiniteIndex ∧ Set.InjOn (QuotientAddGroup.mk' P) ↑W := by
  classical
  obtain ⟨n, ι, fi, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  letI : Fintype ι := fi
  letI (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  letI : Fintype (DirectSum ι fun i => ZMod (p i ^ e i)) := by
    unfold DirectSum
    infer_instance
  let D (a b : G) (i : Fin n) := ((f b).1 i - (f a).1 i).natAbs
  let N := (W.sup fun a => W.sup fun b => univ.sup (D a b)) + 1
  letI : NeZero N := ⟨Nat.succ_ne_zero _⟩
  let g : G →+ (Fin n → ZMod N) × (DirectSum ι fun i => ZMod (p i ^ e i)) :=
    { toFun := fun a => (fun i => ((f a).1 i : ZMod N), (f a).2)
      map_zero' := by ext <;> simp
      map_add' := by intros; ext <;> simp }
  apply separate_of_map g
  intro a ha b hb h
  apply f.injective
  refine Prod.ext ?_ (show (g a).2 = (g b).2 from congrArg Prod.snd h)
  apply Finsupp.ext
  intro i
  have hi : ((f a).1 i : ZMod N) = ((f b).1 i : ZMod N) :=
    congrArg (fun y => y.1 i) h
  have hlt : D a b i < N := by
    apply Nat.lt_succ_of_le
    exact (le_sup (f := D a b) (mem_univ i)).trans
      ((le_sup (f := fun y => univ.sup (D a y)) hb).trans
        (le_sup (f := fun x => W.sup fun y => univ.sup (D x y)) ha))
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hi) (by simpa [D] using hlt))).symm

end CoveringTheory
