import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Data.ZMod.Basic

/-! Periods of the form mG and their exact index in a free finite-rank group. -/
namespace CoveringTheory

def scalePeriod (G : Type*) [AddCommGroup G] (m : ℕ) : AddSubgroup G :=
  (nsmulAddMonoidHom (α := G) m).range

theorem scalePeriod_le_index {G : Type*} [AddCommGroup G] (P : AddSubgroup G) :
    scalePeriod G P.index ≤ P := by
  rintro _ ⟨a, rfl⟩
  exact P.nsmul_index_mem a

variable (G : Type*) [AddCommGroup G] [Module.Free ℤ G] [Module.Finite ℤ G]

theorem scalePeriod_index (m : ℕ) (hm : 0 < m) :
    (scalePeriod G m).index = m ^ Module.finrank ℤ G := by
  letI : NeZero m := ⟨hm.ne'⟩
  let d := Module.finrank ℤ G
  let e : G ≃ₗ[ℤ] (Fin d → ℤ) := (Module.finBasis ℤ G).equivFun
  let p : G →+ (Fin d → ZMod m) :=
    { toFun := fun a i => (e a i : ZMod m)
      map_zero' := by funext i; simp
      map_add' := by intro a b; funext i; simp }
  have hp : Function.Surjective p := by
    intro q
    refine ⟨e.symm (fun i => (q i).cast), ?_⟩
    funext i
    change (e (e.symm _) i : ZMod m) = q i
    rw [e.apply_symm_apply, ZMod.intCast_zmod_cast]
  have hker : scalePeriod G m = p.ker := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      change p (m • b) = 0
      funext i
      change ((e (m • b) i : ℤ) : ZMod m) = 0
      rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_mul_right _ _
    · intro h
      have hd (i : Fin d) : (m : ℤ) ∣ e a i :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (show p a = 0 from h) i)
      choose b hb using hd
      refine ⟨e.symm b, ?_⟩
      change m • e.symm b = a
      apply e.injective
      funext i
      rw [map_nsmul, e.apply_symm_apply, Pi.smul_apply, nsmul_eq_mul, hb]
  rw [hker, AddSubgroup.index_eq_card,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective p hp).toEquiv,
    Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem scalePeriod_finite (m : ℕ) (hm : 0 < m) : (scalePeriod G m).FiniteIndex := by
  constructor
  rw [scalePeriod_index G m hm]
  exact (pow_pos hm _).ne'

end CoveringTheory
