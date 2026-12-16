import CoveringTheory.SmallExpansion
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic

/-! REV3 §5.2. Commuting translations modulo a prime. Words are indexed by
multisets of labels, without any distinctness assumption on their images. -/
namespace CoveringTheory
open Finset

variable {Q : Type*} [AddCommGroup Q] {p : ℕ}

theorem shift_end_char (p : ℕ) (Q : Type*) [AddCommGroup Q] :
    CharP (Module.End (ZMod p) (Q → ZMod p)) p := by
  constructor
  intro n
  rw [← ZMod.natCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h
    have he := congrArg (fun f : Module.End (ZMod p) (Q → ZMod p) => f (fun _ => 1) 0) h
    simpa only [Module.End.natCast_apply, Pi.smul_apply, nsmul_eq_mul,
      mul_one, LinearMap.zero_apply, Pi.zero_apply] using he
  · intro h
    ext x t
    simp only [Module.End.natCast_apply, Pi.smul_apply, nsmul_eq_mul,
      h, zero_mul, LinearMap.zero_apply, Pi.zero_apply]

def primeShift (p : ℕ) (a : Q) : Module.End (ZMod p) (Q → ZMod p) where
  toFun x t := x (t - a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem primeShift_apply (a : Q) (x : Q → ZMod p) (t : Q) :
    primeShift p a x t = x (t - a) := rfl

theorem primeShift_commute (p : ℕ) (a b : Q) : Commute (primeShift p a) (primeShift p b) := by
  show primeShift p a * primeShift p b = primeShift p b * primeShift p a
  ext x t
  change x (t - a - b) = x (t - b - a)
  rw [sub_right_comm]

theorem primeShift_pow (p : ℕ) (a : Q) (m : ℕ) :
    primeShift p a ^ m = primeShift p (m • a) := by
  induction m with
  | zero =>
    ext x t
    rw [pow_zero, Module.End.one_apply, primeShift_apply, zero_smul, sub_zero]
  | succ m ih =>
    rw [pow_succ, ih]
    ext x t
    rw [Module.End.mul_apply, primeShift_apply, primeShift_apply, primeShift_apply,
      succ_nsmul, sub_add_eq_sub_sub]

theorem primeShift_frobenius (hp : p.Prime) (A : Fin p → Q) (s : Finset (Fin p)) :
    (∑ i ∈ s, primeShift p (A i)) ^ p = ∑ i ∈ s, primeShift p (p • A i) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI := shift_end_char p Q
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, zero_pow hp.ne_zero]
  | @insert i s hi ih =>
    have hc := Commute.sum_right s (fun j => primeShift p (A j)) (primeShift p (A i))
      (fun j _ => primeShift_commute _ _ _)
    rw [sum_insert hi, sum_insert hi, add_pow_char_of_commute p hc, ih, primeShift_pow]

def primeOffset (A : Fin p → Q) {m : ℕ} (w : Sym (Fin p) m) : Q :=
  ((w : Multiset (Fin p)).map A).sum

theorem primeShift_sum_apply (A : Fin p → Q) (x : Q → ZMod p) (t : Q) :
    (∑ i, primeShift p (A i)) x t = ∑ i, x (t - A i) := by
  rw [LinearMap.sum_apply, Finset.sum_apply]
  rfl

theorem primeShift_local (A : Fin p → Q) (x : Q → ZMod p) (m : ℕ) (t : Q)
    (hx : ∀ w : Sym (Fin p) m, x (t - primeOffset A w) = 1) :
    ((∑ i, primeShift p (A i)) ^ m) x t = if m = 0 then 1 else 0 := by
  induction m generalizing t with
  | zero => simpa [primeOffset] using hx Sym.nil
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, primeShift_sum_apply]
    have he (i : Fin p) : ((∑ j, primeShift p (A j)) ^ m) x (t - A i) =
        if m = 0 then 1 else 0 := by
      apply ih
      intro w
      simpa only [primeOffset, Sym.coe_cons, Multiset.map_cons, Multiset.sum_cons,
        sub_add_eq_sub_sub] using hx (Sym.cons i w)
    simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul, Nat.succ_ne_zero, if_false]

theorem primeShift_dvd (hp : p.Prime) (A : Fin p → Q) (x : Q → ℕ) (t : Q)
    (hx : ∀ w : Sym (Fin p) (p-1), ∑ i, x (t - primeOffset A w - A i) = 1) :
    p ∣ ∑ i, x (t - p • A i) := by
  let y := fun a => (x a : ZMod p)
  let B := ∑ i, primeShift p (A i)
  have hh (w : Sym (Fin p) (p-1)) : B y (t - primeOffset A w) = 1 := by
    rw [show B = _ from rfl, primeShift_sum_apply]
    simp only [y, ← Nat.cast_sum, hx w, Nat.cast_one]
  have he : (B ^ p) y t = 0 := by
    have h := primeShift_local A (B y) (p-1) t hh
    rw [if_neg (show p-1 ≠ 0 by have := hp.two_le; omega)] at h
    change (B ^ (p-1)) (B y) t = 0 at h
    rw [← Module.End.mul_apply, ← pow_succ, Nat.sub_add_cancel hp.pos] at h
    exact h
  rw [← ZMod.natCast_zmod_eq_zero_iff_dvd, Nat.cast_sum]
  unfold B at he
  rw [primeShift_frobenius hp A, LinearMap.sum_apply, Finset.sum_apply] at he
  exact he

theorem primeShift_equal (hp : p.Prime) (A : Fin p → Q) (x : Q → ℕ)
    (hbit : ∀ a, x a ≤ 1) (t : Q)
    (hx : ∀ w : Sym (Fin p) (p-1), ∑ i, x (t - primeOffset A w - A i) = 1)
    (i j : Fin p) : x (t - p • A i) = x (t - p • A j) := by
  let f := fun l => x (t - p • A l)
  have hb (l : Fin p) (_ : l ∈ univ) : f l ≤ 1 := hbit _
  have ht : ∑ _ : Fin p, (1 : ℕ) = p := by simp
  have hu : ∑ l, f l ≤ p := (sum_le_sum hb).trans_eq ht
  by_cases h : ∑ l, f l = 0
  · have he := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h
    exact (he i (mem_univ _)).trans (he j (mem_univ _)).symm
  · have he := Nat.eq_of_dvd_of_lt_two_mul h (primeShift_dvd hp A x t hx) (by omega)
    have h1 := (sum_eq_sum_iff_of_le hb).mp (he.trans ht.symm)
    exact (h1 i (mem_univ _)).trans (h1 j (mem_univ _)).symm

end CoveringTheory
