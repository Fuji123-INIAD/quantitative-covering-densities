import CoveringTheory.BranchY
import CoveringTheory.CodedSearch

/-! Two finite certificate types decide membership in an integer span.
An integral combination proves membership. A modulus for which all
coefficient vectors fail proves nonmembership. Residual finiteness gives
such a modulus without having to compute a separating quotient. -/
namespace CoveringTheory
open Finset
attribute [local instance] gammaEnc

variable {k : ℕ} (P : RowTests k) (a : Gamma k)

def intCombination (z : P → ℤ) : Gamma k := ∑ i, z i • i.val

theorem intCombination_mem (z : P → ℤ) :
    intCombination P z ∈ AddSubgroup.closure (P : Set (Gamma k)) :=
  AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _
    (AddSubgroup.subset_closure i.property) _

theorem intCombination_exists (ha : a ∈ AddSubgroup.closure (P : Set (Gamma k))) :
    ∃ z : P → ℤ, intCombination P z = a := by
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    refine ⟨Pi.single (⟨x,hx⟩ : P) 1, ?_⟩
    simp [intCombination, Pi.single_apply, ite_smul]
  | one => exact ⟨0, by simp [intCombination]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u+v, by simp [intCombination, add_smul, sum_add_distrib]⟩
  | inv x _ hx =>
    obtain ⟨u,rfl⟩ := hx
    exact ⟨-u, by simp [intCombination, sum_neg_distrib]⟩

def rowReduction (k m : ℕ) : Gamma k →+ (Fin k → ZMod m) where
  toFun x i := (x.val i : ZMod m)
  map_zero' := by ext i; simp
  map_add' := by intro x y; ext i; simp

theorem rowReduction_divide {m : ℕ} (hm : m ≠ 0)
    (ha : rowReduction k m a = 0) : ∃ y : Gamma k, m • y = a := by
  have hd (i : Fin k) : (m : ℤ) ∣ a.val i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun ha i)
  choose y hy using hd
  have hz : ∑ i, y i = 0 := by
    apply (mul_eq_zero.mp (show (m : ℤ) * ∑ i, y i = 0 from ?_)).resolve_left
      (Nat.cast_ne_zero.mpr hm)
    rw [mul_sum]
    simp_rw [← hy]
    exact a.property
  refine ⟨⟨y,hz⟩, ?_⟩
  apply Subtype.ext
  funext i
  change m • y i = a.val i
  rw [nsmul_eq_mul, hy i]

theorem int_separating_modulus (ha : a ∉ AddSubgroup.closure (P : Set (Gamma k))) :
    ∃ n : ℕ, rowReduction k (n+1) a ∉
      (AddSubgroup.closure (P : Set (Gamma k))).map (rowReduction k (n+1)) := by
  classical
  let K := AddSubgroup.closure (P : Set (Gamma k))
  letI := gamma_quotient_fg K
  let p := QuotientAddGroup.mk' K
  obtain ⟨H,hH,hi⟩ := separate_finite ({p a,0} : Finset (Gamma k ⧸ K))
  have hn : p a ∉ H := by
    intro hx
    apply ha
    apply (QuotientAddGroup.eq_zero_iff _).mp
    apply hi (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
    rw [map_zero]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hx
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hH.index_ne_zero
  rw [Nat.succ_eq_add_one] at he
  refine ⟨n, ?_⟩
  rw [← he]
  rintro ⟨x,hx,hax⟩
  obtain ⟨y,hy⟩ := rowReduction_divide (a-x) hH.index_ne_zero
    (by rw [map_sub, hax, sub_self])
  have hy' := H.nsmul_index_mem (p y)
  rw [← map_nsmul, hy, map_sub, show p x = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hx,
    sub_zero] at hy'
  exact hn hy'

def modCombination (m : ℕ) (z : P → ZMod m) : Fin k → ZMod m :=
  ∑ i, z i • rowReduction k m i.val

theorem intCombination_mod (m : ℕ) (z : P → ℤ) :
    rowReduction k m (intCombination P z) = modCombination P m (fun i => (z i : ZMod m)) := by
  simp only [intCombination, modCombination, map_sum, map_zsmul, Int.cast_smul_eq_zsmul]

theorem modCombination_mem (m : ℕ) [NeZero m] (z : P → ZMod m) :
    modCombination P m z ∈
      (AddSubgroup.closure (P : Set (Gamma k))).map (rowReduction k m) := by
  refine ⟨_,intCombination_mem P (fun i => (z i).val), ?_⟩
  rw [intCombination_mod]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

def intMemCert : (P → ℤ) ⊕ ℕ → Prop
  | .inl z => intCombination P z = a
  | .inr n => ∀ z : P → ZMod (n+1), modCombination P (n+1) z ≠ rowReduction k (n+1) a

def intMemCertDec : DecidablePred (intMemCert P a) := by
  intro w
  cases w <;> unfold intMemCert <;> infer_instance

theorem intMemCert_exists : ∃ w, intMemCert P a w := by
  by_cases h : a ∈ AddSubgroup.closure (P : Set (Gamma k))
  · obtain ⟨z,hz⟩ := intCombination_exists P a h
    exact ⟨.inl z,hz⟩
  · obtain ⟨n,hn⟩ := int_separating_modulus P a h
    refine ⟨.inr n, ?_⟩
    intro z hz
    exact hn (hz ▸ modCombination_mem P (n+1) z)

def intMemDec : Decidable (a ∈ AddSubgroup.closure (P : Set (Gamma k))) := by
  letI := intMemCertDec P a
  obtain ⟨w,hw⟩ := codedFind (intMemCert P a) (intMemCert_exists P a)
  cases w with
  | inl z =>
    change intCombination P z = a at hw
    exact isTrue (hw ▸ intCombination_mem P z)
  | inr n =>
    apply isFalse
    intro ha
    obtain ⟨z,hz⟩ := intCombination_exists P a ha
    apply hw (fun i => (z i : ZMod (n+1)))
    rw [← intCombination_mod, hz]

end CoveringTheory
