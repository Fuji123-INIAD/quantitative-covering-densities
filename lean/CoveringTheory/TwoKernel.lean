import CoveringTheory.RadiusTest
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases

/-! REV3 Example 5.6. The second coordinate identifies Γ₁ with ℤ.
The modulus zero is allowed here and represents the infinite quotient. -/
namespace CoveringTheory

def twoRoot := root (1 : Fin 2) 0

def twoMap (m : ℕ) : Gamma 2 →+ ZMod m where
  toFun a := (a.val 1 : ZMod m)
  map_zero' := by simp
  map_add' := by intros; simp

def twoKer (m : ℕ) := (twoMap m).ker

theorem two_repr (a : Gamma 2) : a.val 1 • twoRoot = a := by
  have h : a.val 0 + a.val 1 = 0 := by
    simpa [Fin.sum_univ_two] using (show ∑ i, a.val i = 0 from a.property)
  apply Subtype.ext
  funext i
  change a.val 1 * (unitRow (1 : Fin 2) i - unitRow 0 i) = a.val i
  fin_cases i <;> norm_num [unitRow]
  omega

theorem twoMap_root (m : ℕ) : twoMap m twoRoot = 1 := by
  change ((unitRow (1 : Fin 2) 1 - unitRow 0 1 : ℤ) : ZMod m) = 1
  norm_num [unitRow]

theorem twoMap_surjective (m : ℕ) [NeZero m] : Function.Surjective (twoMap m) := by
  intro z
  refine ⟨z.val • twoRoot, ?_⟩
  rw [map_nsmul, twoMap_root, Nat.smul_one_eq_cast, ZMod.natCast_zmod_val]

theorem two_mem (m : ℕ) (a : Gamma 2) : a ∈ twoKer m ↔ (m : ℤ) ∣ a.val 1 :=
  ZMod.intCast_zmod_eq_zero_iff_dvd _ _

theorem two_mem_iff (m : ℕ) (a : Gamma 2) :
    a ∈ twoKer m ↔ ∃ z : ℤ, z • (m • twoRoot) = a := by
  constructor
  · intro ha
    obtain ⟨z,hz⟩ := (two_mem m a).mp ha
    refine ⟨z,?_⟩
    rw [← natCast_zsmul, ← mul_smul, mul_comm, ← hz, two_repr]
  · rintro ⟨z,rfl⟩
    change twoMap m _ = 0
    rw [map_zsmul, map_nsmul, twoMap_root, Nat.smul_one_eq_cast, ZMod.natCast_self,
      smul_zero]

theorem twoKer_zero : twoKer 0 = ⊥ := by
  ext a
  simp [two_mem_iff, eq_comm]

theorem two_classify (K : AddSubgroup (Gamma 2)) :
    K = twoKer (addOrderOf (QuotientAddGroup.mk' K twoRoot)) := by
  ext a
  rw [two_mem, addOrderOf_dvd_iff_zsmul_eq_zero, ← map_zsmul, two_repr]
  exact (QuotientAddGroup.eq_zero_iff _).symm

theorem two_order (m : ℕ) :
    addOrderOf (QuotientAddGroup.mk' (twoKer m) twoRoot) = m := by
  have h (n : ℕ) : addOrderOf (QuotientAddGroup.mk' (twoKer m) twoRoot) ∣ n ↔ m ∣ n := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul]
    change (↑(n • twoRoot) : Gamma 2 ⧸ twoKer m) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff]
    change twoMap m _ = 0 ↔ _
    rw [map_nsmul, twoMap_root, Nat.smul_one_eq_cast, ZMod.natCast_zmod_eq_zero_iff_dvd]
  exact Nat.dvd_antisymm ((h m).mpr dvd_rfl) ((h _).mp dvd_rfl)

theorem two_avoiding (K : AddSubgroup (Gamma 2)) : RootAvoiding K ↔ twoRoot ∉ K := by
  constructor
  · intro h
    exact h 1 0 (by decide)
  · intro h i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · rw [root_reverse, K.neg_mem_iff]
      exact h
    · exact h
    · exact (hij rfl).elim

theorem two_rank (K : AddSubgroup (Gamma 2)) : relationRank K ≤ 1 := by
  have hs : rationalSpan (K : Set (Gamma 2)) ≤
      Submodule.span ℚ ({ratRow twoRoot} : Set (Fin 2 → ℚ)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,_,rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨(a.val 1 : ℚ),?_⟩
    rw [Int.cast_smul_eq_zsmul]
    change a.val 1 • ratRowHom 2 twoRoot = _
    rw [← map_zsmul, two_repr]
    rfl
  have hn : ratRow twoRoot ≠ 0 := by
    intro h
    have hh := congrFun h 1
    norm_num [ratRow, twoRoot, root, unitRow] at hh
  exact (Submodule.finrank_mono hs).trans_eq (finrank_span_singleton hn)

theorem two_family (m : ℕ) : twoKer m ∈ familyY 2 1 ↔ m ≠ 1 := by
  change RootAvoiding (twoKer m) ∧ _ ↔ _
  rw [and_iff_left (two_rank _), two_avoiding]
  change twoMap m twoRoot ≠ 0 ↔ _
  apply not_congr
  rw [twoMap_root, ← Nat.cast_one, ZMod.natCast_zmod_eq_zero_iff_dvd, Nat.dvd_one]

theorem two_cases {K : AddSubgroup (Gamma 2)} (h : RootAvoiding K) :
    K = ⊥ ∨ ∃ m : ℕ, 2 ≤ m ∧ K = twoKer m := by
  let m := addOrderOf (QuotientAddGroup.mk' K twoRoot)
  have he : K = twoKer m := two_classify K
  have hn := (two_family m).mp (he ▸ (show K ∈ familyY 2 1 from ⟨h,two_rank _⟩))
  by_cases hz : m = 0
  · exact Or.inl (he.trans (hz.symm ▸ twoKer_zero))
  · exact Or.inr ⟨m,by omega,he⟩

theorem two_saturated (K : AddSubgroup (Gamma 2)) :
    Saturated K ∧ RootAvoiding K ↔ K = ⊥ := by
  constructor
  · rintro ⟨hs,hr⟩
    rcases two_cases hr with h | ⟨m,hm,rfl⟩
    · exact h
    · have hmem := (two_mem_iff m (m • twoRoot)).mpr ⟨1, one_smul _ _⟩
      exact ((two_avoiding _).mp hr (hs (mem_hull_of_nsmul (by omega) hmem))).elim
  · rintro rfl
    refine ⟨saturated_bot, ?_⟩
    rw [← twoKer_zero]
    exact ((two_family 0).mpr (by decide)).1

theorem two_length (z : ℤ) :
    rowLength (z • twoRoot) = Real.sqrt 2 * |(z : ℝ)| := by
  have h : rowVec (z • twoRoot) = (z : ℝ) • rowVec twoRoot := by
    ext i
    rw [rowVec_apply, PiLp.smul_apply, rowVec_apply]
    exact Int.cast_mul _ _
  rw [rowLength_eq_norm, h, norm_smul, Real.norm_eq_abs, ← rowLength_eq_norm,
    twoRoot, rowLength_root (by decide), mul_comm]

theorem two_generator_length (m : ℕ) :
    rowLength (m • twoRoot) = Real.sqrt 2 * m := by
  rw [← natCast_zsmul, two_length, Int.cast_natCast, abs_of_nonneg (by positivity)]

theorem two_trunc_short {B : ℝ} {m : ℕ} (h : B < Real.sqrt 2 * m) :
    intTrunc B (twoKer m) = ⊥ := by
  apply le_bot_iff.mp
  apply (AddSubgroup.closure_le _).mpr
  rintro a ⟨ha,hle⟩
  obtain ⟨z,rfl⟩ := (two_mem_iff m a).mp ha
  by_cases hz : z = 0
  · simp [hz]
  have hz' : 1 ≤ |(z : ℝ)| := by
    have hp : 0 < |z| := abs_pos.mpr hz
    exact_mod_cast (show (1 : ℤ) ≤ |z| by omega)
  rw [← natCast_zsmul, ← mul_smul, two_length, Int.cast_mul, Int.cast_natCast,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)] at hle
  exact (not_le.mpr h ((mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hz') (Real.sqrt_nonneg _)).trans hle)).elim

theorem two_trunc_closed {B : ℝ} {m : ℕ} (h : Real.sqrt 2 * m ≤ B) :
    intTrunc B (twoKer m) = twoKer m := by
  apply le_antisymm (intTrunc_le _ _)
  intro a ha
  obtain ⟨z,rfl⟩ := (two_mem_iff m a).mp ha
  exact AddSubgroup.zsmul_mem _ (short_int _ _ ⟨(two_mem_iff m _).mpr ⟨1,one_smul _ _⟩,
    (two_generator_length m).trans_le h⟩) z

end CoveringTheory
