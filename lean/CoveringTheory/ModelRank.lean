import CoveringTheory.ResidualRank
import CoveringTheory.RowRank
import CoveringTheory.KernelStep

/-! Rank and freeness of the difference lattice of a relation model. -/
namespace CoveringTheory
variable {k : ℕ}

theorem unitRow_smul_sum (b : Fin k) (z : ℤ) :
    ∑ i, (z • unitRow b) i = z := by
  simp [unitRow, smul_eq_mul]

/-- Split off the coordinate sum using the chosen base label. -/
def gammaEquiv (b : Fin k) : (Gamma k × ℤ) ≃+ (Fin k → ℤ) where
  toFun p := p.1.val + p.2 • unitRow b
  invFun a := (⟨a - (∑ i, a i) • unitRow b, by
    change ∑ i, (a i - ((∑ j, a j) • unitRow b) i) = 0
    rw [Finset.sum_sub_distrib, unitRow_smul_sum, sub_self]⟩, ∑ i, a i)
  left_inv p := by
    have he : ∑ i, (p.1.val + p.2 • unitRow b) i = p.2 := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, unitRow_smul_sum,
        show ∑ i, p.1.val i = 0 from p.1.property, zero_add]
    refine Prod.ext (Subtype.ext ?_) he
    change p.1.val + p.2 • unitRow b - (∑ i, (p.1.val + p.2 • unitRow b) i) • unitRow b = _
    rw [he, add_sub_cancel_right]
  right_inv a := sub_add_cancel _ _
  map_add' p q := by
    change p.1.val + q.1.val + (p.2 + q.2) • unitRow b = _
    rw [add_smul, add_add_add_comm]

theorem gamma_rank (b : Fin k) : Module.finrank ℤ (Gamma k) = k - 1 := by
  letI := gamma_finite k
  letI := gamma_free k
  have h := (gammaEquiv b).toIntLinearEquiv.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at h
  omega

theorem model_rank (b : Fin k) (K : AddSubgroup (Gamma k)) :
    Module.finrank ℤ (Gamma k ⧸ K) + relationRank K = k - 1 := by
  have h := quotient_rank (K := ⊤) (J := K) le_top
  rw [AddSubgroup.map_top_of_surjective _ (QuotientAddGroup.mk'_surjective K),
    (AddSubgroup.topEquiv (G := Gamma k ⧸ K)).toIntLinearEquiv.finrank_eq,
    (AddSubgroup.topEquiv (G := Gamma k)).toIntLinearEquiv.finrank_eq, gamma_rank b] at h
  rw [relationRank_eq]
  exact h

theorem model_free_iff (K : AddSubgroup (Gamma k)) :
    Module.Free ℤ (Gamma k ⧸ K) ↔ Saturated K := by
  let p := QuotientAddGroup.mk' K
  rw [saturated_iff_nsmul]
  constructor
  · intro h x n hn hx
    have he : p (n • x) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hx
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ] at he
    exact (QuotientAddGroup.eq_zero_iff _).mp
      ((smul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hn.ne'))
  · intro h
    letI := gamma_finite k
    letI : Module.Finite ℤ (Gamma k ⧸ K) :=
      Module.Finite.of_surjective p.toIntLinearMap (QuotientAddGroup.mk'_surjective K)
    letI : NoZeroSMulDivisors ℤ (Gamma k ⧸ K) := by
      constructor
      intro z q he
      by_cases hz : z = 0
      · exact Or.inl hz
      right
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective K q
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      apply h x (z^2).toNat (by have := sq_pos_of_ne_zero hz; omega)
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change p ((z^2).toNat • x) = 0
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ, Int.toNat_of_nonneg (sq_nonneg _), sq,
        mul_smul, show z • p x = 0 from he, smul_zero]
    infer_instance

end CoveringTheory
