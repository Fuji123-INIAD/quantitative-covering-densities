import CoveringTheory.ScheduleDefs
import CoveringTheory.ReverseRound

/-! The kernel of one rational Gram–Schmidt step gains exactly one rank.
All ranks and saturation tests are in the original integer row lattice. -/
namespace CoveringTheory

variable {k : ℕ}

/-- Clear the finitely many denominators occurring in a span witness. -/
theorem span_clear (K : AddSubgroup (Gamma k)) {y : Fin k → ℚ}
    (hy : y ∈ rationalSpan (K : Set (Gamma k))) :
    ∃ n : ℕ, 0 < n ∧ n • y ∈ K.map (ratRowHom k) := by
  let H := K.map (ratRowHom k)
  refine Submodule.span_induction
    (p := fun v _ => ∃ n : ℕ, 0 < n ∧ n • v ∈ H) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨1, Nat.one_pos, by rw [one_smul]; exact ⟨x,hx,rfl⟩⟩
  · exact ⟨1, Nat.one_pos, by rw [one_smul]; exact H.zero_mem⟩
  · rintro x z _ _ ⟨m,hm,hx⟩ ⟨n,hn,hz⟩
    refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
    rw [smul_add, mul_smul, mul_smul, smul_comm m n x]
    exact H.add_mem (H.nsmul_mem hx n) (H.nsmul_mem hz m)
  · rintro a x _ ⟨m,hm,hx⟩
    refine ⟨m*a.den, Nat.mul_pos hm a.den_pos, ?_⟩
    rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℚ a.den, ← mul_smul,
      Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul, smul_comm]
    exact H.zsmul_mem hx _

theorem saturated_iff_nsmul (K : AddSubgroup (Gamma k)) :
    Saturated K ↔ ∀ x : Gamma k, ∀ n : ℕ, 0 < n → n • x ∈ K → x ∈ K := by
  refine ⟨fun h _ _ hn hx => h (mem_hull_of_nsmul hn hx), ?_⟩
  intro h x hx
  obtain ⟨n, hn, y, hy, he⟩ := span_clear K (mem_hull.mp hx)
  have he' : y = n • x := by
    apply ratRow_injective
    change ratRowHom k y = ratRowHom k (n • x)
    rw [map_nsmul]
    exact he
  exact h x n hn (he' ▸ hy)

theorem saturated_kernel (Q : Gamma k →+ RowSpace k) : Saturated Q.ker := by
  rw [saturated_iff_nsmul]
  intro x n hn hx
  rw [AddMonoidHom.mem_ker, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ] at hx
  exact (smul_eq_zero.mp hx).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

theorem relationRank_strict {J K : AddSubgroup (Gamma k)}
    (h : Saturated J) (hlt : J < K) : relationRank J < relationRank K := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono hlt.le)) ?_
  intro he
  apply hlt.2
  intro x hx
  exact h (mem_hull.mpr (he.ge (mem_hull.mp (subset_hull (K : Set (Gamma k)) hx))))

theorem span_hull_eq (S : Set (Gamma k)) :
    rationalSpan (hull S : Set (Gamma k)) = rationalSpan S := by
  refine le_antisymm ?_ (Submodule.span_mono (Set.image_mono (subset_hull S)))
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact mem_hull.mp hx

theorem rank_insert_hull {K : AddSubgroup (Gamma k)} {z : Gamma k}
    (hs : Saturated K) (hz : z ∉ K) :
    relationRank (hull (insert z (K : Set (Gamma k)))) = relationRank K + 1 := by
  have hn : ratRow z ∉ rationalSpan (K : Set (Gamma k)) :=
    fun h => hz (hs (mem_hull.mpr h))
  have hne : ratRow z ≠ 0 := fun h => hn (h.symm ▸ Submodule.zero_mem _)
  have hd := Submodule.disjoint_span_singleton_of_not_mem hn
  have eq := Submodule.finrank_sup_add_finrank_inf_eq
    (rationalSpan (K : Set (Gamma k))) (Submodule.span ℚ {ratRow z})
  rw [hd.eq_bot, finrank_bot, add_zero, finrank_span_singleton hne] at eq
  rw [relationRank, span_hull_eq, rationalSpan, Set.image_insert_eq, Submodule.span_insert, sup_comm]
  exact eq

theorem step_kernel {Q : Gamma k →+ RowSpace k} {z : Gamma k}
    (hq : ∀ x, RatVec (Q x)) (hz : Q z ≠ 0) :
    (gsStep Q (Q z)).ker = hull (insert z (Q.ker : Set (Gamma k))) := by
  apply le_antisymm
  · intro x hx
    let S := insert z (Q.ker : Set (Gamma k))
    obtain ⟨q,hq'⟩ := gsCoeff_rat (hq x) (hq z)
    rw [AddMonoidHom.mem_ker, gsStep_apply, sub_eq_zero, hq'] at hx
    have hd : q.den • x - q.num • z ∈ Q.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, map_zsmul,
        ← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, hx, ← mul_smul,
        Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_pos.ne'), sub_self]
    apply (saturated_iff_nsmul _).mp (hull_saturated S) x q.den q.den_pos
    have h0 : q.den • x - q.num • z ∈ hull S := subset_hull S (Or.inr hd)
    have hz' : z ∈ hull S := subset_hull S (Or.inl rfl)
    simpa only [sub_add_cancel] using (hull S).add_mem h0 ((hull S).zsmul_mem hz' q.num)
  · refine le_trans (hull_mono ?_) (saturated_kernel (gsStep Q (Q z)))
    rintro a (rfl|ha)
    · exact gsStep_pivot hz
    · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, gsStep_apply]
      simp [show Q a = 0 from ha, gsCoeff]

theorem step_rank {Q : Gamma k →+ RowSpace k} {z : Gamma k}
    (hq : ∀ x, RatVec (Q x)) (hz : Q z ≠ 0) :
    relationRank (gsStep Q (Q z)).ker = relationRank Q.ker + 1 := by
  rw [step_kernel hq hz]
  exact rank_insert_hull (saturated_kernel Q) hz

theorem step_kernel_le {Q : Gamma k →+ RowSpace k} {z : Gamma k}
    {K : AddSubgroup (Gamma k)} (hq : ∀ x, RatVec (Q x)) (hz : Q z ≠ 0)
    (hK : Saturated K) (h : Q.ker ≤ K) (hzk : z ∈ K) :
    (gsStep Q (Q z)).ker ≤ K := by
  rw [step_kernel hq hz]
  exact (hull_mono (Set.insert_subset hzk h)).trans hK

end CoveringTheory
