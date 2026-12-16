import CoveringTheory.TransferGrid

namespace CoveringTheory
open Finset

variable {G V W : Type*} [AddCommGroup G] [AddCommGroup V] [AddCommGroup W]
  {L : AddSubgroup G} {j : L →+ V} {P : G →+ V} {M D : ℕ}

theorem grid_dvd {i : W →+ V} {d : ℕ} (h : d ∣ D) : grid i d ≤ grid i D := by
  intro v hv
  obtain ⟨m,rfl⟩ := h
  change (d*m) • v ∈ i.range
  rw [Nat.mul_comm, mul_smul]
  exact i.range.nsmul_mem (show d • v ∈ i.range from hv) m

theorem common_denominator [Module.Free ℤ G] [Module.Finite ℤ G] {i : W →+ V}
    (h : RationalOn i P) : ∃ D : ℕ, 0 < D ∧ ∀ x, P x ∈ grid i D := by
  let b := Module.finBasis ℤ G
  choose f hp hf using fun a => h (b a)
  refine ⟨∏ a, f a, prod_pos (fun a _ => hp a), ?_⟩
  intro x
  rw [← b.sum_repr x, map_sum]
  apply AddSubgroup.sum_mem
  intro a ha
  rw [map_zsmul]
  exact AddSubgroup.zsmul_mem _ (grid_dvd (dvd_prod_of_mem f ha) (hf a)) _

theorem transfer_contains (hp : Projects L j P) (hd : ∀ z, P z ∈ grid j D) :
    scalePeriod G (M*D) ≤ transferPeriod L P M := by
  rintro _ ⟨z,rfl⟩
  obtain ⟨l, hl⟩ := (mem_grid _ _ _).mp (hd z)
  have h : D • z - l.val ∈ P.ker := by
    change P (D • z - l.val) = 0
    rw [map_sub, map_nsmul, hp l, hl, sub_self]
  apply AddSubgroup.mem_sup.mpr
  refine ⟨_, L.nsmul_mem l.property M, _, AddSubgroup.mem_map.mpr ⟨_, h, rfl⟩, ?_⟩
  change M • l.val + M • (D • z - l.val) = (M*D) • z
  rw [← smul_add, add_sub_cancel, mul_smul]

theorem transfer_finite [Module.Free ℤ G] [Module.Finite ℤ G]
    (hp : Projects L j P) (hr : RationalOn j P) (hm : 0 < M) :
    (transferPeriod L P M).FiniteIndex := by
  obtain ⟨d,hd,h⟩ := common_denominator hr
  letI := scalePeriod_finite G (M*d) (Nat.mul_pos hm hd)
  exact AddSubgroup.finiteIndex_of_le (transfer_contains hp h)

theorem period_map (L : AddSubgroup G) (P : G →+ V) (M : ℕ) :
    (transferPeriod L P M).map (QuotientAddGroup.mk' L) =
      (P.ker.map (nsmulAddMonoidHom M)).map (QuotientAddGroup.mk' L) := by
  apply le_antisymm _ (AddSubgroup.map_mono le_sup_right)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨l,hl,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx
  have he : QuotientAddGroup.mk' L l = 0 := QuotientAddGroup.eq_zero_iff _ |>.mpr hl
  rw [map_add, he, zero_add]
  exact ⟨_,hz,rfl⟩

/-- The finite quotient minimum gives a periodic cover of the intermediate
quotient with period the image of R. -/
theorem quotient_minimum {R : AddSubgroup G} (h : L ≤ R) [Fintype (G ⧸ R)]
    {T : Finset G} (hs : T.Nonempty) [DecidableEq (G ⧸ L)] [DecidableEq (G ⧸ R)] :
    ∃ (_ : Fintype ((G ⧸ L) ⧸ R.map (QuotientAddGroup.mk' L)))
      (b : Finset ((G ⧸ L) ⧸ R.map (QuotientAddGroup.mk' L))),
      QuotCover (QuotientAddGroup.mk' _) (T.image (QuotientAddGroup.mk' L)) b ∧
      (b.card : ℝ) / Fintype.card ((G ⧸ L) ⧸ R.map (QuotientAddGroup.mk' L)) =
        density (T.image (QuotientAddGroup.mk' R)) := by
  let e := QuotientAddGroup.quotientQuotientEquivQuotient L R h
  letI := Fintype.ofEquiv (G ⧸ R) e.symm.toEquiv
  obtain ⟨A,_,ha,he⟩ := window_attained univ (hs.image (QuotientAddGroup.mk' R))
  refine ⟨inferInstance,A.map e.symm.toEquiv.toEmbedding,?_,?_⟩
  · intro q
    obtain ⟨s,hs',hx⟩ := ha (e q) (mem_univ _)
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs'
    refine ⟨_,mem_image_of_mem _ ht,mem_map_equiv.mpr ?_⟩
    change e (q - QuotientAddGroup.mk' _ (QuotientAddGroup.mk' L t)) ∈ A
    rw [map_sub]
    exact hx
  · rw [density_finite (hs.image _), card_map, he, Fintype.card_congr e.toEquiv]

end CoveringTheory
