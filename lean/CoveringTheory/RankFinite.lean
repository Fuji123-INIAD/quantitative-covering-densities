import CoveringTheory.ModelRank

namespace CoveringTheory
variable {k : ℕ} {K J : AddSubgroup (Gamma k)}

theorem rank_top (b : Fin k) : relationRank (⊤ : AddSubgroup (Gamma k)) = k-1 := by
  rw [relationRank_eq,(AddSubgroup.topEquiv (G := Gamma k)).toIntLinearEquiv.finrank_eq,
    gamma_rank b]

theorem torsion_image (h : K ≤ J) (he : relationRank J ≤ relationRank K) :
    J.map (QuotientAddGroup.mk' K) ≤ AddCommGroup.torsion (Gamma k ⧸ K) := by
  have hs : rationalSpan (K : Set (Gamma k)) = rationalSpan (J : Set (Gamma k)) :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.image_mono h)) he
  rintro _ ⟨a,ha,rfl⟩
  have hm : ratRow a ∈ rationalSpan (K : Set (Gamma k)) := by
    rw [hs]; exact Submodule.subset_span ⟨_,ha,rfl⟩
  obtain ⟨n,hn,y,hy,heq⟩ := span_clear K hm
  have hya : y = n • a := by
    apply ratRow_injective
    change ratRowHom k y = ratRowHom k (n • a)
    rw [map_nsmul,heq];rfl
  rw [AddCommGroup.mem_torsion,isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨n,hn,?_⟩
  rw [← map_nsmul,← hya]
  exact (QuotientAddGroup.eq_zero_iff _).mpr hy

theorem fg_torsion_finite (G : Type*) [AddCommGroup G] [AddGroup.FG G] :
    Finite (AddCommGroup.torsion G) := by
  letI : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  letI : AddGroup.FG (AddCommGroup.torsion G) :=
    Module.Finite.iff_addGroup_fg.mp (lattice_finite _)
  apply AddCommGroup.finite_of_fg_torsion
  intro x
  obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    ((AddCommGroup.mem_torsion G _).mp x.property)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,Subtype.ext he⟩

theorem same_rank_finite (K : AddSubgroup (Gamma k)) :
    {J : AddSubgroup (Gamma k) | K ≤ J ∧ relationRank J ≤ relationRank K}.Finite := by
  letI := gamma_quotient_fg K
  let T := AddCommGroup.torsion (Gamma k ⧸ K)
  have ht : (T : Set (Gamma k ⧸ K)).Finite := Set.finite_coe_iff.mpr (fg_torsion_finite _)
  let p := QuotientAddGroup.mk' K
  apply (ht.finite_subsets.image (fun S => (AddSubgroup.closure S).comap p)).subset
  rintro J ⟨hj,hr⟩
  refine ⟨(J.map p : Set (Gamma k ⧸ K)),torsion_image hj hr,?_⟩
  dsimp only [p]
  rw [AddSubgroup.closure_eq,QuotientAddGroup.comap_map_mk',sup_eq_right.mpr hj]

theorem full_rank_finite (b : Fin k) (hK : relationRank K = k-1) :
    Finite (Gamma k ⧸ K) := by
  letI := gamma_quotient_fg K
  have h := torsion_image (K := K) (J := ⊤) le_top (by rw [hK,rank_top b])
  rw [AddSubgroup.map_top_of_surjective _ (QuotientAddGroup.mk'_surjective K)] at h
  apply AddCommGroup.finite_of_fg_torsion
  exact fun x => (AddCommGroup.mem_torsion _ x).mp (h (AddSubgroup.mem_top x))

end CoveringTheory
