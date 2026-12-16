import CoveringTheory.Configuration
import CoveringTheory.RankStrata
import CoveringTheory.CompactOrderFreq

/-! REV3 Corollary B.3. The two spectra use small ambient groups as
witnesses. The realization lemmas below accept groups in every universe
by replacing the ambient group with the quotient by the relation kernel. -/
namespace CoveringTheory
open Finset
open scoped Classical
attribute [local instance] membershipTopology

def fgSpectrum (k : ℕ) : Set ℝ :=
  {r | ∃ (G : Type) (_ : AddCommGroup G) (_ : AddGroup.FG G) (S : Finset G),
    S.card = k ∧ density S = r}

def finiteSpectrum (k : ℕ) : Set ℝ :=
  {r | ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (S : Finset G),
    S.card = k ∧ density S = r}

variable {k : ℕ} [NeZero k] {G : Type*} [AddCommGroup G] {S : Finset G}

omit [NeZero k] [AddCommGroup G] in
theorem spectrum_labels (hs : S.card = k) :
    ∃ s : Fin k → G, Function.Injective s ∧ univ.image s = S := by
  let e := (equivFinOfCardEq hs).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (e i).property
  · intro hx
    exact mem_image.mpr ⟨e.symm ⟨x,hx⟩,mem_univ _,by simp⟩

theorem spectrum_full_rank [Fintype G] (s : Fin k → G) :
    relationRank (configMap s).ker = k-1 := by
  let K := (configMap s).ker
  have hh : hull (K : Set (Gamma k)) = ⊤ := by
    apply top_unique
    intro x _
    apply mem_hull_of_nsmul (n := Fintype.card G) Fintype.card_pos
    change configMap s (Fintype.card G • x) = 0
    rw [map_nsmul, card_nsmul_eq_zero]
  change relationRank K = _
  rw [← rank_top (0 : Fin k), ← hh, relationRank, relationRank, span_hull_eq]

theorem fgSpectrum_eq (k : ℕ) [NeZero k] :
    fgSpectrum k = freq (0 : Fin k) '' familyY k (k-1) := by
  ext r
  constructor
  · rintro ⟨G,ag,fg,S,hS,rfl⟩
    obtain ⟨s,hi,h⟩ := spectrum_labels hS
    refine ⟨(configMap s).ker, ⟨(config_injective _).mp hi,
      (membership_rank_mono le_top).trans_eq (rank_top 0)⟩, ?_⟩
    rw [config_density,h]
  · rintro ⟨K,hK,rfl⟩
    exact ⟨Gamma k ⧸ K,inferInstance,gamma_quotient_fg K,shape 0 K,shape_card 0 K hK.1,rfl⟩

theorem finiteSpectrum_eq (k : ℕ) [NeZero k] :
    finiteSpectrum k = freq (0 : Fin k) ''
      {K | K ∈ familyY k (k-1) ∧ relationRank K = k-1} := by
  ext r
  constructor
  · rintro ⟨G,ag,fi,S,hS,rfl⟩
    obtain ⟨s,hi,h⟩ := spectrum_labels hS
    have hr := spectrum_full_rank s
    refine ⟨(configMap s).ker, ⟨⟨(config_injective _).mp hi,hr.le⟩,hr⟩, ?_⟩
    rw [config_density,h]
  · rintro ⟨K,⟨hK,hr⟩,rfl⟩
    letI := full_rank_finite 0 hr
    exact ⟨Gamma k ⧸ K,inferInstance,Fintype.ofFinite _,shape 0 K,shape_card 0 K hK.1,rfl⟩

theorem density_mem_fgSpectrum [AddGroup.FG G] (hs : S.card = k) :
    density S ∈ fgSpectrum k := by
  obtain ⟨s,hi,h⟩ := spectrum_labels hs
  rw [fgSpectrum_eq]
  refine ⟨(configMap s).ker, ⟨(config_injective _).mp hi,
    (membership_rank_mono le_top).trans_eq (rank_top 0)⟩, ?_⟩
  rw [config_density,h]

theorem density_mem_finiteSpectrum [Fintype G] (hs : S.card = k) :
    density S ∈ finiteSpectrum k := by
  obtain ⟨s,hi,h⟩ := spectrum_labels hs
  have hr := spectrum_full_rank s
  rw [finiteSpectrum_eq]
  refine ⟨(configMap s).ker, ⟨⟨(config_injective _).mp hi,hr.le⟩,hr⟩, ?_⟩
  rw [config_density,h]

theorem finite_spectrum_closure (hk : 2 ≤ k) :
    fgSpectrum k = closure (finiteSpectrum k) := by
  letI := membership_compact (Gamma k)
  have hf := freq_continuous (0 : Fin k) hk
  rw [fgSpectrum_eq, finiteSpectrum_eq]
  refine Set.Subset.antisymm ?_ (closure_minimal
    (Set.image_subset _ (fun _ h => h.1)) (((closed_Y k (k-1)).isCompact.image hf).isClosed))
  have h := image_closure_subset_closure_image
    (s := {K | K ∈ familyY k (k-1) ∧ relationRank K = k-1}) hf
  rw [exact_dense_Y le_rfl] at h
  exact h

theorem finite_spectrum_rational {r : ℝ} (hr : r ∈ finiteSpectrum k) :
    ∃ q : ℚ, (q : ℝ) = r := by
  obtain ⟨G,ag,fi,S,hs,rfl⟩ := hr
  refine ⟨(window univ S : ℚ) / Fintype.card G, ?_⟩
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    density_finite (card_pos.mp (hs.symm ▸ NeZero.pos k))]

theorem finite_spectrum_max (hk : 2 ≤ k) :
    ∃ r : ℚ, (r : ℝ) ∈ finiteSpectrum k ∧ IsGreatest (fgSpectrum k) (r : ℝ) := by
  have hne : (familyY k (k-1)).Nonempty := by
    refine ⟨⊥, ⟨?_, (membership_rank_mono bot_le).trans_eq (rank_top 0)⟩⟩
    intro i j hij h
    have he := root_sqLength hij
    rw [show root i j = 0 from h] at he
    simp [sqLength] at he
  obtain ⟨K,hK,hmax⟩ := freq_max 0 hk hne
  obtain ⟨L,hL,hle,hr,_⟩ := extend_Y le_rfl hK ∅
  have hf : freq 0 L ∈ finiteSpectrum k := by
    rw [finiteSpectrum_eq]
    exact ⟨L,⟨hL,hr⟩,rfl⟩
  obtain ⟨q,hq⟩ := finite_spectrum_rational hf
  refine ⟨q,?_⟩
  rw [hq,fgSpectrum_eq]
  refine ⟨hf,⟨L,hL,rfl⟩,?_⟩
  rintro _ ⟨J,hJ,rfl⟩
  exact (hmax J hJ).trans (freq_mono 0 hle)

end CoveringTheory
