import CoveringTheory.FullPatterns
namespace CoveringTheory
attribute [local instance] membershipTopology
open scoped Classical
open Filter Topology Finset
variable {k j : ℕ} {x : Bool} {K L : AddSubgroup (Gamma k)} {P : RowTests k}

noncomputable def finiteTrunc (x : Bool) (P : RowTests k) (K : AddSubgroup (Gamma k)) :=
  presented x (P.filter (· ∈ K))

theorem finiteTrunc_spec (P : RowTests k) (hk : K ∈ ambientFamily k x j) :
    finiteTrunc x P K ∈ ambientFamily k x j ∧ finiteTrunc x P K ≤ K ∧
    ∀ a ∈ P, a ∈ finiteTrunc x P K ↔ a ∈ K := by
  have hm : matchesRows P (P.filter (· ∈ K)) K := fun a ha => by simp [ha]
  have he := full_sound (full_complete (filter_subset _ _) hk hm)
  exact ⟨he.2.1,full_least he.1 hk hm,fun a ha => (he.2.2 a ha).symm.trans (hm a ha)⟩

theorem finiteTrunc_mono (x : Bool) (P : RowTests k) : Monotone (finiteTrunc x P) := by
  intro K L h
  apply (presented_le (presented_sat x _)).mpr
  intro a ha
  exact presented_subset x _ (mem_filter.mpr ((mem_filter.mp ha).imp_right fun hm => h hm))

theorem finiteTrunc_eq (x : Bool) (ht : ∀ a ∈ P, a ∈ K ↔ a ∈ L) :
    finiteTrunc x P K = finiteTrunc x P L := by
  unfold finiteTrunc
  rw [filter_congr ht]

theorem finiteTrunc_idem (P : RowTests k) (hk : K ∈ ambientFamily k x j) :
    finiteTrunc x P (finiteTrunc x P K) = finiteTrunc x P K :=
  finiteTrunc_eq x (finiteTrunc_spec P hk).2.2

theorem finiteTrunc_local (x : Bool) (P : RowTests k) (K : AddSubgroup (Gamma k)) :
    ∀ᶠ L in 𝓝 K, finiteTrunc x P L = finiteTrunc x P K :=
  membership_nhds_of P fun _ h => (finiteTrunc_eq x h).symm

theorem finiteTrunc_range (x : Bool) (P : RowTests k) :
    (Set.range (finiteTrunc x P)).Finite := by
  apply ((P.powerset.finite_toSet).image (presented x)).subset
  rintro _ ⟨K,rfl⟩
  exact ⟨P.filter (· ∈ K),mem_powerset.mpr (filter_subset _ _),rfl⟩

theorem finiteTrunc_eventual (x : Bool) (K : AddSubgroup (Gamma k)) {U : ℕ → RowTests k}
    (hu : Monotone U) (he : ∀ a, ∃ n, a ∈ U n) :
    ∀ᶠ n in atTop, ∀ L : AddSubgroup (Gamma k), K ≤ L → K ≤ finiteTrunc x (U n) L := by
  obtain ⟨P,hP⟩ := membership_fg K
  have hh : ∀ᶠ n in atTop, ∀ a ∈ P, a ∈ U n := by
    apply (Finset.eventually_all P).mpr
    intro a _
    obtain ⟨n,hn⟩ := he a
    exact (eventually_ge_atTop n).mono (fun _ h => hu h hn)
  filter_upwards [hh] with n hn L hL
  rw [← hP,AddSubgroup.closure_le]
  intro a ha
  exact presented_subset x _ (mem_filter.mpr ⟨hn a ha,
    hL (by rw [← hP]; exact AddSubgroup.subset_closure ha)⟩)

end CoveringTheory
