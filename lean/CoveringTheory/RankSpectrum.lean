import CoveringTheory.RankStrata
import CoveringTheory.CompactOrderFreq
import CoveringTheory.RadiusBound

namespace CoveringTheory
attribute [local instance] membershipTopology
variable {k j : ℕ}

theorem iterated_spectrum {X : Type*} [TopologicalSpace X] (Z : ℕ → Set X)
    {f : X → ℝ} (hf : Continuous f) (hc : ∀ n ≤ j, IsCompact (Z n))
    (hd : ∀ n < j, derivedSet (Z (n+1)) = Z n)
    {i : ℕ} (hi : i ≤ j) :
    derivedSet^[i] (f '' Z j) ⊆ f '' Z (j-i) := by
  induction i with
  | zero => exact Set.Subset.rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have h := (derivedSet_mono _ _ (ih (by omega))).trans (derived_image (hc _ (Nat.sub_le _ _)) hf)
    have he : derivedSet (Z (j-i)) = Z (j-(i+1)) := by
      simpa only [show j-(i+1)+1 = j-i by omega] using hd (j-(i+1)) (by omega)
    rw [he] at h
    exact h

theorem bot_avoiding (k : ℕ) : RootAvoiding (⊥ : AddSubgroup (Gamma k)) := by
  intro i l h he
  have hh := congrArg (fun x : Gamma k => x.val l) (AddSubgroup.mem_bot.mp he)
  simp [root,unitRow,h] at hh

theorem zero_Y (k : ℕ) : familyY k 0 = {⊥} := by
  ext K
  exact ⟨fun h => rank_zero_eq (Nat.eq_zero_of_le_zero h.2),fun h => by
    obtain rfl : K = ⊥ := h
    exact ⟨bot_avoiding k,(relationRank_bot k).le⟩⟩

theorem zero_X (k : ℕ) : familyX k 0 = {⊥} := by
  ext K
  simp only [familyX,Set.mem_setOf_eq,zero_Y,Set.mem_singleton_iff]
  exact ⟨And.right,fun h => ⟨h.symm ▸ saturated_bot,h⟩⟩

theorem derived_subsingleton {X : Type*} [TopologicalSpace X] [T1Space X]
    {S : Set X} (hs : S.Subsingleton) : derivedSet S = ∅ := by
  apply Set.eq_empty_iff_forall_not_mem.mpr
  intro x hx
  have h := (isClosed_iff_derivedSet_subset S).mp hs.finite.isClosed hx
  obtain ⟨y,hy,hn⟩ := accPt_iff_nhds.mp (mem_derivedSet.mp hx) _ Filter.univ_mem
  exact hn (hs hy.2 h)

theorem derived_zero (k : ℕ) :
    derivedSet (familyX k 0) = ∅ ∧ derivedSet (familyY k 0) = ∅ := by
  letI := membership_t2 (Gamma k)
  rw [zero_X,zero_Y]
  exact ⟨derived_subsingleton (Set.subsingleton_singleton), derived_subsingleton Set.subsingleton_singleton⟩

variable [NeZero k]
def RankSpectrumBound (k : ℕ) [NeZero k] (j : ℕ) (Z : ℕ → Set (AddSubgroup (Gamma k))) : Prop :=
  (∀ i ≤ j, derivedSet^[i] (freq (0 : Fin k) '' Z j) ⊆ freq 0 '' Z (j-i)) ∧
  derivedSet^[j] (freq (0 : Fin k) '' Z j) ⊆ {1/(k : ℝ)} ∧
  derivedSet^[j+1] (freq (0 : Fin k) '' Z j) = ∅

theorem rank_spectrum (hk : 2 ≤ k) (Z : ℕ → Set (AddSubgroup (Gamma k)))
    (hc : ∀ n, IsClosed (Z n)) (hd : ∀ n < j, derivedSet (Z (n+1)) = Z n)
    (hz : Z 0 = {⊥}) : RankSpectrumBound k j Z := by
  letI := membership_compact (Gamma k)
  have h := fun i (hi : i ≤ j) => iterated_spectrum Z (freq_continuous 0 hk)
    (fun n _ => (hc n).isCompact) hd hi
  have ht := h j le_rfl
  rw [Nat.sub_self,hz,Set.image_singleton,freq_bot] at ht
  refine ⟨h,ht,?_⟩
  rw [Function.iterate_succ_apply']
  exact derived_subsingleton (fun _ hx _ hy => Set.subsingleton_singleton (ht hx) (ht hy))

theorem rank_spectrum_Y (hk : 2 ≤ k) (hj : j ≤ k-1) : RankSpectrumBound k j (familyY k) :=
  rank_spectrum hk _ (closed_Y k) (fun _ h => derived_Y (by omega)) (zero_Y k)

theorem rank_spectrum_X (hk : 2 ≤ k) (hj : j < k-1) : RankSpectrumBound k j (familyX k) :=
  rank_spectrum hk _ (closed_X k) (fun _ h => derived_X (by omega)) (zero_X k)

end CoveringTheory
