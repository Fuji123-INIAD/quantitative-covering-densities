import CoveringTheory.TransferGrid
import Mathlib.Tactic.Abel

/-! The shared lift of REV3, Lemma 3.3. A change of representative in
the target quotient is compensated by changing the offset in L. -/
namespace CoveringTheory

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V]
  {L : AddSubgroup G} {j : L →+ V} {P : G →+ V}
  {M D : ℕ} {F : Finset V}

theorem grid_offset (hd : ∀ z, P z ∈ grid j D) (hf : Transversal j D F)
    {u : V} (hu : u ∈ F) (z : G) : ∃! t : L, P z + j t - u ∈ F := by
  simpa only [sub_add_eq_add_sub] using
    hf.2 (P z - u) ((grid j D).sub_mem (hd z) (hf.1 u hu))

/-- Consistency holds for every pair of representatives and every pair
of valid offsets, before choosing any section of the target quotient. -/
theorem grid_lift_consistent (hp : Projects L j P) (hd : ∀ z, P z ∈ grid j D)
    (hf : Transversal j D F) {u : V} (hu : u ∈ F) {y z : G}
    (he : QuotientAddGroup.mk' (transferPeriod L P M) y =
      QuotientAddGroup.mk' (transferPeriod L P M) z)
    {s t : L} (hs : P y + j s - u ∈ F) (ht : P z + j t - u ∈ F) :
    QuotientAddGroup.mk' (scalePeriod G M) (y + s.val) =
      QuotientAddGroup.mk' (scalePeriod G M) (z + t.val) := by
  obtain ⟨l, hl, _, hw, hy⟩ := AddSubgroup.mem_sup.mp ((quotient_eq _ _ _).mp he)
  obtain ⟨w, hw', rfl⟩ := AddSubgroup.mem_map.mp hw
  let a : L := ⟨l, hl⟩
  have hy' : y = a.val + M • w + z := sub_eq_iff_eq_add.mp hy.symm
  have hv : P y = j a + P z := by
    rw [hy', map_add, map_add, hp, map_nsmul, show P w = 0 from hw', smul_zero, add_zero]
  have hs' : s = t - a := by
    apply (grid_offset hd hf hu y).unique hs
    rw [hv, map_sub, show j a + P z + (j t - j a) = P z + j t by abel]
    exact ht
  apply (quotient_eq _ _ _).mpr
  refine ⟨w, ?_⟩
  rw [nsmulAddMonoidHom_apply, hs', hy', AddSubgroup.coe_sub]
  abel

theorem grid_lift (hp : Projects L j P) (hd : ∀ z, P z ∈ grid j D)
    (hf : Transversal j D F) :
    ∃ X : V → (G ⧸ transferPeriod L P M) → (G ⧸ scalePeriod G M),
      ∀ u ∈ F, ∀ z : G, ∃ t : L, (P z + j t - u ∈ F) ∧
        X u (QuotientAddGroup.mk' (transferPeriod L P M) z) =
          QuotientAddGroup.mk' (scalePeriod G M) (z + t.val) := by
  classical
  let surj := QuotientAddGroup.mk'_surjective (transferPeriod L P M)
  let r := Function.surjInv surj
  let T (u : V) (hu : u ∈ F) (z : G) := (grid_offset hd hf hu z).exists.choose
  refine ⟨fun u q => if hu : u ∈ F then
    QuotientAddGroup.mk' (scalePeriod G M) (r q + (T u hu (r q)).val) else 0, ?_⟩
  intro u hu z
  simp only [dif_pos hu]
  have ht (a : G) : P a + j (T u hu a) - u ∈ F :=
    (grid_offset hd hf hu a).exists.choose_spec
  exact ⟨_, ht z, grid_lift_consistent hp hd hf hu (Function.surjInv_eq surj _) (ht _) (ht z)⟩

end CoveringTheory
