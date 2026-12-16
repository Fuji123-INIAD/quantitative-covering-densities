import CoveringTheory.RootMultiplicity

/-! A spanning forest with signed paths. An edge internal to a component
closes a nonzero circulation, even if it reverses a previous edge. -/
namespace CoveringTheory
open Finset

variable {k : ℕ}

def flow (z : Edge k → ℤ) : Gamma k := ∑ i, z i • edgeRoot i

theorem flow_add (z w : Edge k → ℤ) : flow (z+w) = flow z + flow w := by
  simp [flow, add_zsmul, sum_add_distrib]

theorem flow_neg (z : Edge k → ℤ) : flow (-z) = -flow z := by
  simp [flow, sum_neg_distrib]

def pulse (e : Edge k) : Edge k → ℤ := fun i => if i = e then 1 else 0

theorem flow_pulse (e : Edge k) : flow (pulse e) = edgeRoot e := by
  simp [flow, pulse, ite_smul]

def UnitFlow (s : Finset (Edge k)) (z : Edge k → ℤ) : Prop :=
  ∀ i, -1 ≤ z i ∧ z i ≤ 1 ∧ (z i ≠ 0 → i ∈ s)

def Paths (s : Finset (Edge k)) (c : Fin k → Fin k) : Prop :=
  ∀ x y, c x = c y → ∃ z, UnitFlow s z ∧ flow z = root x y ∧
    ∀ i, z i ≠ 0 → c i.val.1 = c x

def mergeLabel (a b x : Fin k) := if x = b then a else x

theorem merge_card (c : Fin k → Fin k) (a b : Fin k) (hne : c a ≠ c b) :
    (univ.image (mergeLabel (c a) (c b) ∘ c)).card < (univ.image c).card := by
  apply card_lt_card
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    simp only [Function.comp_apply, mergeLabel]
    split <;> exact mem_image_of_mem _ (mem_univ _)
  · intro h
    obtain ⟨x,_,hx⟩ := mem_image.mp (h (mem_image_of_mem c (mem_univ b)))
    simp only [Function.comp_apply, mergeLabel] at hx
    split at hx <;> contradiction

theorem join_paths {s : Finset (Edge k)} {c : Fin k → Fin k} {e : Edge k}
    (he : e ∉ s) (h : Paths s c) (hne : c e.val.1 ≠ c e.val.2)
    {x y : Fin k} (hx : c x = c e.val.1) (hy : c y = c e.val.2) :
    ∃ z, UnitFlow (insert e s) z ∧ flow z = root x y ∧
      ∀ i, z i ≠ 0 → c i.val.1 = c e.val.1 ∨ c i.val.1 = c e.val.2 := by
  obtain ⟨u,hu,fu,cu⟩ := h x e.val.1 hx
  obtain ⟨v,hv,fv,cv⟩ := h e.val.2 y hy.symm
  refine ⟨u + pulse e + v, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨ul,ur,us⟩ := hu i
    obtain ⟨vl,vr,vs⟩ := hv i
    simp only [Pi.add_apply, pulse, mem_insert]
    by_cases hi : i = e
    · subst i
      have h1 : u e = 0 := Classical.byContradiction fun hu' => he (us hu')
      have h2 : v e = 0 := Classical.byContradiction fun hv' => he (vs hv')
      simp [h1,h2]
    rw [if_neg hi]
    have hd : u i = 0 ∨ v i = 0 := by
      by_contra! hn
      exact hne (hx.symm.trans ((cu i hn.1).symm.trans (cv i hn.2)))
    refine ⟨by omega, by omega, fun hn => Or.inr ?_⟩
    by_cases hi' : u i = 0
    · exact vs (by omega)
    · exact us hi'
  · rw [flow_add, flow_add, fu, fv, flow_pulse]
    unfold edgeRoot
    simp only [← mark_sub_mark x, sub_add_sub_cancel]
  · intro i hi
    by_cases hi' : i = e
    · subst i; exact Or.inl rfl
    by_cases hu' : u i = 0
    · right
      apply cv i
      simpa [pulse,hi',hu'] using hi
    · exact Or.inl ((cu i hu').trans hx)

theorem paths_insert {s : Finset (Edge k)} {c : Fin k → Fin k} {e : Edge k}
    (he : e ∉ s) (h : Paths s c) (hne : c e.val.1 ≠ c e.val.2) :
    Paths (insert e s) (mergeLabel (c e.val.1) (c e.val.2) ∘ c) := by
  intro x y hxy
  let d := mergeLabel (c e.val.1) (c e.val.2) ∘ c
  have lab {i : Edge k} (hi : c i.val.1 = c e.val.1 ∨ c i.val.1 = c e.val.2) :
      d i.val.1 = c e.val.1 := by
    rcases hi with hi|hi <;> simp [d,mergeLabel,hi,hne]
  by_cases hc : c x = c y
  · obtain ⟨z,hz,hf,hs⟩ := h x y hc
    refine ⟨z, fun i => ⟨(hz i).1, (hz i).2.1,
      fun hi => mem_insert_of_mem ((hz i).2.2 hi)⟩,hf,?_⟩
    exact fun i hi => congrArg (mergeLabel (c e.val.1) (c e.val.2)) (hs i hi)
  have cross : (c x = c e.val.1 ∧ c y = c e.val.2) ∨
      (c y = c e.val.1 ∧ c x = c e.val.2) := by
    simp only [Function.comp_apply, mergeLabel] at hxy
    by_cases hx : c x = c e.val.2
    · by_cases hy : c y = c e.val.2
      · exact (hc (hx.trans hy.symm)).elim
      · rw [if_pos hx, if_neg hy] at hxy
        exact Or.inr ⟨hxy.symm,hx⟩
    · by_cases hy : c y = c e.val.2
      · rw [if_neg hx, if_pos hy] at hxy
        exact Or.inl ⟨hxy,hy⟩
      · rw [if_neg hx, if_neg hy] at hxy
        contradiction
  rcases cross with ⟨hx,hy⟩|⟨hy,hx⟩
  · obtain ⟨z,hz,hf,hs⟩ := join_paths he h hne hx hy
    refine ⟨z,hz,hf,fun i hi => (lab (hs i hi)).trans ?_⟩
    simp [mergeLabel,hx,hne]
  · obtain ⟨z,hz,hf,hs⟩ := join_paths he h hne hy hx
    refine ⟨-z, ?_, by rw [flow_neg,hf,root_reverse x y,neg_neg], ?_⟩
    · intro i
      obtain ⟨hl,hr,hm⟩ := hz i
      simp only [Pi.neg_apply]
      exact ⟨by omega, by omega, fun hn => hm (by omega)⟩
    · intro i hi
      refine (lab (hs i (by simpa using hi))).trans ?_
      simp [mergeLabel,hx]

/-- Each edge either closes a signed circuit or decreases the number of labels. -/
theorem forest_labels (s : Finset (Edge k))
    (acyc : ∀ z, UnitFlow s z → flow z = 0 → z = 0) :
    ∃ c : Fin k → Fin k, Paths s c ∧ (univ.image c).card + s.card ≤ k := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨id, ?_, by simp⟩
    intro x y hxy
    change x = y at hxy
    subst y
    refine ⟨0, by simp [UnitFlow], ?_, by simp⟩
    rw [← mark_sub_mark x, sub_self]
    simp [flow]
  | @insert e s he ih =>
    obtain ⟨c,h,hcard⟩ := ih (fun z hz => acyc z (fun i =>
      ⟨(hz i).1,(hz i).2.1,fun h' => mem_insert_of_mem ((hz i).2.2 h')⟩))
    have hn : c e.val.1 ≠ c e.val.2 := by
      intro hc
      obtain ⟨z,hz,hf,_⟩ := h e.val.2 e.val.1 hc.symm
      have hze : z e = 0 := Classical.byContradiction fun h' => he ((hz e).2.2 h')
      have unit : UnitFlow (insert e s) (z + pulse e) := by
        intro i
        by_cases hi : i = e
        · subst i; simp [pulse,hze]
        simpa [pulse,hi] using hz i
      have eq := acyc _ unit (by rw [flow_add,hf,flow_pulse,edgeRoot,root_reverse e.val.1,neg_add_cancel])
      have bad := congrFun eq e
      simp [pulse,hze] at bad
    refine ⟨_,paths_insert he h hn,?_⟩
    have := merge_card c _ _ hn
    rw [card_insert_of_not_mem he]
    omega

theorem signed_cycle (s : Finset (Edge k)) (hs : k - 1 < s.card) :
    ∃ z : Edge k → ℤ, UnitFlow s z ∧ flow z = 0 ∧ z ≠ 0 := by
  by_contra! h
  obtain ⟨c,_,hc⟩ := forest_labels s h
  obtain ⟨e,_⟩ := card_pos.mp (show 0 < s.card by omega)
  have hp : 0 < (univ.image c).card := card_pos.mpr ⟨_,mem_image_of_mem c (mem_univ e.val.1)⟩
  omega

end CoveringTheory
