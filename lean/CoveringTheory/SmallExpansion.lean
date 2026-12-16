import CoveringTheory.ElementaryRadius

namespace CoveringTheory
open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] {k : ℕ}

def configMap (s : Fin k → G) : Gamma k →+ G where
  toFun a := ∑ i, a.val i • s i
  map_zero' := by simp
  map_add' := by intros; simp [add_smul, sum_add_distrib]

theorem config_root (s : Fin k → G) (i j : Fin k) :
    configMap s (root i j) = s i - s j := by
  change (∑ l, (unitRow i l - unitRow j l) • s l) = _
  simp [sub_smul, sum_sub_distrib, unitRow, ite_smul]

theorem small_expansion [DecidableEq G] (S : Finset G) (hs : S.Nonempty)
    {r : ℝ} (hr : 1 < r) :
    ∃ F : Finset G, F.Nonempty ∧ ((F - S + S).card : ℝ) ≤ r * F.card := by
  classical
  obtain ⟨s₀,h₀⟩ := hs
  let k := S.card + 1
  let b : Fin k := ⟨0, by unfold k; omega⟩
  let s : Fin k → G := Fin.cons (α := fun _ => G) s₀ (fun i => (S.equivFin.symm i).val)
  have sur : ∀ x ∈ S, ∃ i, s i = x := by
    intro x hx
    refine ⟨(S.equivFin ⟨x,hx⟩).succ, ?_⟩
    simp [s, Fin.cons_succ]
  let K := (configMap s).ker
  letI : DecidablePred (· ∈ K) := fun a => Classical.propDecidable _
  let f : Gamma k ⧸ K →+ G := QuotientAddGroup.kerLift (configMap s)
  have hf : Function.Injective f := QuotientAddGroup.kerLift_injective _
  have hk : 2 ≤ k := Nat.succ_le_succ (card_pos.mpr ⟨s₀,h₀⟩)
  let t := elementarySteps k (r-1)
  have ht : k - 1 < t := steps_gt hk (sub_pos.mpr hr)
  let E := layer b K (t-1)
  have he : E.Nonempty := card_pos.mp (volume_pos b K (t-1))
  refine ⟨E.image f, he.image _, ?_⟩
  have incl : E.image f - S + S ⊆ (layer b K t).image f := by
    intro x hx
    obtain ⟨z,hz,y,hy,rfl⟩ := mem_add.mp hx
    obtain ⟨w,hw,u,hu,rfl⟩ := mem_sub.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    obtain ⟨i,rfl⟩ := sur y hy
    obtain ⟨j,rfl⟩ := sur u hu
    have hm (l : Fin k) : quotientMark K b l ∈ shape b K :=
      mem_image_of_mem _ (mem_image_of_mem _ (mem_univ l))
    refine mem_image.mpr ⟨a + quotientMark K b i - quotientMark K b j, ?_, ?_⟩
    · rw [← demand_sub_shape b K t (by omega)]
      exact mem_sub.mpr ⟨_,mem_add.mpr ⟨_,ha,_,hm i,rfl⟩,_,hm j,rfl⟩
    · rw [map_sub, map_add]
      change f a + configMap s (root i b) - configMap s (root j b) = _
      rw [config_root, config_root]
      abel
  apply (Nat.cast_le.mpr (card_le_card incl) : (_ : ℝ) ≤ _).trans
  rw [card_image_of_injective _ hf,card_image_of_injective _ hf]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (volume_pos b K (t-1)) : (0 : ℝ) < _)).mp
  exact (growth_ratio b K t ht).trans ((steps_ratio hk (sub_pos.mpr hr)).trans_eq (by ring))

end CoveringTheory
