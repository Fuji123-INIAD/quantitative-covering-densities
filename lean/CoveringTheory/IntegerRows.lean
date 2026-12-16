import CoveringTheory.BranchDecision
import CoveringTheory.Model

namespace CoveringTheory
open Finset
attribute [local instance] gammaEnc presentMem
variable {k : ℕ}

def projectionCert (P : RowTests k) (s : Fin k → Gamma k) : Prop :=
  (∀ i, s i ∈ presented true P) ∧ ∀ a ∈ P, configMap s a = a

def projectionDec (P : RowTests k) (s : Fin k → Gamma k) :
    Decidable (projectionCert P s) := by unfold projectionCert; infer_instance

attribute [local instance] projectionDec

theorem projection_exists (b : Fin k) (P : RowTests k) :
    ∃ s, projectionCert P s := by
  let K := presented true P
  letI := (model_free_iff K).mpr (presented_sat true P rfl)
  let q := (QuotientAddGroup.mk' K).toIntLinearMap
  obtain ⟨g,hg⟩ := Module.projective_lifting_property q LinearMap.id
    (QuotientAddGroup.mk'_surjective K)
  let f : Gamma k →ₗ[ℤ] Gamma k := LinearMap.id - g.comp q
  refine ⟨fun i => f (root i b), ?_, ?_⟩
  · intro i
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change q (root i b - g (q (root i b))) = 0
    rw [map_sub,← LinearMap.comp_apply,hg,LinearMap.id_apply,sub_self]
  · intro a ha
    have hz : q a = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (presented_subset true P ha)
    change ∑ i, a.val i • f (root i b) = a
    simp only [← map_zsmul,← map_sum,root_expansion]
    change a - g (q a) = a
    rw [hz,map_zero,sub_zero]

theorem projection_generates {P : RowTests k} {s : Fin k → Gamma k} (h : projectionCert P s) :
    presented false (univ.image s) = presented true P := by
  apply le_antisymm
  · apply (presented_le (x := false) (fun _ => presented_sat true P rfl)).mpr
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact h.1 i
  · let g := configMap s - AddMonoidHom.id (Gamma k)
    letI := gamma_free k
    have hs : Saturated g.ker := by
      rw [saturated_iff_nsmul]
      intro a n hn ha
      rw [AddMonoidHom.mem_ker,map_nsmul,← Nat.cast_smul_eq_nsmul ℤ] at ha
      exact (smul_eq_zero.mp ha).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
    have hl : presented true P ≤ g.ker :=
      (presented_le (fun _ => hs)).mpr fun a ha => sub_eq_zero.mpr (h.2 a ha)
    intro a ha
    have he : configMap s a = a := sub_eq_zero.mp (show configMap s a - a = 0 from hl ha)
    rw [← he]
    change (∑ i, a.val i • s i) ∈ _
    exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _
      (presented_subset false (univ.image s) (mem_image_of_mem _ (mem_univ i))) _

def zeroConfig (k : ℕ) : Inhabited (Fin k → Gamma k) := ⟨0⟩
attribute [local instance] zeroConfig

def integerRows (b : Fin k) (x : Bool) (P : RowTests k) : RowTests k :=
  if x then univ.image (codedFind (projectionCert P) (projection_exists b P)).val else P

theorem integerRows_eq (b : Fin k) (x : Bool) (P : RowTests k) :
    presented false (integerRows b x P) = presented x P := by
  cases x
  · rfl
  · exact projection_generates (codedFind (projectionCert P) (projection_exists b P)).property

end CoveringTheory
