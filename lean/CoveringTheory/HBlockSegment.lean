import CoveringTheory.HBlockGap
namespace CoveringTheory
open Finset

def hStart (b : ℕ) : ℤ := if 0 < b then 1 else 0
def hOne (b : ℕ) : ℤ := if b = 1 then 1 else 0
def hExtra (k b : ℕ) : ℤ := (b-k:ℕ)
def hDef (k b : ℕ) : ℤ := k * hStart b + hExtra k b - b

variable {B : ℤ → ℕ} {k n : ℕ} {u v i : ℤ} (h : HGap B k n)

include h

theorem h_prev (hv : 0 < B v) : ∃ i, 0 < B i ∧ i + (B i:ℤ) = v := by
  obtain ⟨i,⟨hi,hh⟩,hm⟩ := Int.exists_greatest_of_bdd
    (P := fun i => i < v ∧ 0 < B i) ⟨v,fun _ h => h.1.le⟩ (h.1 v)
  obtain ⟨hh',hz⟩ := h.2.1 _ hh
  refine ⟨_,hh,?_⟩
  by_cases he : i + (B i:ℤ) < v
  · have := hm _ ⟨he,hh'⟩
    omega
  by_contra hn
  have := hz v hi (by omega)
  omega

theorem h_startsum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (hz : f 0 = 0)
    (hi : 0 < B i) :
    ∑ z ∈ Ico i (i+(B i:ℤ)), f (B z) = f (B i) := by
  apply sum_eq_single_of_mem _ (mem_Ico.mpr ⟨le_rfl,by omega⟩)
  intro z hzi hn
  obtain ⟨hu,hv⟩ := mem_Ico.mp hzi
  rw [(h.2.1 i hi).2 _ (by omega) hv,hz]

theorem h_segment (hu : 0 < B u) (hv : 0 < B v) (huv : u ≤ v) :
    (∑ i ∈ Ico u v, (B i:ℤ)) = v-u := by
  induction v using WellFounded.induction (measure (fun v : ℤ => (v-u).toNat)).wf with
  | h v ih =>
  by_cases he : u = v
  · subst v; simp
  obtain ⟨i,hi,rfl⟩ := h_prev h hv
  have hui : u ≤ i := by
    by_contra! hi'
    have := (h.2.1 i hi).2 _ hi' (by omega)
    omega
  rw [← Ico_union_Ico_eq_Ico hui (by omega : i ≤ i + (B i:ℤ)),sum_union
    (disjoint_left.mpr (by intro a ha hb; exact (not_le.mpr (mem_Ico.mp ha).2) (mem_Ico.mp hb).1)),
    h_startsum h (fun b => (b:ℤ)) rfl hi,ih i (by change (i-u).toNat < (i+(B i:ℤ)-u).toNat;omega) hi hui]
  omega


theorem h_segment_def (hu : 0 < B u) (hv : 0 < B v) (huv : u ≤ v) :
    (∑ i ∈ Ico u v, hDef k (B i)) = k * (∑ i ∈ Ico u v, hStart (B i)) +
      (∑ i ∈ Ico u v, hExtra k (B i)) - (v-u) := by
  simp only [hDef,sum_sub_distrib,sum_add_distrib,← mul_sum,h_segment h hu hv huv]

omit h in
theorem h_def_bound (k b : ℕ) : ((k:ℤ)-1) * hOne b ≤ hDef k b ∧ 0 ≤ hDef k b := by
  unfold hDef hStart hOne hExtra
  split_ifs <;> simp <;> omega

omit h in
theorem h_sum_bound (k : ℕ) (B : ℤ → ℕ) (W : Finset ℤ) :
    ((k:ℤ)-1) * (∑ i ∈ W, hOne (B i)) ≤ ∑ i ∈ W, hDef k (B i) := by
  rw [mul_sum]
  exact sum_le_sum fun _ _ => (h_def_bound k _).1

theorem h_forced_one {j : ℕ} (hj : j < B i - k) :
    B (i - ((k:ℤ)*n-k+1) + j) = 1 := by
  have he := h.2.2 i (by omega) j hj.le
  have hn := h.2.2 i (by omega) (j+1) hj
  rw [Nat.cast_add,Nat.cast_one,← add_assoc] at hn
  by_contra hne
  have := (h.2.1 _ he).2 (i - ((k:ℤ)*n-k+1) + j + 1) (by omega) (by omega)
  omega

end CoveringTheory
