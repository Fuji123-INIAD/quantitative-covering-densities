import CoveringTheory.FiniteTrunc

namespace CoveringTheory
attribute [local instance] membershipTopology
open Filter Topology
variable {k j : ℕ} {x : Bool} {U : ℕ → RowTests k} {g : AddSubgroup (Gamma k) → ℝ}

def UniformBelow (x : Bool) (j : ℕ) (U : ℕ → RowTests k) (g : AddSubgroup (Gamma k) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ K ∈ ambientFamily k x j,
    g (finiteTrunc x (U n) K) ≤ g K ∧ g K < g (finiteTrunc x (U n) K) + ε

theorem uniform_trunc (hu : Monotone U) (he : ∀ a, ∃ n, a ∈ U n)
    (hg : MonotoneOn g (ambientFamily k x j)) :
    ContinuousOn g (ambientFamily k x j) ↔ UniformBelow x j U g := by
  letI := membership_compact (Gamma k)
  have hc : IsCompact (ambientFamily k x j) := by
    cases x
    · exact (closed_Y k j).isCompact
    · exact (closed_X k j).isCompact
  rw [Metric.continuousOn_iff']
  constructor
  · intro h ε hε
    let p := fun (D : Set (AddSubgroup (Gamma k))) =>
      ∀ᶠ n in atTop, ∀ K ∈ D, g (finiteTrunc x (U n) K) ≤ g K ∧
        g K < g (finiteTrunc x (U n) K) + ε
    change p (ambientFamily k x j)
    apply hc.induction_on (p := p)
    · exact Eventually.of_forall fun _ _ h => h.elim
    · intro A B hab hb
      exact hb.mono fun _ hn K hK => hn K (hab hK)
    · intro A B ha hb
      exact (ha.and hb).mono fun _ hn K hK => hK.elim (hn.1 K) (hn.2 K)
    intro K hK
    refine ⟨{L | L ∈ ambientFamily k x j ∧ K ≤ L ∧ dist (g L) (g K) < ε},?_,?_⟩
    · exact inter_mem self_mem_nhdsWithin
        (inter_mem (mem_nhdsWithin_of_mem_nhds ((cone_open K).mem_nhds (by simp))) (h K hK ε hε))
    · apply (finiteTrunc_eventual x K hu he).mono
      rintro n hn L ⟨hl,hle,hlt⟩
      obtain ⟨hm,hs,_⟩ := finiteTrunc_spec (U n) hl
      refine ⟨hg hm hl hs,?_⟩
      rw [Real.dist_eq,abs_lt] at hlt
      linarith only [hlt.2,hg hK hm (hn L hle)]
  · intro h K hK ε hε
    obtain ⟨n,hn⟩ := (h ε hε).exists
    have ht := finiteTrunc_local x (U n) K
    filter_upwards [self_mem_nhdsWithin, ht.filter_mono nhdsWithin_le_nhds] with L hL heq
    have hh := hn L hL
    rw [heq] at hh
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [hh.1,hh.2,(hn K hK).1,(hn K hK).2]

end CoveringTheory
