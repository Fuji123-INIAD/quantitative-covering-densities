import CoveringTheory.ExtensionSpace

namespace CoveringTheory

def gammaEnc (k : ℕ) : Encodable (Gamma k) :=
  Encodable.ofLeftInverse (fun a : Gamma k => a.val)
    (fun v => if h : ∑ i, v i = 0 then ⟨v,h⟩ else 0)
    (fun a => by simp [show ∑ i, a.val i = 0 from a.property])

attribute [local instance] gammaEnc

def codedFind {α : Type} [Encodable α] [Inhabited α] (P : α → Prop)
    [DecidablePred P] (h : ∃ a, P a) : {a // P a} :=
  let f := fun n => (Encodable.decode (α := α) n).getD default
  have he : ∃ n, P (f n) := by
    obtain ⟨a,ha⟩ := h
    exact ⟨Encodable.encode a,by simpa [f,Encodable.encodek] using ha⟩
  ⟨f (Nat.find he), Nat.find_spec he⟩

end CoveringTheory
