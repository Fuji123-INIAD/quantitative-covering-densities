import CoveringTheory.HBlockSegment
import CoveringTheory.HBlockArith

namespace CoveringTheory

noncomputable def hEnergy (k : ℕ) (σ w : ℝ) (b : ℕ) : ℝ :=
  (hStart b : ℝ) + w * ((hExtra k b : ℝ) - (hOne b : ℝ)) - σ

end CoveringTheory
