import CoveringTheory.ScheduleArithmetic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace CoveringTheory
open Finset

noncomputable def threshold (ε : ℝ) (s : ℕ) : ℝ :=
  Real.sqrt 2 / ((1+ε)^((s : ℝ)⁻¹) - 1)

noncomputable def linearThreshold (q : ℕ) (ε : ℝ) (s : ℕ) : ℝ :=
  threshold ε q * s / q

noncomputable def nonlinearBound (q : ℕ) (ε : ℝ) := scheduleBound (threshold ε) q

noncomputable def linearBound (q : ℕ) (ε : ℝ) := scheduleBound (linearThreshold q ε) q

noncomputable def energy (a : ℕ → ℝ) (q s : ℕ) := a s ^ 2 + correction a q s

noncomputable def profile (q s : ℕ) := energy (fun i => (i : ℝ)) q s

noncomputable def comparisonC (q : ℕ) : ℝ := profile q (min q 7) / (q:ℝ)^2

end CoveringTheory
