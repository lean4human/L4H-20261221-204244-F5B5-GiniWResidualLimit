import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field

open Filter Topology

noncomputable def giniWIndicator (x : ℝ) : ℝ :=
  2 / x - (x - 1) * (1 - Real.sqrt (1 - 4 / x^2))

def wishpool_target_prop : Prop :=
  (∀ x : ℝ, 2 ≤ x → 0 ≤ giniWIndicator x) ∧
    Tendsto giniWIndicator atTop (𝓝 0)
