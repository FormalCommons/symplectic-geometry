/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import SymplecticGeometry.Analysis.Normed.Operator.LowerBound

/-!
# Domination by an invertible family of operators

If a family `A : X → F →L[𝕜] G` of continuous linear maps between normed spaces is continuous at
`z₀` and `A z₀` is invertible, then the maps `A z` are bounded below by one constant near `z₀`,
so every `V : X → F` is `O(A z (V z))` at `z₀`. No completeness is needed: `A z₀` is bounded
below, `‖v‖ ≤ ‖(A z₀)⁻¹‖ * ‖A z₀ v‖`, and `Filter.Tendsto.eventually_norm_le_mul_norm_apply` passes
that bound to the nearby `A z` without inverting them.

The statement is the step that Tau Ceti writes inline in the private
`hasFDerivAt_mpullbackWithin_moserField` (`TauCeti/Geometry/Symplectic/Manifold/RelativeMoser.lean`)
and in `TauCeti.newtonMap_sub_isLittleO`, stated on its own. Those proofs bound the inverses of
`A z` near `z₀`, which needs `F` complete; the proof here does not.

## Main results

* `Asymptotics.isBigO_apply_of_continuousAt_of_isInvertible`: `V = O(A V)` near a point where
  the continuous family `A` is invertible.
-/

public section

open Filter
open scoped Topology

namespace Asymptotics

variable {𝕜 X F G : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- If `A : X → F →L[𝕜] G` is continuous at `z₀` and `A z₀` is invertible, then every
`V : X → F` is dominated near `z₀` by `z ↦ A z (V z)`. -/
theorem isBigO_apply_of_continuousAt_of_isInvertible {A : X → F →L[𝕜] G} {z₀ : X}
    (hA : ContinuousAt A z₀) (hA₀ : (A z₀).IsInvertible) (V : X → F) :
    V =O[𝓝 z₀] fun z ↦ A z (V z) := by
  obtain ⟨e, he⟩ := hA₀
  -- `A z₀` is bounded below, with constant `‖e⁻¹‖`.
  have hbelow (v : F) : ‖v‖ ≤ ‖(e.symm : G →L[𝕜] F)‖ * ‖A z₀ v‖ := by
    calc ‖v‖ = ‖(e.symm : G →L[𝕜] F) (A z₀ v)‖ := by rw [← he]; simp
      _ ≤ ‖(e.symm : G →L[𝕜] F)‖ * ‖A z₀ v‖ := ContinuousLinearMap.le_opNorm _ _
  refine IsBigO.of_bound (2 * ‖(e.symm : G →L[𝕜] F)‖) ?_
  filter_upwards [hA.tendsto.eventually_norm_le_mul_norm_apply hbelow] with z hz
  exact hz (V z)

end Asymptotics

end
