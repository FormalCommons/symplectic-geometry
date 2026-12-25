/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Domination by an invertible family of operators

If a family `A : X → F →L[𝕜] G` of continuous linear maps between Banach spaces is continuous at
`z₀` and `A z₀` is invertible, then the inverses of `A z` exist and stay bounded near `z₀`, so
every `V : X → F` is `O(A z (V z))` at `z₀`.

The proof is the step that Tau Ceti writes inline in the private
`hasFDerivAt_mpullbackWithin_moserField` (`TauCeti/Geometry/Symplectic/Manifold/RelativeMoser.lean`)
and in `TauCeti.newtonMap_sub_isLittleO`, stated on its own.

## Main results

* `Asymptotics.isBigO_apply_of_continuousAt_of_isInvertible`: `V = O(A V)` near a point where
  the continuous family `A` is invertible.
-/

public section

open Filter
open scoped Topology

namespace Asymptotics

variable {𝕜 X F G : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- If `A : X → F →L[𝕜] G` is continuous at `z₀`, with `F` complete, and `A z₀` is invertible,
then every `V : X → F` is dominated near `z₀` by `z ↦ A z (V z)`. -/
theorem isBigO_apply_of_continuousAt_of_isInvertible {A : X → F →L[𝕜] G} {z₀ : X}
    (hA : ContinuousAt A z₀) (hA₀ : (A z₀).IsInvertible) (V : X → F) :
    V =O[𝓝 z₀] fun z ↦ A z (V z) := by
  have hG : ContinuousAt (fun z ↦ (A z).inverse) z₀ :=
    (hA₀.contDiffAt_map_inverse (n := 0)).continuousAt.comp hA
  refine IsBigO.of_bound (‖(A z₀).inverse‖ + 1) ?_
  filter_upwards [hA.eventually hA₀.eventually_nhds,
    hG.norm.eventually_le_const (lt_add_one _)] with z hz hzb
  calc ‖V z‖ = ‖(A z).inverse (A z (V z))‖ := by rw [hz.inverse_apply_self]
    _ ≤ ‖(A z).inverse‖ * ‖A z (V z)‖ := (A z).inverse.le_opNorm _
    _ ≤ (‖(A z₀).inverse‖ + 1) * ‖A z (V z)‖ := by gcongr

end Asymptotics

end
