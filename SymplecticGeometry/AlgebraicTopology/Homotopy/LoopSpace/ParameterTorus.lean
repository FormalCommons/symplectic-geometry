/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ParameterTorus
import SymplecticGeometry.Topology.CompactOpen

/-!
# The torus swept by a loop of free loops on `AddCircle 1`

Tau Ceti's `TauCeti.freeLoopTorusMap ℓ` is the torus swept by a loop `ℓ` of free loops on `Circle`,
with the torus parametrized by `UnitAddCircle × UnitAddCircle`. A loop
`ℓ : C(UnitAddCircle, C(UnitAddCircle, X))` of free loops on `AddCircle (1 : ℝ)` becomes one on
`Circle` by composing with the homeomorphism
`(AddCircle.homeomorphCircle one_ne_zero).arrowCongr (Homeomorph.refl X)` of free loop spaces.
This file shows that the torus it sweeps sends `(t, s)` to `ℓ s t`, so that no reparametrization
appears.

## Main results

* `TauCeti.freeLoopTorusMap_comp_arrowCongr_homeomorphCircle`: the torus of the transported loop
  of free loops is `(t, s) ↦ ℓ s t`.
-/

public section

namespace TauCeti

variable {X : Type} [TopologicalSpace X]

/-- The torus swept by a loop `ℓ` of free loops on `AddCircle (1 : ℝ)`, moved to `Circle` through
`AddCircle.homeomorphCircle`, sends `(t, s)` to `ℓ s t`. -/
theorem freeLoopTorusMap_comp_arrowCongr_homeomorphCircle
    (ℓ : C(UnitAddCircle, C(UnitAddCircle, X))) (t s : UnitAddCircle) :
    freeLoopTorusMap
        (((AddCircle.homeomorphCircle one_ne_zero).arrowCongr
          (Homeomorph.refl X)).toContinuousMap.comp ℓ) (t, s) = ℓ s t := by
  simp

end TauCeti

end
