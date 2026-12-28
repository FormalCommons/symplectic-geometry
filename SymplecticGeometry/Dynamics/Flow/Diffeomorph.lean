/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Dynamics.Flow.Diffeomorph

/-!
# Time maps of a flow as local diffeomorphisms

A flow whose time maps are all `C^n` acts by `C^n` diffeomorphisms (Tau Ceti's
`Flow.toDiffeomorph`). This file records the consequence that each time map is a local
diffeomorphism, at every point, so that the API of Mathlib's `IsLocalDiffeomorphAt` and of
Tau Ceti's constructions on local diffeomorphisms applies to the time maps.

## Main results

In the namespace `Flow`:

* `isLocalDiffeomorph`: if the time maps of a flow are `C^n`, each of them is a `C^n` local
  diffeomorphism;
* `isLocalDiffeomorphAt`: the same at a given point.
-/

public section

open scoped Manifold

namespace Flow

variable {𝕜 τ E H M : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace τ] [AddGroup τ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners 𝕜 E H} {n : WithTop ℕ∞} {g : Flow τ M}

/-- **The time maps of a flow are local diffeomorphisms.** If every time map of `g` is `C^n`,
then the time map `g t` is a `C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph (hg : ∀ t, ContMDiff I I n (g t)) (t : τ) :
    IsLocalDiffeomorph I I n (g t) := by
  simpa using (g.toDiffeomorph hg t).isLocalDiffeomorph

/-- If every time map of `g` is `C^n`, then the time map `g t` is a `C^n` local diffeomorphism
at each point `y`. -/
theorem isLocalDiffeomorphAt (hg : ∀ t, ContMDiff I I n (g t)) (t : τ) (y : M) :
    IsLocalDiffeomorphAt I I n (g t) y :=
  g.isLocalDiffeomorph hg t y

end Flow

end
