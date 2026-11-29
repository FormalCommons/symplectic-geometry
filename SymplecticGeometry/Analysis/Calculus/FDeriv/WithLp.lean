/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.WithLp

import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Differentiability of `WithLp.toLp` into `PiLp`

The map `WithLp.toLp p : (Π i, E i) → PiLp p E` is a continuous linear equivalence, hence
differentiable. This file records this in the four forms `Differentiable`, `DifferentiableAt`,
`DifferentiableOn` and `DifferentiableWithinAt`, tagged `@[fun_prop]`. Together with Mathlib's
`@[fun_prop]` rules for maps into a product (`differentiableAt_pi''` and its variants), they let
`fun_prop` prove that `fun x ↦ WithLp.toLp p (fun i ↦ F x i)` is differentiable from the
differentiability of each component `fun x ↦ F x i`.

They are the `Differentiable` counterparts of Mathlib's `PiLp.contDiff_toLp`
(`Mathlib/Analysis/Calculus/ContDiff/WithLp.lean`).
-/

public section

open WithLp

namespace PiLp

variable {𝕜 ι : Type*} {E : ι → Type*}
variable [NontriviallyNormedField 𝕜] [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [Finite ι] {p : ENNReal} [Fact (1 ≤ p)]

/-- The map `WithLp.toLp p` from `Π i, E i` to `PiLp p E` is differentiable. -/
@[fun_prop]
theorem differentiable_toLp : Differentiable 𝕜 (toLp p : (Π i, E i) → PiLp p E) := by
  have := Fintype.ofFinite ι
  exact (continuousLinearEquiv p 𝕜 E).symm.differentiable

/-- The map `WithLp.toLp p` from `Π i, E i` to `PiLp p E` is differentiable at every point. -/
@[fun_prop]
theorem differentiableAt_toLp {f : Π i, E i} :
    DifferentiableAt 𝕜 (toLp p : (Π i, E i) → PiLp p E) f :=
  Differentiable.differentiableAt differentiable_toLp

/-- The map `WithLp.toLp p` from `Π i, E i` to `PiLp p E` is differentiable on every set. -/
@[fun_prop]
theorem differentiableOn_toLp {s : Set (Π i, E i)} :
    DifferentiableOn 𝕜 (toLp p : (Π i, E i) → PiLp p E) s :=
  Differentiable.differentiableOn differentiable_toLp

/-- The map `WithLp.toLp p` from `Π i, E i` to `PiLp p E` is differentiable within every set at
every point. -/
@[fun_prop]
theorem differentiableWithinAt_toLp {s : Set (Π i, E i)} {f : Π i, E i} :
    DifferentiableWithinAt 𝕜 (toLp p : (Π i, E i) → PiLp p E) s f :=
  DifferentiableAt.differentiableWithinAt differentiableAt_toLp

end PiLp

end
