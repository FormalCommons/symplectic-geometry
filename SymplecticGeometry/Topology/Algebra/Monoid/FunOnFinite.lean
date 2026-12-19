/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Pushing functions on finite types forward, as a continuous linear map

For `f : X → Y` between finite types, Mathlib's `FunOnFinite.linearMap R M f : (X → M) →ₗ[R]
(Y → M)` sums a function over the fibres of `f`, and `FunOnFinite.continuous_linearMap` says that
it is continuous. This file bundles the two as `FunOnFinite.continuousLinearMap R M f`.
-/

public section

namespace FunOnFinite

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [ContinuousAdd M] {X Y : Type*} [Finite X] [Finite Y]

/-- `FunOnFinite.linearMap R M f`, which sums a function over the fibres of `f : X → Y`, as a
continuous linear map. -/
noncomputable def continuousLinearMap (f : X → Y) : (X → M) →L[R] (Y → M) where
  toLinearMap := FunOnFinite.linearMap R M f
  cont := FunOnFinite.continuous_linearMap R M f

/-- As a function, `FunOnFinite.continuousLinearMap R M f` is `FunOnFinite.linearMap R M f`. -/
@[simp]
theorem coe_continuousLinearMap (f : X → Y) :
    ⇑(continuousLinearMap R M f) = FunOnFinite.linearMap R M f :=
  (rfl)

end FunOnFinite

end
