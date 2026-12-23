/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The loop of a continuous periodic function

A continuous function `f : 𝕜 → X` of period `p` descends to the circle `AddCircle p`, by
Mathlib's `Function.Periodic.lift`. This file bundles the descended map as a continuous map.

## Main definitions

* `Function.Periodic.liftContinuousMap`: the continuous map `AddCircle p → X` of a continuous
  `p`-periodic function, with `Function.Periodic.liftContinuousMap_coe` for its values.
-/

public section

namespace Function.Periodic

variable {𝕜 X : Type*} [AddCommGroup 𝕜] [TopologicalSpace 𝕜] [TopologicalSpace X] {p : 𝕜}
  {f : 𝕜 → X}

/-- The continuous map `AddCircle p → X` of a continuous `p`-periodic function `f`, sending the
class of `t` to `f t` (`Function.Periodic.liftContinuousMap_coe`). -/
def liftContinuousMap (hp : Periodic f p) (hf : Continuous f) : C(AddCircle p, X) :=
  ⟨hp.lift, continuous_coinduced_dom.2 hf⟩

theorem liftContinuousMap_def (hp : Periodic f p) (hf : Continuous f) :
    hp.liftContinuousMap hf = ⟨hp.lift, continuous_coinduced_dom.2 hf⟩ :=
  (rfl)

/-- The continuous map of a periodic function sends the class of `t` to `f t`. -/
@[simp]
theorem liftContinuousMap_coe (hp : Periodic f p) (hf : Continuous f) (t : 𝕜) :
    hp.liftContinuousMap hf t = f t :=
  hp.lift_coe t

end Function.Periodic
