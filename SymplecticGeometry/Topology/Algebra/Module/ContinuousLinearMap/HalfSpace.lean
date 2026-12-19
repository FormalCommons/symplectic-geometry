/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Half-spaces cut out by a continuous linear functional

For a nonzero continuous linear functional `f` on a real topological vector space `E`, the set
`{x | 0 < f x}` has closure `{x | 0 ≤ f x}`, and `{x | 0 ≤ f x}` has interior `{x | 0 < f x}` and
frontier the hyperplane `{x | f x = 0}`.

Each is the corresponding fact for `Ioi 0` or `Ici 0` in `ℝ`, pulled back along `f`: a nonzero
continuous linear functional is an open map (`ContinuousLinearMap.isOpenMap_of_ne_zero`), and the
preimage of a closure, an interior or a frontier under a continuous open map is the closure, the
interior or the frontier of the preimage.

The closed half-space `{x | 0 ≤ f x}` is closed for every continuous `f`, zero or not. So on a
proper space it is itself a proper space (`ProperSpace.of_isClosed`), and its closed balls are
compact.

## Main results

* `ContinuousLinearMap.closure_setOfPred_pos`: `closure {x | 0 < f x} = {x | 0 ≤ f x}`.
* `ContinuousLinearMap.interior_setOfPred_nonneg`: `interior {x | 0 ≤ f x} = {x | 0 < f x}`.
* `ContinuousLinearMap.frontier_setOfPred_nonneg`: `frontier {x | 0 ≤ f x} = {x | f x = 0}`.
* `ContinuousLinearMap.properSpace_setOfPred_nonneg`: on a proper real vector space, the closed
  half-space `{x | 0 ≤ f x}` is a proper space, for any continuous linear functional `f`.
-/

public section

open Set

namespace ContinuousLinearMap

section Nonzero

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [ContinuousAdd E] [Module ℝ E]
  [ContinuousSMul ℝ E] (f : StrongDual ℝ E) (hf : f ≠ 0)
include hf

/-- The closure of the set where a nonzero continuous linear functional `f` is positive is the
set where it is nonnegative. -/
theorem closure_setOfPred_pos : closure {x : E | 0 < f x} = {x : E | 0 ≤ f x} := by
  rw [← preimage_ofPred_eq, ← preimage_ofPred_eq,
    ← (f.isOpenMap_of_ne_zero hf).preimage_closure_eq_closure_preimage f.continuous]
  exact congrArg _ (closure_Ioi 0)

/-- The interior of the set where a nonzero continuous linear functional `f` is nonnegative is
the set where it is positive. -/
theorem interior_setOfPred_nonneg : interior {x : E | 0 ≤ f x} = {x : E | 0 < f x} := by
  rw [← preimage_ofPred_eq, ← preimage_ofPred_eq,
    ← (f.isOpenMap_of_ne_zero hf).preimage_interior_eq_interior_preimage f.continuous]
  exact congrArg _ interior_Ici

/-- The frontier of the set where a nonzero continuous linear functional `f` is nonnegative is
the hyperplane where it vanishes. -/
theorem frontier_setOfPred_nonneg : frontier {x : E | 0 ≤ f x} = {x : E | f x = 0} := by
  rw [← preimage_ofPred_eq, ← preimage_ofPred_eq,
    ← (f.isOpenMap_of_ne_zero hf).preimage_frontier_eq_frontier_preimage f.continuous]
  exact congrArg _ frontier_Ici

end Nonzero

/-- The closed half-space `{x | 0 ≤ f x}` of a continuous linear functional `f` on a proper real
vector space with a pseudometric is proper, as a closed subset: its closed balls are compact. -/
instance properSpace_setOfPred_nonneg {E : Type*} [AddCommGroup E] [PseudoMetricSpace E]
    [Module ℝ E] [ProperSpace E] (f : StrongDual ℝ E) : ProperSpace {x : E | 0 ≤ f x} :=
  .of_isClosed (isClosed_le continuous_const f.continuous)

end ContinuousLinearMap

end
