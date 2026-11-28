/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Hom.ContinuousEval
import Mathlib.Topology.Compactness.Compact

/-!
# Maps sending a compact set into an open set

Let `𝓕` be a type of bundled maps `X → Y` with a topology for which evaluation `𝓕 × X → Y` is
jointly continuous (`ContinuousEval`). Then the maps sending a compact set `K` into an open set
`U` form an open subset of `𝓕` (`ContinuousEval.isOpen_setOfPred_mapsTo`). For `C(X, Y)` with
the compact-open topology this is Mathlib's `ContinuousMap.isOpen_setOfPred_mapsTo`; here it
follows from the tube lemma `IsCompact.eventually_forall_of_forall_eventually`.
-/

public section

open Set Filter Topology

namespace ContinuousEval

variable {𝓕 X Y : Type*} [FunLike 𝓕 X Y] [TopologicalSpace 𝓕] [TopologicalSpace X]
  [TopologicalSpace Y] [ContinuousEval 𝓕 X Y]

/-- If evaluation `𝓕 × X → Y` is jointly continuous, the maps sending a compact set `K` into an
open set `U` form an open set. -/
theorem isOpen_setOfPred_mapsTo {K : Set X} (hK : IsCompact K) {U : Set Y} (hU : IsOpen U) :
    IsOpen {f : 𝓕 | MapsTo f K U} :=
  isOpen_iff_mem_nhds.2 fun _ hf ↦ hK.eventually_forall_of_forall_eventually fun _ hx ↦
    continuous_eval.continuousAt.eventually_mem (hU.mem_nhds (hf hx))

end ContinuousEval

end
