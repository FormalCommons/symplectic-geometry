/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Topology
public import SymplecticGeometry.Topology.Algebra.Module.Multilinear.Topology

/-!
# Continuous scalar multiplication by a larger field on continuous alternating maps

Let `𝕜'` be a normed algebra over the nontrivially normed field `𝕜`, acting continuously on `F`
compatibly with `𝕜`. Then `𝕜'` acts continuously, jointly in the scalar and the map, on the
space `E [⋀^ι]→L[𝕜] F` of continuous alternating maps
(`ContinuousAlternatingMap.instContinuousSMulOfIsScalarTower`), for any topological space `E`
with a `𝕜`-module structure.

As Mathlib's `ContinuousAlternatingMap.instContinuousSMul` does for `𝕜' = 𝕜`, the proof pulls the
instance back along the embedding `ContinuousAlternatingMap.isEmbedding_toContinuousMultilinearMap`
from `ContinuousMultilinearMap.instContinuousSMulOfIsScalarTower`.
-/

public section

namespace ContinuousAlternatingMap

variable {𝕜 𝕜' ι E F : Type*}
  [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [Module 𝕜' F] [IsScalarTower 𝕜 𝕜' F] [ContinuousSMul 𝕜' F]

/-- A normed algebra `𝕜'` over `𝕜` that acts continuously on `F`, compatibly with `𝕜`, acts
continuously on the continuous `𝕜`-alternating maps into `F`. -/
instance instContinuousSMulOfIsScalarTower : ContinuousSMul 𝕜' (E [⋀^ι]→L[𝕜] F) :=
  isEmbedding_toContinuousMultilinearMap.continuousSMul continuous_id
    (toContinuousMultilinearMap_smul _ _)

end ContinuousAlternatingMap
