/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import Mathlib.Topology.Algebra.Module.UniformConvergence

/-!
# Continuous scalar multiplication by a larger field on continuous multilinear maps

Let `𝕜'` be a normed algebra over the nontrivially normed field `𝕜`, acting continuously on `F`
compatibly with `𝕜`. Then `𝕜'` acts continuously, jointly in the scalar and the map, on the
space `ContinuousMultilinearMap 𝕜 E F` with its topology of uniform convergence on
von Neumann bounded sets (`ContinuousMultilinearMap.instContinuousSMulOfIsScalarTower`). The
domains `E i` need no norm, nor even a continuous action of `𝕜`.

Mathlib's `ContinuousMultilinearMap.instContinuousSMul` gives the case `𝕜' = 𝕜`; the proof here
follows it, with one more step: the image of a `𝕜`-bounded set under a continuous multilinear
map is `𝕜`-bounded, hence `𝕜'`-bounded (`Bornology.IsVonNBounded.extend_scalars`).
-/

public section

open Bornology

namespace ContinuousMultilinearMap

variable {𝕜 𝕜' ι : Type*} {E : ι → Type*} {F : Type*}
  [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [∀ i, TopologicalSpace (E i)] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [Module 𝕜' F] [IsScalarTower 𝕜 𝕜' F] [ContinuousSMul 𝕜' F]

/-- A normed algebra `𝕜'` over `𝕜` that acts continuously on `F`, compatibly with `𝕜`, acts
continuously on the continuous `𝕜`-multilinear maps into `F`. -/
instance instContinuousSMulOfIsScalarTower :
    ContinuousSMul 𝕜' (ContinuousMultilinearMap 𝕜 E F) :=
  letI := IsTopologicalAddGroup.rightUniformSpace F
  haveI := isUniformAddGroup_of_addCommGroup (G := F)
  haveI : ContinuousSMul 𝕜 F := IsScalarTower.continuousSMul 𝕜'
  let φ : ContinuousMultilinearMap 𝕜 E F →ₗ[𝕜'] (Π i, E i) → F :=
    { toFun := (↑), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  UniformOnFun.continuousSMul_induced_of_image_bounded _ _ _ _ φ
    isEmbedding_toUniformOnFun.isInducing fun _ _ hu ↦ (hu.image_multilinear _).extend_scalars 𝕜'

end ContinuousMultilinearMap
