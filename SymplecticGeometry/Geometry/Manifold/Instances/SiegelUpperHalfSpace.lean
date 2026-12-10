/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import TauCeti.Analysis.Matrix.Normed
public import SymplecticGeometry.Analysis.Complex.SiegelUpperHalfSpace.Basic
import SymplecticGeometry.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.LocallyConvex.HahnBanach
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Submodule

/-!
# The Siegel upper half space as a complex manifold

Tau Ceti's Siegel upper half space `TauCeti.SiegelUpperHalfSpace g`, with the subspace topology,
is an open subset of the complex symmetric `g × g` matrices
(`TauCeti.SiegelUpperHalfSpace.isOpenEmbedding_toSymm`), so it is a manifold with a single chart,
modelled on the complex vector space of symmetric matrices. The model is Mathlib's submodule
`selfAdjointMatricesSubmodule (1 : Matrix (Fin g) (Fin g) ℂ)` of the matrices that are
self-adjoint for the bilinear form of the identity, which are the symmetric matrices
(`Matrix.isSelfAdjoint_one_iff_isSymm`). The chart is the inclusion `toSymm`, followed by the
homeomorphism `Homeomorph.subtype` of the identity of matrices onto that submodule.

The model space carries the `L∞` operator norm of `Matrix.Norms.Operator`. The smooth structure
does not depend on that choice, but an instance must name one. The topology of that norm agrees
with Mathlib's topology on matrices only after unfolding instances, so, as in Tau Ceti's
`TauCeti/Geometry/Manifold/Instances/GeneralLinearGroup.lean`, the file selects Tau Ceti's
`Matrix.linftyOpTopologicalSpace` as a local instance. That local instance would also change the
subspace topology of the Siegel upper half space, so the file pins that topology to the one
induced by Mathlib's topology on matrices, by the scoped instance
`TauCeti.SiegelUpperHalfSpace.instTopologicalSpaceMatrixSubtype`. To state `chartAt` or
smoothness into the matrices, `open scoped Matrix.Norms.Operator TauCeti.SiegelUpperHalfSpace`
and enable `attribute [local instance] Matrix.linftyOpTopologicalSpace`.

The model is a complex normed space, and the manifold structure is stated over every normed
field `𝕜` over which `ℂ` is a normed algebra, so the same atlas makes the Siegel upper half
space a real and a complex manifold, smooth and analytic.

## Main definitions and results

* The `ChartedSpace` instance of `TauCeti.SiegelUpperHalfSpace g` on the symmetric matrices,
  whose single chart sends `Z` to the matrix `Z` (`chartAt_eq`, `coe_chartAt_apply`), and the
  `IsManifold` instance over `𝕜`, for `𝕜 = ℂ` and `𝕜 = ℝ` alike and every order `n`.
* `TauCeti.SiegelUpperHalfSpace.contMDiff_coe`: the inclusion into the matrices is smooth, and
  `TauCeti.SiegelUpperHalfSpace.hasMFDerivAt_coe`: its differential is the inclusion of the
  model.
* `TauCeti.SiegelUpperHalfSpace.contMDiff_iff_coe_comp`: a map into the Siegel upper half space
  is smooth exactly when its matrix is.

The charted space and the `IsManifold` instance adapt Mathlib's instances `ChartedSpace ℂ ℍ`
and `IsManifold 𝓘(ℂ) ω ℍ` in `Mathlib/Analysis/Complex/UpperHalfPlane/Manifold.lean`, the case
of genus one, and `contMDiff_coe` has the statement of Mathlib's `UpperHalfPlane.contMDiff_coe`.
The proof of `contMDiff_coe`, composing the smoothness of the continuous linear inclusion of the
model with that of the open embedding, adapts Tau Ceti's `Matrix.contMDiff_coe_posDefOpens` in
`TauCeti/Geometry/Manifold/Instances/PositiveDefiniteMatrix.lean`, as does the note above on
the scope to open and the local instance to enable. The local instance itself is chosen as in
the setup of Tau Ceti's `TauCeti/Geometry/Manifold/Instances/GeneralLinearGroup.lean`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.5
-/

public section

noncomputable section

open Matrix Topology
open scoped Manifold ContDiff Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace TauCeti.SiegelUpperHalfSpace

variable {g : ℕ}

/-- The topology of the Siegel upper half space, induced by Mathlib's topology on matrices. It is
the subspace topology, but stated with that topology on matrices, so that it stays the topology
of `SiegelUpperHalfSpace g` where `Matrix.linftyOpTopologicalSpace` is a local instance, as it is
in this file. The manifold instances below are stated for it; a file that enables that local
instance opens the scope `TauCeti.SiegelUpperHalfSpace` to use them. -/
scoped instance (priority := high) instTopologicalSpaceMatrixSubtype :
    TopologicalSpace (SiegelUpperHalfSpace g) :=
  @instTopologicalSpaceSubtype _ _ instTopologicalSpaceMatrix

/-- The model space: the complex symmetric matrices, as Mathlib's submodule of matrices that are
self-adjoint for the bilinear form of the identity. -/
local notation "𝒮" g => selfAdjointMatricesSubmodule (1 : Matrix (Fin g) (Fin g) ℂ)

/-- The open embedding that defines the charted space: `Z` as a symmetric matrix, in the
submodule `𝒮 g`. -/
theorem isOpenEmbedding_subtype_comp_toSymm :
    IsOpenEmbedding ((Homeomorph.subtype (Homeomorph.refl (Matrix (Fin g) (Fin g) ℂ))
      fun _ ↦ by simp : {Z : Matrix (Fin g) (Fin g) ℂ // Z.IsSymm} ≃ₜ 𝒮 g) ∘ toSymm) :=
  (Homeomorph.isOpenEmbedding _).comp isOpenEmbedding_toSymm

/-- The Siegel upper half space is a manifold with one chart, modelled on the complex symmetric
matrices: the chart sends a point to its matrix. -/
instance : ChartedSpace (𝒮 g) (SiegelUpperHalfSpace g) :=
  isOpenEmbedding_subtype_comp_toSymm.singletonChartedSpace

/-- The chart at any point sends a point `W` of the Siegel upper half space to its matrix. -/
theorem coe_chartAt_apply (Z W : SiegelUpperHalfSpace g) :
    ((chartAt (𝒮 g) Z W : 𝒮 g) : Matrix (Fin g) (Fin g) ℂ) = W := by
  rw [isOpenEmbedding_subtype_comp_toSymm.singletonChartedSpace_chartAt_eq]
  simp

/-- The chart at any point sends `W` to its matrix, as an element of the model. -/
theorem chartAt_eq (Z : SiegelUpperHalfSpace g) :
    ⇑(chartAt (𝒮 g) Z) = fun W ↦ ⟨W, by simpa using (toSymm W).property⟩ :=
  funext fun W ↦ Subtype.ext (coe_chartAt_apply Z W)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- The Siegel upper half space is a manifold modelled on the symmetric matrices, over `ℂ` and
over `ℝ`, of every order of smoothness: its atlas has a single chart. -/
instance {n : ℕ∞ω} : IsManifold 𝓘(𝕜, 𝒮 g) n (SiegelUpperHalfSpace g) :=
  isOpenEmbedding_subtype_comp_toSymm.isManifold_singleton

/-- The inclusion of the Siegel upper half space into the matrices is smooth. -/
theorem contMDiff_coe {n : ℕ∞ω} :
    ContMDiff 𝓘(𝕜, 𝒮 g) 𝓘(𝕜, Matrix (Fin g) (Fin g) ℂ) n
      ((↑) : SiegelUpperHalfSpace g → Matrix (Fin g) (Fin g) ℂ) := by
  convert (((Submodule.subtypeL (𝒮 g)).restrictScalars 𝕜).contDiff.contMDiff).comp
    (contMDiff_isOpenEmbedding (I := 𝓘(𝕜, 𝒮 g)) (n := n) isOpenEmbedding_subtype_comp_toSymm)
    using 1
  funext Z
  simp

/-- The inclusion of the Siegel upper half space into the matrices has, at every point, the
inclusion of the symmetric matrices as its differential. -/
theorem hasMFDerivAt_coe (Z : SiegelUpperHalfSpace g) :
    HasMFDerivAt 𝓘(𝕜, 𝒮 g) 𝓘(𝕜, Matrix (Fin g) (Fin g) ℂ)
      ((↑) : SiegelUpperHalfSpace g → Matrix (Fin g) (Fin g) ℂ) Z
      ((Submodule.subtypeL (𝒮 g)).restrictScalars 𝕜) := by
  have hchart : HasMFDerivAt 𝓘(𝕜, 𝒮 g) 𝓘(𝕜, 𝒮 g) (chartAt (𝒮 g) Z) Z
      (ContinuousLinearMap.id 𝕜 (𝒮 g)) := by
    simpa using TauCeti.hasMFDerivAt_extChartAt_self (I := 𝓘(𝕜, 𝒮 g)) Z
  have hfun : ((↑) : SiegelUpperHalfSpace g → Matrix (Fin g) (Fin g) ℂ) =
      (Submodule.subtypeL (𝒮 g)).restrictScalars 𝕜 ∘ chartAt (𝒮 g) Z :=
    funext fun W ↦ (coe_chartAt_apply Z W).symm
  rw [hfun]
  exact ((Submodule.subtypeL (𝒮 g)).restrictScalars 𝕜).hasMFDerivAt.comp Z hchart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- A map into the Siegel upper half space is smooth exactly when its matrix is. -/
theorem contMDiff_iff_coe_comp {f : M → SiegelUpperHalfSpace g} :
    ContMDiff I 𝓘(𝕜, 𝒮 g) n f ↔
      ContMDiff I 𝓘(𝕜, Matrix (Fin g) (Fin g) ℂ) n fun x ↦ (f x : Matrix (Fin g) (Fin g) ℂ) := by
  refine ⟨contMDiff_coe.comp, fun hf ↦ ?_⟩
  refine ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_subtype_comp_toSymm ?_
  refine ((Submodule.ClosedComplemented.of_finiteDimensional (𝒮 g)).contMDiff_iff_subtypeL_comp
    (𝕜 := 𝕜)).2 ?_
  convert hf using 2 with x
  simp

end TauCeti.SiegelUpperHalfSpace


end
