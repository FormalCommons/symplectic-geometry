/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Manifold
public import SymplecticGeometry.Analysis.Complex.SiegelUpperHalfSpace.Basic
public import SymplecticGeometry.LinearAlgebra.Matrix.UpperEntries
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Smoothness on the Siegel upper half space through its matrices

Tau Ceti makes its Siegel upper half space `TauCeti.SiegelUpperHalfSpace g` a complex manifold
with one chart (`TauCeti/Analysis/Complex/SiegelUpperHalfSpace/Manifold.lean`), modelled on the
coordinate space `TauCeti.SiegelUpperHalfSpace.Coordinates g` of the entries on and above the
diagonal: the chart sends `Z` to `Matrix.upperEntries Z`. Tau Ceti's scoped instance
`TauCeti.ComplexManifold.isManifold_real` makes it a real manifold with the same chart. This file
declares no manifold instance; it adds what the library uses to read smoothness through the
inclusion into the matrices, over every normed field `𝕜` over which `ℂ` is a normed algebra, so
for the real and the complex structure alike.

Smoothness into the matrices is stated for the `L∞` operator norm of `Matrix.Norms.Operator`. The
smooth structure does not depend on that choice, but an instance must name one. The topology of
that norm agrees with Mathlib's topology on matrices only after unfolding instances, so, as in Tau
Ceti's `TauCeti/Geometry/Manifold/Instances/GeneralLinearGroup.lean`, the file selects Tau Ceti's
`Matrix.linftyOpTopologicalSpace` as a local instance. That local instance would also change the
subspace topology of the Siegel upper half space, for which Tau Ceti's charted space is stated,
so the file pins that topology to the one induced by Mathlib's topology on matrices, by the
scoped instance `TauCeti.SiegelUpperHalfSpace.instTopologicalSpaceMatrixSubtype`. To state
smoothness into the matrices, `open scoped Matrix.Norms.Operator TauCeti.SiegelUpperHalfSpace`
and enable `attribute [local instance] Matrix.linftyOpTopologicalSpace`.

## Main results

* `TauCeti.SiegelUpperHalfSpace.chartAt_apply`: the chart at every point is `Matrix.upperEntries`.
* `TauCeti.SiegelUpperHalfSpace.contMDiff_coe`: the inclusion into the matrices is smooth, and
  `TauCeti.SiegelUpperHalfSpace.hasMFDerivAt_coe`: its differential is
  `Matrix.ofUpperEntriesCLM`.
* `TauCeti.SiegelUpperHalfSpace.contMDiff_iff_coe_comp`: a map into the Siegel upper half space
  is smooth exactly when its matrix is.

`contMDiff_coe` has the statement of Mathlib's `UpperHalfPlane.contMDiff_coe`, the case of genus
one. The proof of `contMDiff_iff_coe_comp` adapts Tau Ceti's
`TauCeti.SiegelUpperHalfSpace.contMDiff_iff_contMDiff_upperEntries` from holomorphic maps and
their entries to `𝕜`-smooth maps and their matrices. The proof of `contMDiff_coe`, composing the
smoothness of a continuous linear map with that of the open embedding, adapts Tau Ceti's
`Matrix.contMDiff_coe_posDefOpens` in
`TauCeti/Geometry/Manifold/Instances/PositiveDefiniteMatrix.lean`, as does the note above on the
scope to open and the local instance to enable. The local instance itself is chosen as in the
setup of Tau Ceti's `TauCeti/Geometry/Manifold/Instances/GeneralLinearGroup.lean`.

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
in this file. Tau Ceti's manifold instances are stated for it; a file that enables that local
instance opens the scope `TauCeti.SiegelUpperHalfSpace` to use them. -/
scoped instance (priority := high) instTopologicalSpaceMatrixSubtype :
    TopologicalSpace (SiegelUpperHalfSpace g) :=
  @instTopologicalSpaceSubtype _ _ instTopologicalSpaceMatrix

/-- The chart at any point sends a point `W` of the Siegel upper half space to the entries of its
matrix on and above the diagonal. -/
theorem chartAt_apply (Z W : SiegelUpperHalfSpace g) :
    chartAt (Coordinates g) Z W = upperEntries (W : Matrix (Fin g) (Fin g) ℂ) := by
  rw [isOpenEmbedding_upperEntries.singletonChartedSpace_chartAt_eq]

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- The inclusion of the Siegel upper half space into the matrices is smooth. -/
theorem contMDiff_coe {n : ℕ∞ω} :
    ContMDiff 𝓘(𝕜, Coordinates g) 𝓘(𝕜, Matrix (Fin g) (Fin g) ℂ) n
      ((↑) : SiegelUpperHalfSpace g → Matrix (Fin g) (Fin g) ℂ) := by
  convert (ofUpperEntriesCLM (p := g) 𝕜 (R := ℂ)).contDiff.contMDiff.comp
    (contMDiff_isOpenEmbedding (I := 𝓘(𝕜, Coordinates g)) (n := n) isOpenEmbedding_upperEntries)
    using 1
  funext Z
  -- The continuous linear map carries the `L∞` operator topology of this file on the matrices,
  -- and `coe_ofUpperEntriesCLM` Mathlib's; they agree after unfolding instances.
  exact (ofUpperEntries_upperEntries_coe Z).symm.trans (congrFun (coe_ofUpperEntriesCLM 𝕜) _).symm

/-- The inclusion of the Siegel upper half space into the matrices has, at every point, the map
`Matrix.ofUpperEntries` from the coordinates to the symmetric matrices as its differential. -/
theorem hasMFDerivAt_coe (Z : SiegelUpperHalfSpace g) :
    HasMFDerivAt 𝓘(𝕜, Coordinates g) 𝓘(𝕜, Matrix (Fin g) (Fin g) ℂ)
      ((↑) : SiegelUpperHalfSpace g → Matrix (Fin g) (Fin g) ℂ) Z
      (ofUpperEntriesCLM (R := ℂ) (p := g) 𝕜) := by
  have hchart : HasMFDerivAt 𝓘(𝕜, Coordinates g) 𝓘(𝕜, Coordinates g) (chartAt (Coordinates g) Z) Z
      (ContinuousLinearMap.id 𝕜 (Coordinates g)) := by
    simpa using TauCeti.hasMFDerivAt_extChartAt_self (I := 𝓘(𝕜, Coordinates g)) Z
  have hfun : ((↑) : SiegelUpperHalfSpace g → Matrix (Fin g) (Fin g) ℂ) =
      ofUpperEntriesCLM (R := ℂ) (p := g) 𝕜 ∘ chartAt (Coordinates g) Z :=
    funext fun W ↦ by
      rw [Function.comp_apply, chartAt_apply, coe_ofUpperEntriesCLM,
        ofUpperEntries_upperEntries_coe]
  rw [hfun]
  exact (ofUpperEntriesCLM (R := ℂ) (p := g) 𝕜).hasMFDerivAt.comp Z hchart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- A map into the Siegel upper half space is smooth exactly when its matrix is. -/
theorem contMDiff_iff_coe_comp {f : M → SiegelUpperHalfSpace g} :
    ContMDiff I 𝓘(𝕜, Coordinates g) n f ↔
      ContMDiff I 𝓘(𝕜, Matrix (Fin g) (Fin g) ℂ) n fun x ↦ (f x : Matrix (Fin g) (Fin g) ℂ) := by
  refine ⟨contMDiff_coe.comp, fun hf ↦ ?_⟩
  refine ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_upperEntries ?_
  convert (upperEntriesCLM (R := ℂ) (p := g) 𝕜).contDiff.comp_contMDiff hf using 1
  funext x
  -- As in `contMDiff_coe`, the two sides carry different topologies on the matrices.
  exact (congrFun (coe_upperEntriesCLM 𝕜) _).symm

end TauCeti.SiegelUpperHalfSpace

end
