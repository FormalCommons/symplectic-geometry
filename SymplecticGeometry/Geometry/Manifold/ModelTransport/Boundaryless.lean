/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.ModelTransport.Boundaryless

/-!
# Topology of the boundaryless model of a manifold

Tau Ceti's `TauCeti.BoundarylessModel I M` is a copy of `M` with the same topology, and
`TauCeti/Geometry/Manifold/ModelTransport/Boundaryless.lean` gives it the separation, compactness
and connectedness instances of `M`. This file adds the two more that the library needs, and puts
the copy's atlas on `M` itself.

## Main results

* `TauCeti.BoundarylessModel.instSigmaCompactSpace`: the copy of a σ-compact space is
  σ-compact.
* `TauCeti.BoundarylessModel.instSecondCountableTopology`: the copy of a second countable space
  is second countable.
* `ModelWithCorners.boundarylessChartedSpace I M`: for a boundaryless model `I` on `E`, the
  charted space structure of `M` on `E` whose charts are the charts of `M` followed by `I`, the
  atlas of `TauCeti.BoundarylessModel I M` read on `M`. It is a `def`, to be used as a local
  instance, so that `M` keeps its charts on `H`. `ModelWithCorners.boundarylessChartedSpace_atlas`
  and `ModelWithCorners.chartAt_boundarylessChartedSpace_toPartialEquiv` describe its charts.

Tau Ceti builds the same structure inside its proofs, as a `let`, for instance in
`TauCeti.IsRegularValue.singularHomologyMap_eq_ncard_smul`; here it is a named `def` with lemmas.
-/

public section

namespace TauCeti.BoundarylessModel

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M]

/-- The model copy of a σ-compact space is σ-compact. -/
instance instSigmaCompactSpace [SigmaCompactSpace M] :
    SigmaCompactSpace (BoundarylessModel I M) :=
  inferInstanceAs (SigmaCompactSpace M)

/-- The model copy of a second countable space is second countable. -/
instance instSecondCountableTopology [SecondCountableTopology M] :
    SecondCountableTopology (BoundarylessModel I M) :=
  inferInstanceAs (SecondCountableTopology M)

end TauCeti.BoundarylessModel

namespace ModelWithCorners

open TauCeti

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) [I.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- For a boundaryless model `I` on `E`, the charted space structure of `M` on `E` whose charts
are those of `M` followed by the homeomorphism `I : H ≃ₜ E`: the atlas of
`TauCeti.BoundarylessModel I M`, read on `M`. Not an instance, since `M` is charted on `H`. -/
@[instance_reducible]
def boundarylessChartedSpace : ChartedSpace E M :=
  inferInstanceAs (ChartedSpace E (BoundarylessModel I M))

/-- The atlas of `boundarylessChartedSpace I M` is that of `TauCeti.BoundarylessModel I M`: the
charts of `M` followed by `I`. -/
theorem boundarylessChartedSpace_atlas :
    @atlas E _ M _ (I.boundarylessChartedSpace M) = BoundarylessModel.chart I '' atlas H M :=
  BoundarylessModel.atlas_eq I

variable {M} in
/-- The preferred chart of `boundarylessChartedSpace I M` at `x` is, as a partial equivalence,
the preferred chart of `M` at `x` extended by `I`. -/
theorem chartAt_boundarylessChartedSpace_toPartialEquiv (x : M) :
    (@chartAt E _ M _ (I.boundarylessChartedSpace M) x).toPartialEquiv =
      (chartAt H x).extend I := by
  have h := BoundarylessModel.chartAt_eq I (M := M) x
  simp only [BoundarylessModel.coe_homeomorph_symm] at h
  exact (congrArg (fun e ↦ e.toPartialEquiv) h).trans
    (BoundarylessModel.chart_toPartialEquiv I _)

end ModelWithCorners

end
