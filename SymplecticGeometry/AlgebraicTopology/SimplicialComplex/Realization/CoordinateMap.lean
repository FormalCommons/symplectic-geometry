/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Geometric

/-!
# Geometric complexes in the coordinate space of a finite abstract complex

Let `K` be an abstract simplicial complex on a vertex type `ι` with finitely many faces, and `L`
a geometric simplicial complex in the coordinate space `ι → ℝ` whose underlying space lies in the
image of the realization of `K` under the barycentric-coordinate map. Since `K` is finite, that
map is a homeomorphism onto its image (Tau Ceti's
`AbstractSimplicialComplex.realizationHomeomorphRange`). This file defines the continuous map
`|V(L)| → |K|` from the realization of the vertex scheme of `L` that sends a point `x` to the
point of `|K|` whose barycentric coordinate vector is `L.realizationToAmbient x`.

Unlike Tau Ceti's `coordinateRealizationHomeomorph`, this needs no subdivision of `K` by `L`:
`L` may cover only a part of the realization of `K`, such as a subcomplex.

## Main definitions

* `Geometry.SimplicialComplex.coordinateRealizationMap`: the map above.

## Main results

* `Geometry.SimplicialComplex.coe_coordinateRealizationMap_apply`: the coordinate vector of the
  image of `x` is `L.realizationToAmbient x`.
-/

public section

noncomputable section

open Set AbstractSimplicialComplex

namespace Geometry.SimplicialComplex

variable {ι : Type*} {K : AbstractSimplicialComplex ι} {L : SimplicialComplex ℝ (ι → ℝ)}

/-- For a finite abstract complex `K` on `ι` and a geometric complex `L` in `ι → ℝ` whose
underlying space lies in the image of `|K|` under the barycentric-coordinate map, the continuous
map from the realization of the vertex scheme of `L` to the realization of `K` that sends `x` to
the point with coordinate vector `L.realizationToAmbient x`. -/
def coordinateRealizationMap (hK : K.faces.Finite)
    (h : L.space ⊆ range fun y : Realization K => (y.val : ι → ℝ)) :
    C(Realization L.vertexScheme, Realization K) where
  toFun x := (K.realizationHomeomorphRange hK).symm
    ⟨L.realizationToAmbient x, h (L.realizationToAmbient_mem_space x)⟩
  continuous_toFun := (Homeomorph.continuous _).comp
    (continuous_realizationToAmbient.subtype_mk _)

/-- The point of `|K|` that `coordinateRealizationMap` gives `x` has coordinate vector
`L.realizationToAmbient x`. -/
@[simp]
theorem coe_coordinateRealizationMap_apply (hK : K.faces.Finite)
    (h : L.space ⊆ range fun y : Realization K => (y.val : ι → ℝ))
    (x : Realization L.vertexScheme) :
    ⇑(coordinateRealizationMap hK h x).val = L.realizationToAmbient x := by
  rw [coordinateRealizationMap, ContinuousMap.coe_mk, coe_realizationHomeomorphRange_symm_apply]

end Geometry.SimplicialComplex

end

end
