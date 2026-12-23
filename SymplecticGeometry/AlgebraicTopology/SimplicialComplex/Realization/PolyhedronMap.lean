/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Support
import SymplecticGeometry.Topology.ContinuousMap.Basic

/-!
# Simplicial maps between polyhedra

For a simplicial map `f : K → K'` of abstract simplicial complexes and families of faces `P` of
`K` and `P'` of `K'` with `P.map f ≤ P'`, the realization of `f` sends the polyhedron of `P`
(`AbstractSimplicialComplex.realizationPolyhedron`) into that of `P'`, and so restricts to a
continuous map between the polyhedra. For the identity of `K` and `P ≤ Q`, this map is the
inclusion of the polyhedron of `P` into that of `Q`.

## Main definitions

* `PreAbstractSimplicialComplex.SimplicialMap.polyhedronMap`: for a simplicial map `f : K → K'`
  with `P.map f ≤ P'`, the realization of `f` restricted to the polyhedra of `P` and `P'`.

## Main results

* `PreAbstractSimplicialComplex.SimplicialMap.mapsTo_realizationMap_realizationPolyhedron`: for
  `P.map f ≤ P'`, the realization of `f` maps the polyhedron of `P` into that of `P'`.
* `PreAbstractSimplicialComplex.SimplicialMap.realizationMap_mem_realizationPolyhedron_map_iff`:
  for injective `f`, the realization of `f` sends a point into the polyhedron of `P.map f` exactly
  when the point lies in the polyhedron of `P`.
* `PreAbstractSimplicialComplex.SimplicialMap.polyhedronMap_id`: the map of polyhedra of the
  identity is the inclusion of polyhedra.
* `PreAbstractSimplicialComplex.SimplicialMap.polyhedronMap_comp`: the map of polyhedra of a
  composite of simplicial maps is the composite of their maps of polyhedra.
-/

public section

noncomputable section

open AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex.SimplicialMap

variable {ι κ : Type*} [DecidableEq κ] {K : AbstractSimplicialComplex ι}
  {K' : AbstractSimplicialComplex κ} {P : PreAbstractSimplicialComplex ι}
  {P' : PreAbstractSimplicialComplex κ}
  (f : SimplicialMap K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex)

/-- For a simplicial map `f : K → K'` and families of faces `P` of `K` and `P'` of `K'` with
`P.map f ≤ P'`, the realization of `f` sends the polyhedron of `P` into that of `P'`. -/
theorem mapsTo_realizationMap_realizationPolyhedron (h : P.map f ≤ P') :
    Set.MapsTo f.realizationMap (realizationPolyhedron K P) (realizationPolyhedron K' P') :=
  fun x hx ↦ mem_realizationPolyhedron.mpr <| h <| by
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
    exact mem_map_iff.mpr ⟨_, mem_realizationPolyhedron.mp hx, rfl⟩

/-- For an injective simplicial map `f : K → K'`, the realization of `f` sends a point into the
polyhedron of the image `P.map f` exactly when the point lies in the polyhedron of `P`. -/
theorem realizationMap_mem_realizationPolyhedron_map_iff (hf : Function.Injective f)
    {x : Realization K} :
    f.realizationMap x ∈ realizationPolyhedron K' (P.map f) ↔ x ∈ realizationPolyhedron K P := by
  rw [mem_realizationPolyhedron, mem_realizationPolyhedron,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
    image_mem_map_iff hf]

/-- For a simplicial map `f : K → K'` and families of faces `P` of `K` and `P'` of `K'` with
`P.map f ≤ P'`, the realization of `f` restricted to a continuous map from the polyhedron of `P`
to that of `P'` (`SimplicialMap.mapsTo_realizationMap_realizationPolyhedron`). -/
def polyhedronMap (h : P.map f ≤ P') :
    C(realizationPolyhedron K P, realizationPolyhedron K' P') where
  toFun := Subtype.map f.realizationMap (f.mapsTo_realizationMap_realizationPolyhedron h)
  continuous_toFun := f.realizationMap.continuous.subtype_map _

/-- The map of polyhedra of `f` is the realization of `f`. -/
@[simp]
theorem coe_polyhedronMap_apply (h : P.map f ≤ P') (x : realizationPolyhedron K P) :
    (f.polyhedronMap h x : Realization K') = f.realizationMap x :=
  (rfl)

/-- For `P ≤ Q`, the map of polyhedra of the identity of `K` is the inclusion of the polyhedron of
`P` into that of `Q`. -/
theorem polyhedronMap_id [DecidableEq ι] {Q : PreAbstractSimplicialComplex ι} (h : P ≤ Q) :
    (SimplicialMap.id K.toPreAbstractSimplicialComplex).polyhedronMap (map_id_le _ h) =
      ContinuousMap.inclusion (s := realizationPolyhedron K P)
        (t := realizationPolyhedron K Q)
        (realizationPolyhedron_mono h) := by
  ext x : 2
  rw [coe_polyhedronMap_apply, realizationMap_id, ContinuousMap.id_apply,
    ContinuousMap.inclusion_apply]

/-- For simplicial maps `f : K → K'` and `g : K' → K''`, the map of polyhedra of `g ∘ f` is the
composite of the maps of polyhedra of `f` and `g`. -/
theorem polyhedronMap_comp {μ : Type*} [DecidableEq μ] {K'' : AbstractSimplicialComplex μ}
    {P'' : PreAbstractSimplicialComplex μ}
    (g : SimplicialMap K'.toPreAbstractSimplicialComplex K''.toPreAbstractSimplicialComplex)
    (hf : P.map f ≤ P') (hg : P'.map g ≤ P'')
    (hgf : P.map (g.comp f) ≤ P'' := map_comp_le hf hg) :
    (g.comp f).polyhedronMap hgf = (g.polyhedronMap hg).comp (f.polyhedronMap hf) := by
  ext x : 2
  rw [coe_polyhedronMap_apply, realizationMap_comp, ContinuousMap.comp_apply,
    ContinuousMap.comp_apply, coe_polyhedronMap_apply, coe_polyhedronMap_apply]

end PreAbstractSimplicialComplex.SimplicialMap

end
