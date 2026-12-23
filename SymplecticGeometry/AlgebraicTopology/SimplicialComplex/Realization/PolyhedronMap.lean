/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.SimplicialApproximation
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

For a simplicial approximation `f` of a continuous map `ψ : |K| → |K'|` (Tau Ceti's
`PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation`), the straight-line homotopy
`IsSimplicialApproximation.homotopy` from the realization of `f` to `ψ` keeps the barycentric
support of each point inside that of `ψ x`, so it stays in every polyhedron that contains `ψ x`.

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
* `IsSimplicialApproximation.support_homotopy_apply_subset` (in the namespace
  `PreAbstractSimplicialComplex.SimplicialMap`): at every time, the straight-line homotopy from
  `|f|` to `ψ` sends `x` to a point whose support lies in that of `ψ x`.
* `IsSimplicialApproximation.homotopy_apply_mem_realizationPolyhedron` (same namespace):
  that homotopy stays in each polyhedron that contains `ψ x`.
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

namespace PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation

variable {α β : Type*} [DecidableEq β] {K : AbstractSimplicialComplex α}
  {K' : AbstractSimplicialComplex β}
  {f : SimplicialMap K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex}
  {ψ : C(Realization K, Realization K')}

/-- At every time, the straight-line homotopy from the realization of a simplicial approximation
`f` of `ψ` to `ψ` sends a point `x` to a point whose barycentric support lies in that of `ψ x`. -/
theorem support_homotopy_apply_subset (hf : f.IsSimplicialApproximation ψ) (t : unitInterval)
    (x : Realization K) : (hf.homotopy (t, x)).val.support ⊆ (ψ x).val.support := by
  intro w hw
  rw [coe_homotopy_apply, AffineMap.lineMap_apply_module] at hw
  rcases Finset.mem_union.1 (Finsupp.support_add hw) with hw | hw
  · have := Finsupp.support_smul hw
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap] at this
    exact isSimplicialApproximation_iff.1 hf x this
  · exact Finsupp.support_smul hw

/-- If `ψ x` lies in the polyhedron of a precomplex `M`, then so does the straight-line homotopy
from the realization of a simplicial approximation of `ψ` to `ψ`, at `x` and at every time. -/
theorem homotopy_apply_mem_realizationPolyhedron (hf : f.IsSimplicialApproximation ψ)
    {M : PreAbstractSimplicialComplex β} (t : unitInterval) {x : Realization K}
    (hx : ψ x ∈ realizationPolyhedron K' M) : hf.homotopy (t, x) ∈ realizationPolyhedron K' M :=
  mem_realizationPolyhedron.2 <| M.isRelLowerSet_faces.mem_of_le (mem_realizationPolyhedron.1 hx)
    (hf.support_homotopy_apply_subset t x)
    (K'.isRelLowerSet_faces.prop_of_mem (support_mem K' _))

end PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation

end
