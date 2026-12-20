/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.CWSubcomplex
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.ComplexOnVertices
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Map
import SymplecticGeometry.Topology.CWComplex.Subcomplex
import TauCeti.AlgebraicTopology.SimplicialComplex.Maps
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

/-!
# The realization of a simplicial map on polyhedra of subcomplexes

Let `f : K → K'` be a simplicial map between abstract simplicial complexes on linearly ordered
vertex types, and `M`, `M'` families of finite vertex sets closed under nonempty subsets with
`M.map f ≤ M'`. The realization `|f|` carries the support of a point to its image under `f`, so it
maps the polyhedron of `M` in `|K|` into the polyhedron of `M'` in `|K'|`. This file defines the
restricted map and shows that it is cellular, both for the absolute CW structures on the polyhedra
(`AbstractSimplicialComplex.realizationSubcomplex`) and, when also `L.map f ≤ L'` for `L ≤ M` and
`L' ≤ M'`, for the structures relative to the polyhedra of `L` and `L'`
(`AbstractSimplicialComplex.realizationSubcomplexRelCWComplex`).

## Main definitions and results

* `AbstractSimplicialComplex.mapsTo_realizationMap_realizationSubcomplex`: `|f|` maps the
  polyhedron of `M` into the polyhedron of `M'`.
* `AbstractSimplicialComplex.realizationSubcomplexMap f hM`: the restricted map, as a morphism
  of topological spaces, built from `f.polyhedronMap hM`.
* `AbstractSimplicialComplex.realizationSubcomplexMap_comp_inclusion`: followed by the inclusion
  of the polyhedron of `M'` into `|K'|`, it is the inclusion of the polyhedron of `M` followed
  by `|f|`.
* `AbstractSimplicialComplex.isCellular_realizationSubcomplexMap`: it is cellular for the
  absolute CW structures.
* `AbstractSimplicialComplex.isCellular_realizationSubcomplexMap_relCWComplex`: it is cellular
  for the CW structures relative to the polyhedra of `L` and `L'`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (simplicial maps and
  subcomplexes) and Section 2.2 (cellular maps).
-/

public section

noncomputable section

open CategoryTheory Set Topology TauCeti

universe u

namespace AbstractSimplicialComplex

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ] {K : AbstractSimplicialComplex ι}
  {K' : AbstractSimplicialComplex κ}
  (f : PreAbstractSimplicialComplex.SimplicialMap
    K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex)
  {M : PreAbstractSimplicialComplex ι} {M' : PreAbstractSimplicialComplex κ}

/-- If `M.map f ≤ M'`, the realization of the simplicial map `f` maps the polyhedron of `M` in
`|K|` into the polyhedron of `M'` in `|K'|`. -/
theorem mapsTo_realizationMap_realizationSubcomplex (hM : M.map f ≤ M') :
    letI := realizationCWComplex K
    letI := realizationCWComplex K'
    MapsTo f.realizationMap (realizationSubcomplex K M : Set (Realization K))
      (realizationSubcomplex K' M' : Set (Realization K')) := by
  intro x hx
  rw [SetLike.mem_coe, mem_realizationSubcomplex] at hx
  simpa only [SetLike.mem_coe, mem_realizationSubcomplex,
    PreAbstractSimplicialComplex.SimplicialMap.coe_polyhedronMap_apply] using
    (f.polyhedronMap hM ⟨x, hx⟩).property

/-- For `M.map f ≤ M'`, the restriction of the realization of the simplicial map `f` to a map
from the polyhedron of `M` in `|K|` to the polyhedron of `M'` in `|K'|`: the map of polyhedra
`f.polyhedronMap hM`, as a morphism between the polyhedra viewed as CW subcomplexes. -/
def realizationSubcomplexMap (hM : M.map f ≤ M') :
    letI := realizationCWComplex K
    letI := realizationCWComplex K'
    TopCat.of (realizationSubcomplex K M : Set (Realization K)) ⟶
      TopCat.of (realizationSubcomplex K' M' : Set (Realization K')) :=
  letI := realizationCWComplex K
  letI := realizationCWComplex K'
  TopCat.ofHom <|
    (ContinuousMap.inclusion (coe_realizationSubcomplex (K := K') M').ge).comp <|
      (f.polyhedronMap hM).comp
        (ContinuousMap.inclusion (coe_realizationSubcomplex (K := K) M).le)

/-- The restricted map `realizationSubcomplexMap f hM` is the map of polyhedra
`f.polyhedronMap hM`, read through the equalities of the carriers of the subcomplexes with the
sets of points whose support lies in `M` and in `M'`. -/
theorem realizationSubcomplexMap_def (hM : M.map f ≤ M') :
    letI := realizationCWComplex K
    letI := realizationCWComplex K'
    realizationSubcomplexMap f hM = TopCat.ofHom
      ((ContinuousMap.inclusion (coe_realizationSubcomplex (K := K') M').ge).comp <|
        (f.polyhedronMap hM).comp
          (ContinuousMap.inclusion (coe_realizationSubcomplex (K := K) M).le)) :=
  (rfl)

/-- The restricted map `realizationSubcomplexMap f hM` sends a point of the polyhedron of `M` to
its image under the realization of `f`. -/
theorem coe_realizationSubcomplexMap_apply (hM : M.map f ≤ M')
    (x : letI := realizationCWComplex K; (realizationSubcomplex K M : Set (Realization K))) :
    letI := realizationCWComplex K
    letI := realizationCWComplex K'
    (realizationSubcomplexMap f hM x : Realization K') = f.realizationMap x := by
  rw [realizationSubcomplexMap_def, TopCat.ofHom_apply, ContinuousMap.comp_apply,
    ContinuousMap.comp_apply, ContinuousMap.inclusion_apply_coe,
    PreAbstractSimplicialComplex.SimplicialMap.coe_polyhedronMap_apply,
    ContinuousMap.inclusion_apply_coe]

/-- The restricted map `realizationSubcomplexMap f hM` followed by the inclusion of the polyhedron
of `M'` into `|K'|` is the inclusion of the polyhedron of `M` into `|K|` followed by the
realization of `f`. -/
@[reassoc]
theorem realizationSubcomplexMap_comp_inclusion (hM : M.map f ≤ M') :
    letI := realizationCWComplex K
    letI := realizationCWComplex K'
    realizationSubcomplexMap f hM ≫
        TopCat.ofHom (ContinuousMap.inclusion (realizationSubcomplex K' M').subset_complex) =
      TopCat.ofHom (ContinuousMap.inclusion (realizationSubcomplex K M).subset_complex) ≫
        TopCat.ofHom (f.realizationMap.restrictPreimage univ) := by
  let := realizationCWComplex K
  let := realizationCWComplex K'
  exact TopCat.hom_ext (ContinuousMap.ext fun x ↦ Subtype.ext
    (coe_realizationSubcomplexMap_apply f hM x))

/-- For `M.map f ≤ M'`, the restriction of the realization of `f` to the polyhedra of `M` and
`M'` is cellular for their CW structures as subcomplexes of `|K|` and `|K'|`. -/
theorem isCellular_realizationSubcomplexMap (hM : M.map f ≤ M') :
    letI := realizationCWComplex K
    letI := realizationCWComplex K'
    IsCellular (realizationSubcomplex K M : Set (Realization K))
      (realizationSubcomplex K' M' : Set (Realization K')) (realizationSubcomplexMap f hM) := by
  let := realizationCWComplex K
  let := realizationCWComplex K'
  intro n x hx
  have hx' := (RelCWComplex.coe_skeletonLT_subcomplex (realizationSubcomplex K M) n).subset hx
  rw [mem_ofPred_eq, ← SetLike.mem_coe, RelCWComplex.coe_skeletonLT_subcomplex,
    coe_realizationSubcomplexMap_apply]
  exact ⟨mapsTo_realizationMap_realizationSubcomplex f hM x.property,
    f.mapsTo_realizationMap_skeletonLT n hx'.2⟩

variable {L : PreAbstractSimplicialComplex ι} {L' : PreAbstractSimplicialComplex κ}

/-- For `L ≤ M`, `L' ≤ M'`, `M.map f ≤ M'` and `L.map f ≤ L'`, the restriction of the realization
of `f` to the polyhedra of `M` and `M'` is cellular for their CW structures relative to the
polyhedra of `L` and `L'`. -/
theorem isCellular_realizationSubcomplexMap_relCWComplex (h : L ≤ M) (h' : L' ≤ M')
    (hM : M.map f ≤ M') (hL : L.map f ≤ L') :
    letI := realizationCWComplex K
    letI := realizationCWComplex K'
    @IsCellular _ _ _ _ _ _ (realizationSubcomplex K L : Set (Realization K))
      (realizationSubcomplex K' L' : Set (Realization K')) _ (realizationSubcomplexRelCWComplex K h)
      _ (realizationSubcomplexRelCWComplex K' h') (realizationSubcomplexMap f hM) :=
  letI := realizationCWComplex K
  letI := realizationCWComplex K'
  RelCWComplex.Subcomplex.isCellular_relCWComplex (realizationSubcomplexOfLE K h)
    (realizationSubcomplexOfLE K' h') (isCellular_realizationSubcomplexMap f hM)
    fun x hx ↦ by
      rw [← SetLike.mem_coe, coe_realizationSubcomplexOfLE, coe_realizationSubcomplexMap_apply]
      exact mapsTo_realizationMap_realizationSubcomplex f hL hx

end AbstractSimplicialComplex

end
