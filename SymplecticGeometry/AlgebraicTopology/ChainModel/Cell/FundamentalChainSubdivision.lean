/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StratumComplexChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StratumVertexMap
public import SymplecticGeometry.AlgebraicTopology.ChainModel.RetriangulationFundamentalChain
public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Orientation
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StratumComplexClass
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.SubdivisionOrientation
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.CarrierApproximation

/-!
# The fundamental chain for a compatible retriangulation is the induced chain

Let `r` be a retriangulation of the triangulation of a cell `X` that is compatible with the
strata (`hr : X.IsCompatible r`), `s` a stratum of dimension `n + 1`, `K = X.stratumComplex s`
its stratum complex and `L = r.complex.restrictConvexHull K.space` the finite subdivision of `K`
formed by the simplices of `r` in the closed stratum of `s`. For `z : X.orientation s`, the chain
`SymplecticGeometry.PLCell.stratumComplexChain s z` is a relative top cycle of the vertex scheme
of `K`, and `Geometry.SimplicialComplex.subdivisionChain K L` carries it to a chain of the vertex
scheme of `L`. This file shows that, read as functions on finite sets of vertices, the fundamental
chain of `z` for `r` (`SymplecticGeometry.PLCell.IsCompatible.fundamentalChain`) is that induced
chain with each vertex of `L` read as a vertex of `r` through
`SymplecticGeometry.PLCell.stratumVertexMap r s`. The vertices of `K` are ordered by
`SymplecticGeometry.PLCell.stratumComplexVerticesLinearOrder` and those of `L` by
`SymplecticGeometry.PLCell.stratumVerticesLinearOrder`, for which that vertex map is increasing.

The proof follows Pardon's: both chains have the orientation class of `z` in singular homology,
and the orientation module maps injectively to it. Let `w` be the induced chain, as a relative top
cycle of the vertex scheme of `L`. Its image in the orientation module of `s` in the cell
`hr.toPLCell` has the class of the affine chain of `w` pushed along the map of pairs of `L`
(`PLCell.IsCompatible.orientationEquivSingularHomology_stratumOrientationMap`). That map of pairs
factors through the subdivision (`PLCell.realizationPolyhedronPairHom_comp_subdivisionPairHom`),
which carries the class of `w` to that of the chain of `z`
(`Geometry.SimplicialComplex.IsSubdivision.singularHomologyMap_homologyMap_subdivisionChain`),
and the map of pairs of `K` sends that class to the class of `z`
(`PLCell.orientationEquivSingularHomology_stratumComplexChain`). The transport of `z` to
`hr.toPLCell` has the same class
(`IsCompatible.orientationEquivSingularHomology_isoToPLCell_orientationEquiv`), so it is the
image of `w`, and its fundamental chain is read on finite sets through
`PreAbstractSimplicialComplex.toFinsetFinsupp_relativeTopCyclesMap_apply`.

The theorem on induced chains is stated in degree `n + 1`, and the orientation module in degree
`X.dim s`. The statement below therefore takes a chain `c` of the vertex scheme of `K` in degree
`n + 1` with the same function on finite sets as the chain of `z`, and the steps that need both
degrees are proved at a variable degree `k` with `k = n + 1`.

## Main results

* `IsCompatible.toFinsetFinsupp_fundamentalChain_eq_mapDomain_subdivisionChain`: the
  fundamental chain for a compatible retriangulation, on finite sets of vertices, is the induced
  chain of the chain of `z` on the stratum complex.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.4.
-/

public section

noncomputable section

universe u

open CategoryTheory AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  OrderedSimplicialChain Geometry.SimplicialComplex

namespace SymplecticGeometry

namespace PLCell

section Degree

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L : Geometry.SimplicialComplex ℝ E} [LinearOrder K.vertices] [LinearOrder L.vertices] {n k : ℕ}

/-- The induced chain of a chain `c` of degree `n + 1` whose function on finite sets is that of a
relative top cycle in degree `k = n + 1` has the function of a relative top cycle in degree `k`. -/
private theorem exists_toFinsetFinsupp_eq_subdivisionChain (h : L.IsSubdivision K)
    (hL : L.faces.Finite) (hk : k = n + 1) (hK : K.IsPure k)
    (c : OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1))
    (c' : K.vertexScheme.toPreAbstractSimplicialComplex.relativeTopCycles ℤ k)
    (hc' : toFinsetFinsupp ℤ k c'.val = toFinsetFinsupp ℤ (n + 1) c) :
    ∃ w : L.vertexScheme.toPreAbstractSimplicialComplex.relativeTopCycles ℤ k,
      toFinsetFinsupp ℤ k w.val = toFinsetFinsupp ℤ (n + 1) (subdivisionChain K L hL c) := by
  subst hk
  obtain ⟨c', hm⟩ := c'
  obtain rfl : c' = c := toFinsetFinsupp_injective hc'
  exact ⟨⟨_, subdivisionChain_mem_relativeTopCycles h hK hL hm⟩, rfl⟩

/-- `IsSubdivision.singularHomologyMap_homologyMap_subdivisionChain` at a degree `k = n + 1`, for
relative top cycles in degree `k` given by their functions on finite sets. -/
private theorem singularHomologyMap_homologyMap_of_toFinsetFinsupp_eq {S : Type u} [Ring S]
    (e : ℤ ≃+* S) (h : L.IsSubdivision K) (hL : L.faces.Finite) (hk : k = n + 1)
    (hK : K.IsPure k) (ψ : C(Realization L.vertexScheme, Realization K.vertexScheme))
    (hψ : ∀ x, K.realizationToAmbient (ψ x) = L.realizationToAmbient x)
    (c : OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1))
    (c' : K.vertexScheme.toPreAbstractSimplicialComplex.relativeTopCycles ℤ k)
    (hc' : toFinsetFinsupp ℤ k c'.val = toFinsetFinsupp ℤ (n + 1) c)
    (w : L.vertexScheme.toPreAbstractSimplicialComplex.relativeTopCycles ℤ k)
    (hw : toFinsetFinsupp ℤ k w.val = toFinsetFinsupp ℤ (n + 1) (subdivisionChain K L hL c))
    (hcardL : ∀ σ ∈ L.vertexScheme.toPreAbstractSimplicialComplex, σ.card ≤ k + 1)
    (hcardK : ∀ σ ∈ K.vertexScheme.toPreAbstractSimplicialComplex, σ.card ≤ k + 1) :
    (TopPair.singularHomologyMap
        (h.realizationPolyhedronPairHom (locallyFinite_convexHull_of_finite hL) hK ψ hψ)
        (ModuleCat.of S S) k).hom
      ((HomologicalComplex.homologyMap
          (relativeAffineSingularChainMap S (pseudomanifoldBoundary_le _ k)) k).hom
        (relativeTopCyclesEquivHomology le_rfl hcardL (relativeTopCyclesAddEquiv _ e k w))) =
    (HomologicalComplex.homologyMap
        (relativeAffineSingularChainMap S (pseudomanifoldBoundary_le _ k)) k).hom
      (relativeTopCyclesEquivHomology le_rfl hcardK (relativeTopCyclesAddEquiv _ e k c')) := by
  subst hk
  obtain ⟨c', hm⟩ := c'
  obtain rfl : c' = c := toFinsetFinsupp_injective hc'
  obtain ⟨w, hwm⟩ := w
  obtain rfl : w = subdivisionChain K L hL c' := toFinsetFinsupp_injective hw
  exact h.singularHomologyMap_homologyMap_subdivisionChain e hK hL ψ hψ hm

end Degree

namespace IsCompatible

variable {X : PLCell.{u}} {r : X.triangulation.Retriangulation} (hr : X.IsCompatible r)

open OrderedTriangulation.Retriangulation in
/-- **The fundamental chain for a compatible retriangulation is the induced chain.** Let `r` be a
retriangulation compatible with the strata of a cell `X`, `s` a stratum of dimension `n + 1`,
`K` its stratum complex and `L` the complex of the simplices of `r` in the closed stratum of `s`,
with vertices ordered by `stratumComplexVerticesLinearOrder s` and `stratumVerticesLinearOrder r s`.
Let `c` be a chain of the vertex scheme of `K` in degree `n + 1` with the same function on finite
sets of vertices as `stratumComplexChain s z`. Then, on finite sets of vertices, the fundamental
chain of `z` for `r` is the induced chain `subdivisionChain K L _ c` with each vertex of `L` read
as a vertex of `r` through `stratumVertexMap r s`. The `Fintype` instance gives the coordinate
space the sup norm, for which `subdivisionChain` is stated. -/
theorem toFinsetFinsupp_fundamentalChain_eq_mapDomain_subdivisionChain
    [Fintype X.triangulation.ι] {s : X.Idx} {n : ℕ} (hn : X.dim s = n + 1) (z : X.orientation s)
    (c : OrderedSimplicialChain (addSingletons (X.stratumComplex s).vertices
      (X.stratumComplex s).vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1))
    (hc : letI := stratumComplexVerticesLinearOrder s
      toFinsetFinsupp ℤ (n + 1) c = toFinsetFinsupp ℤ (X.dim s) (stratumComplexChain s z).val) :
    letI := stratumComplexVerticesLinearOrder s
    letI := stratumVerticesLinearOrder r s
    toFinsetFinsupp ℤ (X.dim s) (hr.fundamentalChain s z) =
      Finsupp.mapDomain (Finset.map ⟨stratumVertexMap r s, stratumVertexMap_injective r s⟩)
        (toFinsetFinsupp ℤ (n + 1) (subdivisionChain _ _
          (r.finite_faces.subset restrictConvexHull_le) c)) := by
  let := stratumComplexVerticesLinearOrder s
  let := stratumVerticesLinearOrder r s
  have h : (r.complex.restrictConvexHull (X.stratumComplex s).space).IsSubdivision
      (X.stratumComplex s) := (isCompatible_iff r).mp hr s
  have hL := r.finite_faces.subset (restrictConvexHull_le (K := r.complex)
    (B := (X.stratumComplex s).space))
  obtain ⟨w, hw⟩ := exists_toFinsetFinsupp_eq_subdivisionChain h hL hn (isPure_stratumComplex s)
    c (stratumComplexChain s z) hc.symm
  have : Finite (r.complex.restrictConvexHull (X.stratumComplex s).space).faces := hL.to_subtype
  have : Finite (X.stratumComplex s).faces := (finite_faces_stratumComplex s).to_subtype
  let ψ : C(Realization (r.complex.restrictConvexHull (X.stratumComplex s).space).vertexScheme,
      Realization (X.stratumComplex s).vertexScheme) :=
    (h.vertexSchemeRealizationHomeomorph (locallyFinite_of_finite _)
      (locallyFinite_of_finite _)).toContinuousMap
  have hψ : ∀ x, (X.stratumComplex s).realizationToAmbient (ψ x) =
      (r.complex.restrictConvexHull (X.stratumComplex s).space).realizationToAmbient x :=
    h.realizationToAmbient_vertexSchemeRealizationHomeomorph_apply _ _
  -- The image of `w` in the orientation module of `s` in `hr.toPLCell` is the transport of `z`,
  -- since both have the class of `z` in singular homology.
  have hclass : hr.toPLCell.orientationEquivSingularHomology s (hr.stratumOrientationMap s w) =
      hr.toPLCell.orientationEquivSingularHomology s
        (hr.isoToPLCell.orientationEquiv (t := s) (by simp) z) := by
    rw [hr.orientationEquivSingularHomology_stratumOrientationMap,
      hr.orientationEquivSingularHomology_isoToPLCell_orientationEquiv,
      orientationEquivSingularHomology_stratumComplexChain,
      ← realizationPolyhedronPairHom_comp_subdivisionPairHom h hL ψ hψ,
      TopPair.singularHomologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
      singularHomologyMap_homologyMap_of_toFinsetFinsupp_eq _ h hL hn _ ψ hψ c
        (stratumComplexChain s z) hc.symm w hw]
  have heq := (hr.toPLCell.orientationEquivSingularHomology s).injective hclass
  rw [fundamentalChain_apply, PLCell.toFinsetFinsupp_fundamentalChain (X := hr.toPLCell), ← heq,
    ← hw]
  refine (congrArg (toFinsetFinsupp ℤ (X.dim s))
    ((hr.coe_stratumOrientationMap_apply s w).trans
      (coe_relativeTopCyclesMap_apply _ _ w).symm)).trans
    ((toFinsetFinsupp_relativeTopCyclesMap_apply
      (fun _ _ _ _ _ _ hvw => strictMono_stratumVertexMap r s hvw)
      (map_stratumVertexMap_vertexScheme r s).le
      (map_stratumVertexMap_pseudomanifoldBoundary r s _).le w).trans ?_)
  congr 1
  funext σ
  rw [Finset.map_eq_image]
  -- The two images differ only in the instance `DecidableEq (Vertex r.complex)` they use.
  congr

end IsCompatible

end PLCell

end SymplecticGeometry

end
