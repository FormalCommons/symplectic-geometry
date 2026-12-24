/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StratumComplexChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.SubdivisionOrientation
import SymplecticGeometry.AlgebraicTopology.ChainModel.RetriangulationFundamentalChain

/-!
# The singular class of the chain of an orientation on the stratum complex

Let `X` be a cell, `s` a stratum, `K = X.stratumComplex s` its stratum complex, and
`z : X.orientation s`. The chain `SymplecticGeometry.PLCell.stratumComplexChain s z` is a relative
top cycle of Tau Ceti's vertex scheme of `K`. This file shows that its affine singular class, in
the pair of polyhedra of `K.vertexScheme` and its boundary subcomplex, is carried by the map of
pairs `SymplecticGeometry.PLCell.subdivisionPairHom` of the trivial subdivision of `K` to the
class of `z` in the singular homology of `X.closedStratumPair s`
(`SymplecticGeometry.PLCell.orientationEquivSingularHomology_stratumComplexChain`).

The proof applies
`OrderedTriangulation.Retriangulation.orientationEquivSingularHomology_stratumOrientationMap`
to the trivial retriangulation `default`, for which the complex of the simplices in the closed
stratum of `s` is `K`
(`SymplecticGeometry.PLCell.default_complex_restrictConvexHull_space_stratumComplex`). It moves back
from the cell triangulated by `default` to `X` by
`PLTriangulation.orientationEquivSingularHomology_isoToPLCell_orientationEquiv`.
What remains is to see that the image of the chain in the orientation module of `s` in that cell is
the transport of `z`: both are compared as functions on finite sets of vertices, through
`SymplecticGeometry.PLCell.toFinsetFinsupp_stratumComplexChain_apply` and
`SymplecticGeometry.PLCell.Iso.toFinsetFinsupp_orientationEquiv_apply`, as in
`OrderedTriangulation.Retriangulation.toFinsetFinsupp_fundamentalChain_default`.
Since the complex of `default` equals `K` only up to an equation, these steps are proved for any
complex `L` with that equation, and then for `L = K`.

## Main results

* `SymplecticGeometry.PLCell.orientationEquivSingularHomology_stratumComplexChain`: the singular
  class of the chain of an orientation.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6).
-/

public section

noncomputable section

universe u

open CategoryTheory AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  OrderedSimplicialChain

namespace SymplecticGeometry

namespace PLCell

open OrderedTriangulation.Retriangulation
open PLTriangulation (ofRetriangulation)
open Geometry.SimplicialComplex (Vertex)

variable {X : PLCell.{u}} {s : X.Idx}

/-- For the trivial retriangulation, a relative top cycle `c` of the vertex scheme of the
complex of the simplices in the closed stratum of `s`, whose vertices are ordered through a strictly
increasing labelling `f` by vertices of the triangulation of `X`, is sent by the map
`stratumOrientationMap` to the transport of `z` along `PLTriangulation.isoToPLCell`, provided that
`c` is `z` moved along `v ↦ Pi.single v 1` on finite sets of points. -/
private theorem stratumOrientationMap_default_eq
    [o : LinearOrder ((default : X.triangulation.Retriangulation).complex.restrictConvexHull
      (X.stratumComplex s).space).vertices]
    (f : ((default : X.triangulation.Retriangulation).complex.restrictConvexHull
      (X.stratumComplex s).space).vertices → X.triangulation.ι)
    (hf : ∀ v : ((default : X.triangulation.Retriangulation).complex.restrictConvexHull
      (X.stratumComplex s).space).vertices, (v : X.triangulation.ι → ℝ) = Pi.single (f v) 1)
    (hfm : @StrictMono _ _ o.toPreorder _ f) (z : X.orientation s)
    (c : relativeTopCycles ((default : X.triangulation.Retriangulation).complex.restrictConvexHull
      (X.stratumComplex s).space).vertexScheme.toPreAbstractSimplicialComplex ℤ (X.dim s))
    (hc : Finsupp.mapDomain (Finset.map (Function.Embedding.subtype _))
        (toFinsetFinsupp ℤ (X.dim s) c.val) =
      Finsupp.mapDomain
        (Finset.map ⟨fun v => Pi.single v (1 : ℝ), Pi.single_left_injective one_ne_zero⟩)
        (toFinsetFinsupp ℤ (X.dim s) z.val)) :
    (default : X.triangulation.Retriangulation).stratumOrientationMap s c =
      (ofRetriangulation (default : X.triangulation.Retriangulation)).isoToPLCell.orientationEquiv
        (t := s) (by rw [PLTriangulation.isoToPLCell_idxIso, OrderIso.refl_apply]) z := by
  classical
  -- The relabelling of the vertices is `defaultVerticesOrderIso` after `f`.
  have hφ : stratumVertexMap default s = defaultVerticesOrderIso ∘ f := funext fun v =>
    Vertex.ext <| by rw [stratumVertexMap_apply_val, Function.comp_apply,
      defaultVerticesOrderIso_apply_val, hf]
  apply Subtype.ext
  apply toFinsetFinsupp_injective
  have hmono : @StrictMono _ _ o.toPreorder _ (stratumVertexMap default s) := fun v w hvw => by
    rw [hφ]
    exact defaultVerticesOrderIso.strictMono (hfm hvw)
  refine (congrArg (toFinsetFinsupp ℤ (X.dim s))
    (((default : X.triangulation.Retriangulation).coe_stratumOrientationMap_apply s c).trans
      (coe_relativeTopCyclesMap_apply _ _ c).symm)).trans
    ((toFinsetFinsupp_relativeTopCyclesMap_apply (fun _ _ _ _ _ _ hvw => hmono hvw)
      (map_stratumVertexMap_vertexScheme default s).le
      (map_stratumVertexMap_pseudomanifoldBoundary default s _).le c).trans ?_)
  rw [Iso.toFinsetFinsupp_orientationEquiv_apply _ (fun x ↦ by
      rw [PLTriangulation.isoToPLCell_apply]
      exact coe_default_e_symm_apply x)
      (fun _ _ ↦ defaultVerticesOrderIso.strictMono.strictMonoOn _) _ z]
  -- Compare both sides after reading the vertices as points of the coordinate space.
  apply Finsupp.mapDomain_injective (Finset.map_injective ⟨Vertex.val, Vertex.val_injective⟩)
  rw [← Finsupp.mapDomain_comp]
  refine Eq.trans ?_ (hc.trans ?_)
  · congr 1
    funext σ
    simp only [Function.comp_apply, Finset.map_eq_image, Finset.image_image]
    congr 1
    funext v
    simp
  · refine Eq.trans ?_ Finsupp.mapDomain_comp
    congr 1
    funext σ
    refine Eq.trans ?_ (Finset.map_map _ _ σ).symm
    exact congrArg (Finset.map · σ) (Function.Embedding.ext fun v =>
      (defaultVerticesOrderIso_apply_val v).symm)

/-- The singular class of a relative top cycle `c` of the vertex scheme of a complex `L` equal to
that of the simplices of the trivial retriangulation in the closed stratum of `s`, with vertices
ordered through a strictly increasing labelling `f`, is the class of `z`, provided that `c` is `z`
moved along `v ↦ Pi.single v 1` on finite sets of points. -/
private theorem orientationEquivSingularHomology_eq_of_eq
    (L : Geometry.SimplicialComplex ℝ (X.triangulation.ι → ℝ))
    (hL : (default : X.triangulation.Retriangulation).complex.restrictConvexHull
      (X.stratumComplex s).space = L)
    [o : LinearOrder L.vertices] (f : L.vertices → X.triangulation.ι)
    (hf : ∀ v : L.vertices, (v : X.triangulation.ι → ℝ) = Pi.single (f v) 1)
    (hfm : @StrictMono _ _ o.toPreorder _ f)
    (h : L.IsSubdivision (X.stratumComplex s)) (hfin : L.faces.Finite)
    (hcard : ∀ σ ∈ L.vertexScheme.toPreAbstractSimplicialComplex, σ.card ≤ X.dim s + 1)
    (z : X.orientation s) (c : relativeTopCycles L.vertexScheme.toPreAbstractSimplicialComplex ℤ
      (X.dim s))
    (hc : Finsupp.mapDomain (Finset.map (Function.Embedding.subtype _))
        (toFinsetFinsupp ℤ (X.dim s) c.val) =
      Finsupp.mapDomain
        (Finset.map ⟨fun v => Pi.single v (1 : ℝ), Pi.single_left_injective one_ne_zero⟩)
        (toFinsetFinsupp ℤ (X.dim s) z.val)) :
    X.orientationEquivSingularHomology s z =
      (TopPair.singularHomologyMap (subdivisionPairHom h hfin)
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s)).hom
        ((HomologicalComplex.homologyMap
            (relativeAffineSingularChainMap (ULift.{u} ℤ)
              (pseudomanifoldBoundary_le _ (X.dim s))) (X.dim s)).hom
          (relativeTopCyclesEquivHomology le_rfl hcard
            (relativeTopCyclesAddEquiv _ ULift.ringEquiv.symm (X.dim s) c))) := by
  subst hL
  have h₁ := orientationEquivSingularHomology_stratumOrientationMap
    (default : X.triangulation.Retriangulation) s c
  rw [stratumOrientationMap_default_eq f hf hfm z c hc] at h₁
  exact (PLTriangulation.orientationEquivSingularHomology_isoToPLCell_orientationEquiv
    (ofRetriangulation (default : X.triangulation.Retriangulation)) s z).symm.trans h₁

variable (s)

/-- **The singular class of the chain of an orientation on the stratum complex.** For a stratum
`s` of a cell `X` and `z : X.orientation s`, the class of `z` in the singular homology of
`X.closedStratumPair s` is the image, under the map of pairs `PLCell.subdivisionPairHom` of the
trivial subdivision of the stratum complex `K` of `s`, of the relative singular class of the affine
singular chain of `stratumComplexChain s z` (with coefficients moved from `ℤ` to `ULift ℤ`) in the
pair of polyhedra of `K.vertexScheme` and its boundary subcomplex. The vertices of `K` are ordered
by `stratumComplexVerticesLinearOrder s`, which fixes the sign of the chain. -/
theorem orientationEquivSingularHomology_stratumComplexChain (z : X.orientation s) :
    letI := stratumComplexVerticesLinearOrder s
    X.orientationEquivSingularHomology s z =
      (TopPair.singularHomologyMap
          (subdivisionPairHom (Geometry.SimplicialComplex.IsSubdivision.refl _)
            (finite_faces_stratumComplex s))
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s)).hom
        ((HomologicalComplex.homologyMap
            (relativeAffineSingularChainMap (ULift.{u} ℤ)
              (pseudomanifoldBoundary_le _ (X.dim s))) (X.dim s)).hom
          (relativeTopCyclesEquivHomology le_rfl
            (fun _ ↦ (Geometry.SimplicialComplex.isPure_vertexScheme_iff.2
              (isPure_stratumComplex s)).card_le)
            (relativeTopCyclesAddEquiv _ ULift.ringEquiv.symm (X.dim s)
              (stratumComplexChain s z)))) := by
  let := stratumComplexVerticesLinearOrder s
  have hfm : @StrictMono _ _ (stratumComplexVerticesLinearOrder s).toPreorder _
      fun v : (X.stratumComplex s).vertices =>
      ((stratumComplexVerticesEquiv s).symm v : X.triangulation.ι) := fun v w hvw =>
    -- The order is lifted along the inverse bijection, so its comparisons are those of the
    -- preimages.
    Set.subtypeVal_strictMono _ (show (stratumComplexVerticesEquiv s).symm v <
      (stratumComplexVerticesEquiv s).symm w from hvw)
  refine orientationEquivSingularHomology_eq_of_eq (X.stratumComplex s)
    (default_complex_restrictConvexHull_space_stratumComplex s) _
    (fun v => by
      conv_lhs => rw [← (stratumComplexVerticesEquiv s).apply_symm_apply v]
      exact coe_stratumComplexVerticesEquiv_apply s _)
    hfm _ _ _ z _ (toFinsetFinsupp_stratumComplexChain_apply s z)

end PLCell

end SymplecticGeometry

end
