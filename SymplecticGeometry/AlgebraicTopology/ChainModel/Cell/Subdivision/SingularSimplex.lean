/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.ToTop
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.Simplex
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.AffineSingularChain
public import TauCeti.AlgebraicTopology.TopologicalSimplex
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# The singular simplices of the flags of the subdivided standard simplex

For a permutation `π` of `Fin (n + 1)`, the vertices `SymplecticGeometry.PLCell.simplexFlag π` of
the barycentric subdivision of the standard `n`-simplex `SymplecticGeometry.PLCell.simplex n`
span an `n`-cell `SymplecticGeometry.PLCell.simplexFlagCell π` of the triangulating complex of
`(simplex n).subdivision`. Its affine singular simplex, carried to the subdivided simplex by the
triangulation homeomorphism, then to `simplex n` by the inverse of
`SymplecticGeometry.PLCell.subdivisionIso` (the identity on points), and to Mathlib's topological
simplex by `SymplecticGeometry.PLCell.simplexHomeomorphToTop` (the last two together are the
homeomorphism `SymplecticGeometry.PLCell.subdivisionSimplexHomeomorphToTop`), is the affine simplex
`Convexity.StdSimplex.continuousAffineMapMk (TauCeti.BarycentricSubdivision.vertex π)` that Tau
Ceti's barycentric subdivision of singular chains `TauCeti.singularSubdivisionX` attaches to `π`
and the identity simplex `TauCeti.idSimplex n`
(`SymplecticGeometry.PLCell.toSSet_map_affineSingularSimplex_simplexFlagCell`).

Both maps are affine on the standard simplex, so it is enough that they agree on barycentric
coordinates. The `k`-th vertex of the cell in increasing order is the barycenter
`simplexFlagVertex π k` of the face `π '' {k, …, n}`
(`SymplecticGeometry.PLCell.vertexEmbedding_simplexFlagCell`), whose coordinates are the weights of
`TauCeti.BarycentricSubdivision.vertex π k`; the coordinates of a point of the subdivided simplex
are the combination of the coordinates of the vertices of the subdivision with its barycentric
coordinates in the subdivision
(`OrderedTriangulation.Retriangulation.coord_eq_linearCombination`); and
`simplexHomeomorphToTop` keeps barycentric coordinates.

## Main definitions

* `SymplecticGeometry.PLCell.subdivisionSimplexHomeomorphToTop n`: the homeomorphism from the
  subdivided standard `n`-simplex to Mathlib's topological `n`-simplex.

## Main results

* `SymplecticGeometry.PLCell.down_simplexHomeomorphToTop_affineSimplexMap_simplexFlagCell`: the
  affine map of the cell, read in the topological simplex, is the affine map of the standard
  simplex with vertices `TauCeti.BarycentricSubdivision.vertex π`.
* `SymplecticGeometry.PLCell.toSSet_map_affineSingularSimplex_simplexFlagCell`: the same for
  singular simplices: the image of the affine singular simplex of the cell is the singular simplex
  of `π` in `TauCeti.ιChainComplex_singularSubdivisionX` for the identity simplex.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), §2.1, the barycentric
  subdivision of simplices in the proof of Proposition 2.21.
-/

public section

noncomputable section

open CategoryTheory Simplicial AbstractSimplicialComplex

universe u

namespace TauCeti

/-- The identity simplex of the topological `n`-simplex, as a continuous map on the standard
simplex, is the lift to `ULift`. -/
@[simp]
theorem toSSetObjEquiv_idSimplex (n : ℕ) :
    (simplexModel.{u} n).toSSetObjEquiv _ (idSimplex n) = Homeomorph.ulift.symm.toContinuousMap :=
  -- `TopCat.toSSetObjEquiv` is `TauCeti.TopCat.simplexMap` read on `ULift` by definition.
  ContinuousMap.ext fun w => simplexMap_idSimplex n ⟨w⟩

end TauCeti

namespace SymplecticGeometry

namespace PLCell

variable {n : ℕ}

/-! ### The subdivided standard simplex as Mathlib's topological simplex -/

/-- The **subdivided standard `n`-simplex is Mathlib's topological `n`-simplex**: the inverse of
the isomorphism of cells `subdivisionIso`, which is the identity on points, followed by the
homeomorphism `simplexHomeomorphToTop` of the standard simplex with
`SimplexCategory.toTop.obj ⦋n⦌`. -/
def subdivisionSimplexHomeomorphToTop (n : ℕ) :
    (simplex.{u} n).subdivision ≃ₜ SimplexCategory.toTop.{u}.obj ⦋n⦌ :=
  (Iso.toPLHomeomorph (inv (simplex.{u} n).subdivisionIso)).toHomeomorph.trans
    (simplexHomeomorphToTop n)

/-- The homeomorphism of the subdivided standard simplex with Mathlib's topological simplex is the
inverse of `subdivisionIso` followed by `simplexHomeomorphToTop`. -/
theorem subdivisionSimplexHomeomorphToTop_apply (x : (simplex.{u} n).subdivision) :
    subdivisionSimplexHomeomorphToTop n x =
      simplexHomeomorphToTop n (inv (simplex.{u} n).subdivisionIso x) :=
  congrArg (simplexHomeomorphToTop n) (congrFun (Iso.coe_toPLHomeomorph _) x)

/-- The inverse of the homeomorphism of the subdivided standard simplex with Mathlib's
topological simplex is the inverse of `simplexHomeomorphToTop` followed by `subdivisionIso`. -/
theorem subdivisionSimplexHomeomorphToTop_symm_apply (y : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    (subdivisionSimplexHomeomorphToTop n).symm y =
      (simplex.{u} n).subdivisionIso ((simplexHomeomorphToTop n).symm y) := by
  rw [Homeomorph.symm_apply_eq, subdivisionSimplexHomeomorphToTop_apply,
    ← ConcreteCategory.comp_apply, IsIso.hom_inv_id, ConcreteCategory.id_apply,
    Homeomorph.apply_symm_apply]

/-- **The affine map of the cell of a flag is Tau Ceti's subdivision simplex.** The affine map of
the standard simplex onto the cell `simplexFlagCell π`, followed by the triangulation
homeomorphism of the subdivided standard simplex, the inverse of `subdivisionIso`, and the
homeomorphism `simplexHomeomorphToTop` with Mathlib's topological simplex, sends `w` to the point
with weight `w k` at the vertex `TauCeti.BarycentricSubdivision.vertex π k`. -/
theorem down_simplexHomeomorphToTop_affineSimplexMap_simplexFlagCell (π : Equiv.Perm (Fin (n + 1)))
    (w : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    (subdivisionSimplexHomeomorphToTop.{u} n ((simplex.{u} n).subdivision.triangulation.e
      ((simplexFlagCell π).affineSimplexMap w))).down =
      Convexity.StdSimplex.continuousAffineMapMk (TauCeti.BarycentricSubdivision.vertex π) w := by
  refine Convexity.StdSimplex.ext (Finsupp.ext fun i => ?_)
  rw [subdivisionSimplexHomeomorphToTop_apply, weights_down_simplexHomeomorphToTop_apply,
    Convexity.StdSimplex.continuousAffineMapMk_apply,
    Convexity.StdSimplex.weights_affineMapMk_apply, inv_subdivisionIso_apply,
    ← coe_simplex_triangulation_e_symm_apply, ← OrderedTriangulation.coord_apply,
    (simplex.{u} n).subdivisionRetriangulation.coord_eq_linearCombination]
  -- The triangulation of the subdivision is that of its retriangulation by definition
  -- (`subdivision_triangulation`), which `rw` does not see through.
  have he : (simplex.{u} n).subdivisionRetriangulation.toOrderedTriangulation.e.symm
      ((simplex.{u} n).subdivision.triangulation.e ((simplexFlagCell π).affineSimplexMap w)) =
      (simplexFlagCell π).affineSimplexMap w :=
    Homeomorph.symm_apply_apply _ _
  rw [he, RealizationCell.affineSimplexMap_apply_val, Convexity.StdSimplex.weights_map,
    Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (by simp)]
  simp [simplexFlagVertex_val]

/-- **The singular simplex of the cell of a flag is Tau Ceti's subdivision simplex.** The affine
singular simplex of the cell `simplexFlagCell π`, pushed forward along the triangulation
homeomorphism of the subdivided standard simplex and then along the inverse of `subdivisionIso`
followed by `simplexHomeomorphToTop`, is the singular simplex of the permutation `π` in Tau Ceti's
barycentric subdivision of the identity simplex of the topological `n`-simplex
(`TauCeti.ιChainComplex_singularSubdivisionX`). -/
theorem toSSet_map_affineSingularSimplex_simplexFlagCell (π : Equiv.Perm (Fin (n + 1))) :
    (TopCat.toSSet.map (TopCat.ofHom (simplex.{u} n).subdivision.triangulation.e.toContinuousMap ≫
      TopCat.ofHom (subdivisionSimplexHomeomorphToTop.{u} n).toContinuousMap)).app _
        (simplexFlagCell π).affineSingularSimplex =
      ((TauCeti.simplexModel.{u} n).toSSetObjEquiv _).symm
        (((TauCeti.simplexModel.{u} n).toSSetObjEquiv _ (TauCeti.idSimplex n)).comp
          (Convexity.StdSimplex.continuousAffineMapMk
            (TauCeti.BarycentricSubdivision.vertex π))) := by
  rw [TauCeti.toSSetObjEquiv_idSimplex, Equiv.eq_symm_apply,
    TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
    RealizationCell.toSSetObjEquiv_affineSingularSimplex]
  refine ContinuousMap.ext fun w => ULift.ext ?_
  exact down_simplexHomeomorphToTop_affineSimplexMap_simplexFlagCell π w

end PLCell

end SymplecticGeometry

end
