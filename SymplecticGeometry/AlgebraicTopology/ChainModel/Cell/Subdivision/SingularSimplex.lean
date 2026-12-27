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
import SymplecticGeometry.Data.Finset.Sort
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# The singular simplices of the flags of a subdivided cell

Let `σ` be a simplex with `d + 1` vertices of the triangulating complex of a cell `X`, and `π` a
permutation of `Fin (d + 1)`. The affine singular simplex of the cell
`SymplecticGeometry.PLCell.flagCell hσ hσc π` of the subdivision, carried to `X.subdivision` by
its triangulation homeomorphism and then to `X` by the inverse of
`SymplecticGeometry.PLCell.subdivisionIso` (the identity on points), is the singular simplex of
`σ` in `X` (the affine map of the `d`-cell `σ` followed by the triangulation homeomorphism of `X`)
composed with the affine simplex
`Convexity.StdSimplex.continuousAffineMapMk (TauCeti.BarycentricSubdivision.vertex π)`
(`SymplecticGeometry.PLCell.toSSet_map_affineSingularSimplex_flagCell`). This is the form in which
Tau Ceti's `TauCeti.AffineChain.singularChain_subdivision` reads the simplices of the barycentric
subdivision `TauCeti.singularSubdivisionX` of a singular simplex.

Both maps are affine on the standard simplex, so it is enough that they agree on barycentric
coordinates. The coordinates of a point of the subdivision in the triangulation of `X` are the
combination of the coordinates of the vertices of the subdivision with its barycentric
coordinates in the subdivision (`OrderedTriangulation.Retriangulation.coord_eq_linearCombination`),
and the `k`-th vertex of `flagCell hσ hσc π` has the coordinates of
`TauCeti.BarycentricSubdivision.vertex π k` pushed forward along the vertices of `σ`
(`SymplecticGeometry.PLCell.vertexEmbedding_flagCell`, `SymplecticGeometry.PLCell.flagVertex_val`).

## The subdivided standard simplex

For the top simplex of the standard `n`-simplex `SymplecticGeometry.PLCell.simplex n`, the cell
of a flag is `SymplecticGeometry.PLCell.simplexFlagCell π`. The inverse of `subdivisionIso`
followed by `SymplecticGeometry.PLCell.simplexHomeomorphToTop` is the homeomorphism
`SymplecticGeometry.PLCell.subdivisionSimplexHomeomorphToTop` of the subdivided simplex with
Mathlib's topological simplex, and `simplexHomeomorphToTop` keeps barycentric coordinates. So
the affine singular simplex of `simplexFlagCell π`, carried to the topological simplex, is the
affine simplex
`Convexity.StdSimplex.continuousAffineMapMk (TauCeti.BarycentricSubdivision.vertex π)`
that Tau Ceti's barycentric subdivision of singular chains `TauCeti.singularSubdivisionX`
attaches to `π` and the identity simplex `TauCeti.idSimplex n`
(`SymplecticGeometry.PLCell.toSSet_map_affineSingularSimplex_simplexFlagCell`).

## Main definitions

* `SymplecticGeometry.PLCell.subdivisionSimplexHomeomorphToTop n`: the homeomorphism from the
  subdivided standard `n`-simplex to Mathlib's topological `n`-simplex.

## Main results

* `SymplecticGeometry.PLCell.inv_subdivisionIso_triangulation_e_affineSimplexMap_flagCell`: the
  affine map of the cell of a flag of `σ`, read in `X`, is the affine map of `σ`, read in `X`,
  composed with the affine map of the standard simplex with vertices
  `TauCeti.BarycentricSubdivision.vertex π`.
* `SymplecticGeometry.PLCell.toSSet_map_affineSingularSimplex_flagCell`: the same for singular
  simplices.
* `PLCell.down_subdivisionSimplexHomeomorphToTop_affineSimplexMap_simplexFlagCell`:
  for the standard simplex, the affine map of the cell of a flag, read in the topological
  simplex, is the affine map of the standard simplex with vertices
  `TauCeti.BarycentricSubdivision.vertex π`.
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

/-! ### The flags of a cell -/

section Flag

variable {X : PLCell.{u}} {d : ℕ} {σ : Finset X.triangulation.ι}

/-- **The affine map of the cell of a flag is the affine map of the simplex composed with Tau
Ceti's subdivision simplex.** For a simplex `σ` with `d + 1` vertices of the triangulating
complex of `X` and a permutation `π` of `Fin (d + 1)`, the affine map of the cell
`flagCell hσ hσc π` of the subdivision, followed by the triangulation homeomorphism of
`X.subdivision` and the inverse of `subdivisionIso`, sends `w` to the image under the
triangulation homeomorphism of `X` of the affine map of the `d`-cell `σ` at the point with weight
`w k` at the vertex `TauCeti.BarycentricSubdivision.vertex π k`. -/
theorem inv_subdivisionIso_triangulation_e_affineSimplexMap_flagCell
    (hσ : σ ∈ X.triangulation.K) (hσc : σ.card = d + 1) (π : Equiv.Perm (Fin (d + 1)))
    (w : Convexity.StdSimplex ℝ (Fin (d + 1))) :
    inv X.subdivisionIso
        (X.subdivision.triangulation.e ((flagCell hσ hσc π).affineSimplexMap w)) =
      X.triangulation.e
        (RealizationCell.affineSimplexMap (⟨⟨σ, hσ⟩, hσc⟩ : RealizationCell X.triangulation.K d)
          (Convexity.StdSimplex.continuousAffineMapMk
            (TauCeti.BarycentricSubdivision.vertex π) w)) := by
  rw [inv_subdivisionIso_apply, ← X.triangulation.e.apply_symm_apply
    (X.subdivision.triangulation.e _)]
  congr 1
  refine Subtype.ext (Finsupp.ext fun i => ?_)
  rw [RealizationCell.affineSimplexMap_apply_val, ← OrderedTriangulation.coord_apply,
    X.subdivisionRetriangulation.coord_eq_linearCombination]
  -- The triangulation of the subdivision is that of its retriangulation by definition
  -- (`subdivision_triangulation`), which `rw` does not see through.
  have he : X.subdivisionRetriangulation.toOrderedTriangulation.e.symm
      (X.subdivision.triangulation.e ((flagCell hσ hσc π).affineSimplexMap w)) =
      (flagCell hσ hσc π).affineSimplexMap w :=
    Homeomorph.symm_apply_apply _ _
  rw [he, RealizationCell.affineSimplexMap_apply_val, Convexity.StdSimplex.weights_map,
    Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (by simp)]
  rw [Convexity.StdSimplex.continuousAffineMapMk_apply, Convexity.StdSimplex.affineMapMk_apply,
    Convexity.map_iConvexComb,
    ← Convexity.StdSimplex.affineMapMk_apply, Convexity.StdSimplex.weights_affineMapMk_apply]
  simp only [Function.comp_def, vertexEmbedding_flagCell, flagVertex_val]
  simp [RealizationCell.coe_vertexEmbedding]

/-- **The singular simplex of the cell of a flag is that of the simplex composed with Tau Ceti's
subdivision simplex.** The affine singular simplex of the cell `flagCell hσ hσc π` of the
subdivision, pushed forward along the triangulation homeomorphism of `X.subdivision` and then
along the inverse of `subdivisionIso`, is the singular simplex of `X` given by the affine map of
the `d`-cell `σ` followed by the triangulation homeomorphism of `X`, composed with the affine map
of the standard simplex with vertices `TauCeti.BarycentricSubdivision.vertex π`. -/
theorem toSSet_map_affineSingularSimplex_flagCell (hσ : σ ∈ X.triangulation.K)
    (hσc : σ.card = d + 1) (π : Equiv.Perm (Fin (d + 1))) :
    (TopCat.toSSet.map (TopCat.ofHom X.subdivision.triangulation.e.toContinuousMap ≫
      TopCat.ofHom (Iso.toPLHomeomorph (inv X.subdivisionIso)).toHomeomorph.toContinuousMap)).app
        _ (flagCell hσ hσc π).affineSingularSimplex =
      ((TopCat.of X).toSSetObjEquiv _).symm
        ((X.triangulation.e.toContinuousMap.comp
          (RealizationCell.affineSimplexMap
            (⟨⟨σ, hσ⟩, hσc⟩ : RealizationCell X.triangulation.K d))).comp
          (Convexity.StdSimplex.continuousAffineMapMk
            (TauCeti.BarycentricSubdivision.vertex π))) := by
  rw [Equiv.eq_symm_apply, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
    RealizationCell.toSSetObjEquiv_affineSingularSimplex]
  refine ContinuousMap.ext fun w => ?_
  exact (congrFun (Iso.coe_toPLHomeomorph _) _).trans
    (inv_subdivisionIso_triangulation_e_affineSimplexMap_flagCell hσ hσc π w)

end Flag

/-! ### The subdivided standard simplex as Mathlib's topological simplex -/

/-- The **subdivided standard `n`-simplex is Mathlib's topological `n`-simplex**: the inverse of
the isomorphism of cells `subdivisionIso`, which is the identity on points, followed by the
homeomorphism `simplexHomeomorphToTop` of the standard simplex with
`SimplexCategory.toTop.obj ⦋n⦌`. -/
def subdivisionSimplexHomeomorphToTop (n : ℕ) :
    (simplex.{u} n).subdivision ≃ₜ SimplexCategory.toTop.{u}.obj ⦋n⦌ :=
  (Iso.toPLHomeomorph (inv (simplex.{u} n).subdivisionIso)).toHomeomorph.trans
    (simplexHomeomorphToTop n)

/-- The homeomorphism of the subdivided standard simplex with Mathlib's topological simplex agrees
with `simplexHomeomorphToTop` on points, since `subdivisionIso` is the identity on points. -/
@[simp]
theorem subdivisionSimplexHomeomorphToTop_apply (x : (simplex.{u} n).subdivision) :
    subdivisionSimplexHomeomorphToTop n x = simplexHomeomorphToTop n x :=
  (congrArg (simplexHomeomorphToTop n) (congrFun (Iso.coe_toPLHomeomorph _) x)).trans
    (congrArg (simplexHomeomorphToTop n) (inv_subdivisionIso_apply (simplex.{u} n) x))

/-- The inverse of the homeomorphism of the subdivided standard simplex with Mathlib's
topological simplex agrees with the inverse of `simplexHomeomorphToTop` on points. -/
@[simp]
theorem subdivisionSimplexHomeomorphToTop_symm_apply (y : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    (subdivisionSimplexHomeomorphToTop n).symm y = (simplexHomeomorphToTop n).symm y := by
  rw [Homeomorph.symm_apply_eq, subdivisionSimplexHomeomorphToTop_apply,
    Homeomorph.apply_symm_apply]

/-- **The affine map of the cell of a flag is Tau Ceti's subdivision simplex.** The affine map of
the standard simplex onto the cell `simplexFlagCell π`, followed by the triangulation
homeomorphism of the subdivided standard simplex, the inverse of `subdivisionIso`, and the
homeomorphism `simplexHomeomorphToTop` with Mathlib's topological simplex, sends `w` to the point
with weight `w k` at the vertex `TauCeti.BarycentricSubdivision.vertex π k`. This is
`inv_subdivisionIso_triangulation_e_affineSimplexMap_flagCell` for the top simplex of the
standard simplex, whose `k`-th vertex is `ULift.up k`. -/
theorem down_subdivisionSimplexHomeomorphToTop_affineSimplexMap_simplexFlagCell
    (π : Equiv.Perm (Fin (n + 1))) (w : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    (subdivisionSimplexHomeomorphToTop.{u} n ((simplex.{u} n).subdivision.triangulation.e
      ((simplexFlagCell π).affineSimplexMap w))).down =
      Convexity.StdSimplex.continuousAffineMapMk (TauCeti.BarycentricSubdivision.vertex π) w := by
  have h := (inv_subdivisionIso_apply (simplex.{u} n) _).symm.trans
    (inv_subdivisionIso_triangulation_e_affineSimplexMap_flagCell
      univ_mem_simplex_triangulation_K card_univ_simplex π w)
  refine Convexity.StdSimplex.ext (Finsupp.ext fun i => ?_)
  rw [subdivisionSimplexHomeomorphToTop_apply, simplexFlagCell_def, h,
    weights_down_simplexHomeomorphToTop_apply, ← coe_simplex_triangulation_e_symm_apply,
    Homeomorph.symm_apply_apply, RealizationCell.affineSimplexMap_apply_val,
    Convexity.StdSimplex.weights_map, RealizationCell.coe_vertexEmbedding,
    ← Finset.orderEmbOfFin_univ_ulift card_univ_simplex i,
    Finsupp.mapDomain_apply_of_injective (Finset.orderEmbOfFin _ _).injective]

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
  exact down_subdivisionSimplexHomeomorphToTop_affineSimplexMap_simplexFlagCell π w

end PLCell

end SymplecticGeometry

end
