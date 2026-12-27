/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.ToTop
public import SymplecticGeometry.AlgebraicTopology.ChainModel.FundamentalChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Basic
public import TauCeti.AlgebraicTopology.TopologicalSimplex
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.ChangeOfCoefficients
import SymplecticGeometry.Data.Finset.Sort

/-!
# The top cell of the standard simplex and its fundamental chains

The triangulating complex of the standard `n`-simplex `SymplecticGeometry.PLCell.simplex n` has
exactly one cell of dimension `n`, the set of all `n + 1` vertices
(`SymplecticGeometry.PLCell.simplexTriangulationTopCell n`,
`SymplecticGeometry.PLCell.eq_simplexTriangulationTopCell`). Its vertices, in increasing order,
are `ULift.up i` for `i : Fin (n + 1)`, so its affine map, followed by the triangulation
homeomorphism and `SymplecticGeometry.PLCell.simplexHomeomorphToTop`, is the identity of the
standard simplex. Hence:

* the fundamental chain of the top stratum at the standard orientation is that cell with
  coefficient `1`;
* the affine singular simplex of that cell, read in Mathlib's topological simplex, is the identity
  simplex `TauCeti.idSimplex n`;
* so the fundamental singular chain of the top stratum, read in Mathlib's topological simplex, is
  `TauCeti.idSimplex n` with coefficient `1`.

## Main definitions

* `SymplecticGeometry.PLCell.simplexTriangulationTopCell n`: the `n`-cell of the triangulating
  complex of the standard `n`-simplex.

## Main results

* `SymplecticGeometry.PLCell.vertexEmbedding_simplex`: the vertices of an `n`-cell of the
  standard `n`-simplex, in increasing order, are `ULift.up i`.
* `SymplecticGeometry.PLCell.down_simplexHomeomorphToTop_triangulation_e_affineSimplexMap`: the
  affine map of such a cell, read in Mathlib's topological simplex, is the identity.
* `SymplecticGeometry.PLCell.cast_fundamentalChain_simplex_top`: the fundamental chain of the
  top stratum at the standard orientation is the top cell with coefficient `1`.
* `SymplecticGeometry.PLCell.toSSet_map_affineSingularSimplex_simplex`: the singular simplex of
  an `n`-cell of the standard `n`-simplex, read in Mathlib's topological simplex, is the
  identity simplex.
* `SymplecticGeometry.PLCell.fundamentalSingularChain_simplex_top`: the fundamental singular
  chain of the top stratum, read in Mathlib's topological simplex, is the identity simplex with
  coefficient `1`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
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

open TauCeti OrderedSimplicialChain

variable {n : ℕ}

/-- The **top cell of the triangulation of the standard `n`-simplex**: the set of all `n + 1`
vertices, as an `n`-cell of the triangulating complex. -/
def simplexTriangulationTopCell (n : ℕ) : RealizationCell (simplex.{u} n).triangulation.K n :=
  ⟨(stdSimplexIdxOrderIso (ULift.{u} (Fin (n + 1)))).symm ⊤, by
    rw [coe_stdSimplexIdxOrderIso_symm_apply]
    exact card_univ_simplex⟩

/-- The vertices of the top cell of the triangulation of the standard simplex are those of the
top stratum. -/
theorem simplexTriangulationTopCell_val_val (n : ℕ) :
    (simplexTriangulationTopCell.{u} n).val.val = (⊤ : (simplex.{u} n).Idx).val :=
  coe_stdSimplexIdxOrderIso_symm_apply _

/-- Every `n`-cell of the triangulation of the standard `n`-simplex is its top cell. -/
theorem eq_simplexTriangulationTopCell (c : RealizationCell (simplex.{u} n).triangulation.K n) :
    c = simplexTriangulationTopCell n :=
  RealizationCell.ext <| by
    rw [simplexTriangulationTopCell_val_val, coe_top_simplex]
    exact Finset.eq_univ_of_card_ulift_fin c.property

/-- The vertices of an `n`-cell of the triangulation of the standard `n`-simplex, in increasing
order, are `ULift.up i` for `i : Fin (n + 1)`. -/
theorem vertexEmbedding_simplex (c : RealizationCell (simplex.{u} n).triangulation.K n)
    (i : Fin (n + 1)) : c.vertexEmbedding i = ULift.up i :=
  c.coe_vertexEmbedding ▸ Finset.orderEmbOfFin_univ_ulift c.property i

/-- The affine map of an `n`-cell of the triangulation of the standard `n`-simplex, followed by
the triangulation homeomorphism and `simplexHomeomorphToTop`, is the identity of the standard
simplex. -/
theorem down_simplexHomeomorphToTop_triangulation_e_affineSimplexMap
    (c : RealizationCell (simplex.{u} n).triangulation.K n)
    (w : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    (simplexHomeomorphToTop n ((simplex.{u} n).triangulation.e (c.affineSimplexMap w))).down =
      w := by
  refine Convexity.StdSimplex.ext (Finsupp.ext fun i => ?_)
  rw [weights_down_simplexHomeomorphToTop_apply, ← coe_simplex_triangulation_e_symm_apply,
    Homeomorph.symm_apply_apply, RealizationCell.affineSimplexMap_apply_val,
    Convexity.StdSimplex.weights_map, ← vertexEmbedding_simplex c i,
    Finsupp.mapDomain_apply_of_injective c.vertexEmbedding.injective]

/-- The **fundamental chain of the standard simplex** at the standard orientation of its top
stratum, moved from the degree `(simplex n).dim ⊤` to the equal degree `n`, is the top cell of
the triangulation with coefficient `1`. -/
theorem cast_fundamentalChain_simplex_top :
    LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain (simplex.{u} n).triangulation.K ℤ)
        simplex_dim_top ((simplex.{u} n).fundamentalChain ⊤ (stdSimplexOrientation ⊤)) =
      Finsupp.single (simplexTriangulationTopCell n) 1 := by
  refine toFinsetFinsupp_injective ?_
  rw [toFinsetFinsupp_cast, toFinsetFinsupp_fundamentalChain,
    toFinsetFinsupp_stdSimplexOrientation_simplex, toFinsetFinsupp_single,
    simplexTriangulationTopCell_val_val]

/-- **The singular simplex of a top cell of the standard simplex is the identity simplex.** The
affine singular simplex of an `n`-cell `c` of the triangulating complex of the standard
`n`-simplex, pushed forward along the triangulation homeomorphism and then along
`simplexHomeomorphToTop`, is the identity simplex `TauCeti.idSimplex n` of Mathlib's topological
`n`-simplex. -/
theorem toSSet_map_affineSingularSimplex_simplex
    (c : RealizationCell (simplex.{u} n).triangulation.K n) :
    (TopCat.toSSet.map (TopCat.ofHom (simplex.{u} n).triangulation.e.toContinuousMap ≫
      TopCat.ofHom (simplexHomeomorphToTop.{u} n).toContinuousMap)).app _
        c.affineSingularSimplex = idSimplex n := by
  rw [← Equiv.apply_eq_iff_eq ((simplexModel.{u} n).toSSetObjEquiv _),
    toSSetObjEquiv_idSimplex, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
    RealizationCell.toSSetObjEquiv_affineSingularSimplex]
  refine ContinuousMap.ext fun w => ?_
  simp only [ContinuousMap.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom,
    Homeomorph.coe_toContinuousMap]
  refine ULift.ext ?_
  -- The right side is `ULift.up w` read in `simplexModel n`, whose `ULift.down` is `w` by
  -- definition; stating it as `w` keeps the rewrite below type correct.
  refine (?_ : _ = w)
  exact down_simplexHomeomorphToTop_triangulation_e_affineSimplexMap c w

/-- **The fundamental singular chain of the standard simplex is the identity simplex.** The
fundamental singular chain of the top stratum of the standard `n`-simplex at its standard
orientation, pushed to Mathlib's topological simplex by `simplexHomeomorphToTop` and moved from
the degree `(simplex n).dim ⊤` to the equal degree `n`, is the identity simplex
`TauCeti.idSimplex n` with coefficient `1`. -/
theorem fundamentalSingularChain_simplex_top (n : ℕ) :
    (((singularChains (ULift.{u} ℤ)).obj (simplexModel.{u} n)).XIsoOfEq simplex_dim_top).hom.hom
      ((((singularChains (ULift.{u} ℤ)).map
          (TopCat.ofHom (simplexHomeomorphToTop.{u} n).toContinuousMap)).f _).hom
        ((simplex.{u} n).fundamentalSingularChain ⊤ (stdSimplexOrientation ⊤))) =
      ((TopCat.toSSet.obj (simplexModel.{u} n)).ιChainComplex
          (R := ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (idSimplex n)).hom 1 := by
  -- Moving to the degree `n` after both homeomorphisms is moving the ordered chain.
  have hg := XIsoOfEq_hom_singularChains_map_affineSingularChainLinearMap (R := ULift.{u} ℤ)
    (TopCat.ofHom (simplex.{u} n).triangulation.e.toContinuousMap ≫
      TopCat.ofHom (simplexHomeomorphToTop.{u} n).toContinuousMap) (simplex_dim_top (n := n))
  rw [Functor.map_comp, HomologicalComplex.comp_f, ModuleCat.hom_comp] at hg
  rw [fundamentalSingularChain_apply]
  refine (hg _).trans ?_
  rw [← mapRange_cast, cast_fundamentalChain_simplex_top, Finsupp.mapRange_single,
    affineSingularChainLinearMap_single, ← Functor.map_comp, singularChainComplexFunctor_obj_map,
    map_one]
  exact (ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f _ _ _
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
      (simplexTriangulationTopCell n).affineSingularSimplex) 1).trans
    (congrArg (fun σ => ((TopCat.toSSet.obj (simplexModel.{u} n)).ιChainComplex
      (R := ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) σ).hom 1)
      (toSSet_map_affineSingularSimplex_simplex _))

end PLCell

end SymplecticGeometry

end
