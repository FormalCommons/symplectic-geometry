/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.FundamentalChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.SingularSimplex
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Basic
public import TauCeti.AlgebraicTopology.TopologicalSimplex
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.FundamentalChain

/-!
# The fundamental singular chain of a subdivided cell

For a stratum `s` of a cell `X` and an orientation `z` of `s`, the fundamental singular chain
(`SymplecticGeometry.PLCell.fundamentalSingularChain`) of `s` in the barycentric subdivision
`X.subdivision`, at `z` carried along `PLCell.subdivisionIso`, pushed to `X` by the inverse of
`subdivisionIso` and moved from the degree `X.subdivision.dim s` to `X.dim s`, is Tau Ceti's
barycentric subdivision of singular chains, `TauCeti.singularSubdivisionX`, applied to the
fundamental singular chain of `z` in `X`
(`SymplecticGeometry.PLCell.fundamentalSingularChain_subdivision`).

Both sides are sums over the cells `c` of the fundamental chain of `z` and the permutations `π`.
The fundamental chain of `s` in the subdivision gives the cell of the flag `(c, π)`
(`PLCell.flagCell`) the coefficient `sign π` times that of `c`
(`PLCell.toFinsetFinsupp_subdivision_fundamentalChain_orientationEquiv`, written as an ordered
chain in `PLCell.cast_subdivision_fundamentalChain_orientationEquiv`); the affine singular
simplex of that cell, read in `X`, is the singular simplex of `c` composed with the affine simplex
of `TauCeti.BarycentricSubdivision.vertex π` (`PLCell.toSSet_map_affineSingularSimplex_flagCell`);
and Tau Ceti's subdivision gives exactly that simplex the coefficient `sign π`
(`TauCeti.ιChainComplex_singularSubdivisionX`).

For the top stratum of the standard `n`-simplex, read further in Mathlib's topological simplex
through `PLCell.simplexHomeomorphToTop` (the homeomorphism
`PLCell.subdivisionSimplexHomeomorphToTop`) and moved to the degree `n`, the right side is
`TauCeti.singularSubdivisionX` applied to the identity simplex `TauCeti.idSimplex n`
(`SymplecticGeometry.PLCell.fundamentalSingularChain_subdivision_simplex`). This is the case of
the top stratum at its standard orientation: Tau Ceti's subdivision is natural in the space
(`TauCeti.singularSubdivision`) and commutes with the identification of equal degrees, and the
fundamental singular chain of the standard simplex itself, read in the topological simplex, is the
identity simplex (`SymplecticGeometry.PLCell.fundamentalSingularChain_simplex_top`).

Both sides live in the same chain complex: Tau Ceti's `singularChains (ULift ℤ)` of a space `X`
is, by definition, the chain complex `(TopCat.toSSet.obj X).chainComplex` with coefficients in
`ULift ℤ` on which `TauCeti.singularSubdivisionX` acts.

## Main results

* `SymplecticGeometry.PLCell.fundamentalSingularChain_subdivision`: the fundamental singular chain
  of a subdivided cell, read in the cell, is `TauCeti.singularSubdivisionX` of the cell's.
* `SymplecticGeometry.PLCell.singularSubdivisionX_chainComplexMap_affineSingularChainLinearMap`:
  for any ordered chain `y` of a cell, `TauCeti.singularSubdivisionX` of its affine singular chain
  is the affine singular chain of the flag-wise signed chain of `X.subdivision` built from `y`.
* `SymplecticGeometry.PLCell.fundamentalSingularChain_simplex_top`: the fundamental singular
  chain of the standard simplex, read in the topological simplex, is the identity simplex.
* `SymplecticGeometry.PLCell.fundamentalSingularChain_subdivision_simplex`: the fundamental
  singular chain of the subdivided standard simplex, read in the topological simplex, is
  `TauCeti.singularSubdivisionX` of the identity simplex.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.1, the barycentric subdivision in the proof
  of Proposition 2.21.
-/

public section

noncomputable section

open CategoryTheory Simplicial AbstractSimplicialComplex TauCeti OrderedSimplicialChain

universe u

namespace SymplecticGeometry

namespace PLCell

/-! ### Every cell -/

/-- **Tau Ceti's barycentric subdivision of an affine singular chain.** Let `y` be an ordered
`d`-chain of the triangulating complex of a cell `X`. Tau Ceti's subdivision
`TauCeti.singularSubdivisionX` of the affine singular chain of `y` in `X` is the affine singular
chain, pushed to `X` along the triangulation of `X.subdivision` and the inverse of
`subdivisionIso`, of the chain of `X.subdivision` that gives the cell of each flag `(c, π)`
(`PLCell.flagCell`) the coefficient `sign π` times that of `c` in `y`. -/
theorem singularSubdivisionX_chainComplexMap_affineSingularChainLinearMap (X : PLCell.{u})
    {d : ℕ} (y : OrderedSimplicialChain X.triangulation.K ℤ d) :
    ((SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom X.subdivision.triangulation.e.toContinuousMap ≫ TopCat.ofHom
          (Iso.toPLHomeomorph (inv X.subdivisionIso)).toHomeomorph.toContinuousMap))
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).f d).hom
      (affineSingularChainLinearMap X.subdivision.triangulation.K (ULift.{u} ℤ) d
        (Finsupp.mapRange (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom (map_zero _)
          (y.sum fun c a => ∑ π : Equiv.Perm (Fin (d + 1)),
            Finsupp.single (flagCell c.val.property c.property π) (Equiv.Perm.sign π * a)))) =
      (singularSubdivisionX (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (TopCat.of X) d).hom
        (((SSet.chainComplexMap (TopCat.toSSet.map
            (TopCat.ofHom X.triangulation.e.toContinuousMap))
            (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).f d).hom
          (affineSingularChainLinearMap X.triangulation.K (ULift.{u} ℤ) d
            (Finsupp.mapRange (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom (map_zero _)
              y))) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y₁ y₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        simp [mul_add, Finsupp.single_add, Finset.sum_add_distrib]),
      Finsupp.mapRange_add (map_add _), Finsupp.mapRange_add (map_add _), map_add, map_add,
      map_add, map_add, map_add, h₁, h₂]
  | single c a =>
    rw [Finsupp.sum_single_index (by simp), Finsupp.mapRange_finsetSum, map_sum, map_sum,
      Finsupp.mapRange_single, affineSingularChainLinearMap_single,
      ← LinearMap.comp_apply (ModuleCat.Hom.hom _) (ModuleCat.Hom.hom _), ← ModuleCat.hom_comp,
      ← LinearMap.comp_apply (ModuleCat.Hom.hom _) (ModuleCat.Hom.hom _), ← ModuleCat.hom_comp,
      SSet.ι_chainComplexMap_f_assoc, ιChainComplex_singularSubdivisionX, ModuleCat.hom_sum,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finsupp.mapRange_single, affineSingularChainLinearMap_single,
      ← LinearMap.comp_apply (ModuleCat.Hom.hom _) (ModuleCat.Hom.hom _), ← ModuleCat.hom_comp,
      SSet.ι_chainComplexMap_f, toSSet_map_affineSingularSimplex_flagCell,
      TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
      RealizationCell.toSSetObjEquiv_affineSingularSimplex, ConcreteCategory.hom_ofHom,
      Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply, ← map_zsmul, ← map_zsmul,
      smul_eq_mul]

/-- **The fundamental singular chain of a subdivided cell is Tau Ceti's barycentric subdivision
of the cell's.** For a stratum `s` of a cell `X` and an orientation `z` of `s`, the fundamental
singular chain of `s` in `X.subdivision`, at `z` carried along `subdivisionIso`, pushed to `X` by
the inverse of `subdivisionIso` and moved from the degree `X.subdivision.dim s` to the equal
degree `X.dim s`, is `TauCeti.singularSubdivisionX` applied to the fundamental singular chain of
`z` in `X`. -/
theorem fundamentalSingularChain_subdivision (X : PLCell.{u}) (s : X.Idx) (z : X.orientation s) :
    (((singularChains (ULift.{u} ℤ)).obj (TopCat.of X)).XIsoOfEq (subdivision_dim X s)).hom.hom
      ((((singularChains (ULift.{u} ℤ)).map (TopCat.ofHom
          (Iso.toPLHomeomorph (inv X.subdivisionIso)).toHomeomorph.toContinuousMap)).f _).hom
        (X.subdivision.fundamentalSingularChain s
          (X.subdivisionIso.orientationEquiv (subdivisionIso_idxIso_apply _ s) z))) =
      (singularSubdivisionX (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (TopCat.of X)
        (X.dim s)).hom (X.fundamentalSingularChain s z) := by
  -- Moving to the degree `X.dim s` after both maps is moving the ordered chain.
  have hg := XIsoOfEq_hom_singularChains_map_affineSingularChainLinearMap (R := ULift.{u} ℤ)
    (TopCat.ofHom X.subdivision.triangulation.e.toContinuousMap ≫ TopCat.ofHom
      (Iso.toPLHomeomorph (inv X.subdivisionIso)).toHomeomorph.toContinuousMap)
    (subdivision_dim X s)
  rw [Functor.map_comp, HomologicalComplex.comp_f _ _ (X.subdivision.dim s),
    ModuleCat.hom_comp] at hg
  rw [fundamentalSingularChain_apply]
  refine (hg _).trans ?_
  rw [← Functor.map_comp, ← mapRange_cast, cast_subdivision_fundamentalChain_orientationEquiv,
    fundamentalSingularChain_apply]
  exact singularSubdivisionX_chainComplexMap_affineSingularChainLinearMap X _

/-! ### The subdivided standard simplex -/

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
  -- The only `n`-cell of the triangulation is the simplex of all vertices.
  let c₀ : RealizationCell (simplex.{u} n).triangulation.K n :=
    ⟨(stdSimplexIdxOrderIso (ULift.{u} (Fin (n + 1)))).symm ⊤, by
      rw [coe_stdSimplexIdxOrderIso_symm_apply]
      exact card_univ_simplex⟩
  have hc : LinearEquiv.cast (R := ℤ)
      (M := OrderedSimplicialChain (simplex.{u} n).triangulation.K ℤ) simplex_dim_top
      ((simplex.{u} n).fundamentalChain ⊤ (stdSimplexOrientation ⊤)) = Finsupp.single c₀ 1 := by
    refine toFinsetFinsupp_injective ?_
    rw [toFinsetFinsupp_cast, toFinsetFinsupp_fundamentalChain,
      toFinsetFinsupp_stdSimplexOrientation_simplex, toFinsetFinsupp_single]
    exact congrArg (Finsupp.single · 1) (coe_stdSimplexIdxOrderIso_symm_apply _).symm
  -- Moving to the degree `n` after both homeomorphisms is moving the ordered chain.
  have hg := XIsoOfEq_hom_singularChains_map_affineSingularChainLinearMap (R := ULift.{u} ℤ)
    (TopCat.ofHom (simplex.{u} n).triangulation.e.toContinuousMap ≫
      TopCat.ofHom (simplexHomeomorphToTop.{u} n).toContinuousMap) (simplex_dim_top (n := n))
  rw [Functor.map_comp, HomologicalComplex.comp_f, ModuleCat.hom_comp] at hg
  rw [fundamentalSingularChain_apply]
  refine (hg _).trans ?_
  rw [← mapRange_cast, hc, Finsupp.mapRange_single, affineSingularChainLinearMap_single,
    ← Functor.map_comp, singularChainComplexFunctor_obj_map, map_one]
  exact (ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f _ _ _
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) c₀.affineSingularSimplex) 1).trans
    (congrArg (fun σ => ((TopCat.toSSet.obj (simplexModel.{u} n)).ιChainComplex
      (R := ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) σ).hom 1)
      (toSSet_map_affineSingularSimplex_simplex c₀))

/-- **The fundamental singular chain of the subdivided standard simplex is Tau Ceti's
barycentric subdivision of the identity simplex.** The fundamental singular chain of the top
stratum of `(simplex n).subdivision`, at the standard orientation carried along `subdivisionIso`,
pushed to Mathlib's topological simplex by the inverse of `subdivisionIso` followed by
`simplexHomeomorphToTop`, and moved from the degree `(simplex n).subdivision.dim ⊤` to the equal
degree `n`, is `TauCeti.singularSubdivisionX` applied to the identity simplex
`TauCeti.idSimplex n` with coefficient `1`. This is `fundamentalSingularChain_subdivision` for the
top stratum, read in the topological simplex by `fundamentalSingularChain_simplex_top`. -/
theorem fundamentalSingularChain_subdivision_simplex (n : ℕ) :
    (((singularChains (ULift.{u} ℤ)).obj (simplexModel.{u} n)).XIsoOfEq
        ((subdivision_dim _ ⊤).trans simplex_dim_top)).hom.hom
      ((((singularChains (ULift.{u} ℤ)).map
          (TopCat.ofHom (subdivisionSimplexHomeomorphToTop.{u} n).toContinuousMap)).f _).hom
        ((simplex.{u} n).subdivision.fundamentalSingularChain ⊤
          ((simplex.{u} n).subdivisionIso.orientationEquiv (subdivisionIso_idxIso_apply _ ⊤)
            (stdSimplexOrientation ⊤)))) =
      (singularSubdivisionX (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (simplexModel.{u} n) n).hom
        (((TopCat.toSSet.obj (simplexModel.{u} n)).ιChainComplex
          (R := ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (idSimplex n)).hom 1) := by
  let T := TopCat.ofHom (simplexHomeomorphToTop.{u} n).toContinuousMap
  let R := ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)
  rw [subdivisionSimplexHomeomorphToTop_def, Homeomorph.toContinuousMap_trans,
    TopCat.ofHom_comp, Functor.map_comp, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    ← HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom _ (subdivision_dim _ ⊤) simplex_dim_top,
    ModuleCat.comp_apply, ← ModuleCat.comp_apply (((singularChains (ULift.{u} ℤ)).map T).f _),
    HomologicalComplex.XIsoOfEq_hom_naturality, ModuleCat.comp_apply,
    fundamentalSingularChain_subdivision, ← fundamentalSingularChain_simplex_top]
  -- Tau Ceti's subdivision commutes with `T` and with the identification of equal degrees.
  have hN := HomologicalComplex.congr_hom ((singularSubdivision R).naturality T)
    ((simplex.{u} n).dim ⊤)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, singularSubdivision_app,
    singularSubdivision_app, singularSubdivisionChainMap_f, singularSubdivisionChainMap_f] at hN
  have hX := HomologicalComplex.XIsoOfEq_hom_naturality
    (singularSubdivisionChainMap R (simplexModel.{u} n)) (simplex_dim_top (n := n))
  rw [singularSubdivisionChainMap_f, singularSubdivisionChainMap_f] at hX
  -- Both sides are the images of the same chain under the two composites of `hN` and `hX`,
  -- which `exact` unfolds.
  exact (congrArg _ (ConcreteCategory.congr_hom hN _).symm).trans
    (ConcreteCategory.congr_hom hX _)

end PLCell

end SymplecticGeometry

end
