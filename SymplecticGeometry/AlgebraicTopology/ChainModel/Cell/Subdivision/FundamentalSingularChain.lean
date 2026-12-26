/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.ToTop
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.FundamentalChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Basic
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Basic
public import TauCeti.AlgebraicTopology.TopologicalSimplex
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.FundamentalChain
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.SingularSimplex

/-!
# The fundamental singular chain of the subdivided standard simplex

The fundamental singular chain (`SymplecticGeometry.PLCell.fundamentalSingularChain`) of the top
stratum of the barycentric subdivision `(PLCell.simplex n).subdivision` of the standard
`n`-simplex, at the standard orientation carried along `PLCell.subdivisionIso`, pushed to
Mathlib's topological simplex by the inverse of `subdivisionIso` and
`PLCell.simplexHomeomorphToTop`, and moved from the degree `dim ⊤` of the top stratum to `n`, is
Tau Ceti's barycentric subdivision of singular chains, `TauCeti.singularSubdivisionX`, applied
to the identity simplex `TauCeti.idSimplex n`
(`SymplecticGeometry.PLCell.fundamentalSingularChain_subdivision_simplex`).

Both sides are computed coefficient by coefficient. The fundamental chain of the top stratum is
`∑ π, sign π` times the cell of the flag `PLCell.simplexFlagCell π`
(`PLCell.toFinsetFinsupp_subdivision_fundamentalChain`); the affine singular simplex of that cell,
carried to the topological simplex, is the singular simplex that
`TauCeti.ιChainComplex_singularSubdivisionX` attaches to `π` and the identity simplex
(`PLCell.toSSet_map_affineSingularSimplex_simplexFlagCell`); and Tau Ceti's subdivision gives
that simplex the coefficient `sign π` too. In particular no sign from the orientation
conventions appears.

Both sides live in the same chain complex: Tau Ceti's `singularChains (ULift ℤ)` of a space `X`
is, by definition, the chain complex `(TopCat.toSSet.obj X).chainComplex` with coefficients in
`ULift ℤ` on which `TauCeti.singularSubdivisionX` acts.

## Main results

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

variable {n : ℕ}

/-- The computation behind `fundamentalSingularChain_subdivision_simplex`, for an ordered chain in
any degree `k = n` whose function on finite sets is the signed sum of the flags. -/
private theorem XIsoOfEq_chainComplexMap_affineSingularChainLinearMap {k : ℕ} (h : k = n)
    (x : OrderedSimplicialChain (simplex.{u} n).subdivision.triangulation.K ℤ k)
    (hx : toFinsetFinsupp ℤ k x =
      ∑ π : Equiv.Perm (Fin (n + 1)), Finsupp.single (simplexFlag.{u} π) (Equiv.Perm.sign π : ℤ)) :
    (((TopCat.toSSet.obj (simplexModel.{u} n)).chainComplex
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).XIsoOfEq h).hom.hom
        (((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom
            ((simplexHomeomorphToTop.{u} n).toContinuousMap.comp ⟨_, map_continuous
              (ConcreteCategory.hom (inv (simplex.{u} n).subdivisionIso))⟩)))
            (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).f k).hom
          (((SSet.chainComplexMap (TopCat.toSSet.map
              (TopCat.ofHom (simplex.{u} n).subdivision.triangulation.e.toContinuousMap))
              (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).f k).hom
            (affineSingularChainLinearMap (simplex.{u} n).subdivision.triangulation.K
              (ULift.{u} ℤ) k
              (Finsupp.mapRange (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom
                (map_zero _) x)))) =
      (singularSubdivisionX (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (simplexModel.{u} n) n).hom
        (((TopCat.toSSet.obj (simplexModel.{u} n)).ιChainComplex
          (R := ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (idSimplex n)).hom 1) := by
  subst h
  have hx' : x = ∑ π : Equiv.Perm (Fin (k + 1)),
      Finsupp.single (simplexFlagCell.{u} π) (Equiv.Perm.sign π : ℤ) := by
    refine toFinsetFinsupp_injective ?_
    rw [hx, map_sum]
    simp only [toFinsetFinsupp_single, simplexFlagCell_val]
  have hmap : Finsupp.mapRange (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom
      (map_zero _) x = ∑ π : Equiv.Perm (Fin (k + 1)),
        Finsupp.single (simplexFlagCell.{u} π) (ULift.up (Equiv.Perm.sign π : ℤ)) := by
    rw [hx']
    have := map_sum (Finsupp.mapRange.addMonoidHom
      (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom.toAddMonoidHom)
      (fun π : Equiv.Perm (Fin (k + 1)) =>
        Finsupp.single (simplexFlagCell.{u} π) (Equiv.Perm.sign π : ℤ)) Finset.univ
    simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single] at this
    exact this
  rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, ModuleCat.hom_id, LinearMap.id_apply, hmap,
    ← LinearMap.comp_apply (ModuleCat.Hom.hom _) (ModuleCat.Hom.hom _), ← ModuleCat.hom_comp,
    ← HomologicalComplex.comp_f, ← Functor.map_comp, ← Functor.map_comp,
    ← LinearMap.comp_apply (ModuleCat.Hom.hom _) (ModuleCat.Hom.hom _), ← ModuleCat.hom_comp,
    ιChainComplex_singularSubdivisionX, map_sum, map_sum, ModuleCat.hom_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [affineSingularChainLinearMap_single, ← LinearMap.comp_apply (ModuleCat.Hom.hom _)
    (ModuleCat.Hom.hom _), ← ModuleCat.hom_comp, SSet.ι_chainComplexMap_f]
  have hz : (ULift.up (Equiv.Perm.sign π : ℤ) : ULift.{u} ℤ) = (Equiv.Perm.sign π : ℤ) • 1 :=
    ULift.ext (by simp)
  rw [toSSet_map_affineSingularSimplex_simplexFlagCell π, hz, map_zsmul, Units.smul_def,
    ModuleCat.hom_zsmul, LinearMap.smul_apply]

/-- **The fundamental singular chain of the subdivided standard simplex is Tau Ceti's
barycentric subdivision of the identity simplex.** The fundamental singular chain of the top
stratum of `(simplex n).subdivision`, at the standard orientation carried along `subdivisionIso`,
pushed to Mathlib's topological simplex by the inverse of `subdivisionIso` followed by
`simplexHomeomorphToTop`, and moved from the degree `(simplex n).subdivision.dim ⊤` to the equal
degree `n`, is `TauCeti.singularSubdivisionX` applied to the identity simplex
`TauCeti.idSimplex n` with coefficient `1`. -/
theorem fundamentalSingularChain_subdivision_simplex (n : ℕ) :
    (((singularChains (ULift.{u} ℤ)).obj (simplexModel.{u} n)).XIsoOfEq
        ((subdivision_dim _ ⊤).trans simplex_dim_top)).hom.hom
      ((((singularChains (ULift.{u} ℤ)).map
          (TopCat.ofHom ((simplexHomeomorphToTop.{u} n).toContinuousMap.comp
            ⟨_, map_continuous (ConcreteCategory.hom (inv (simplex.{u} n).subdivisionIso))⟩))).f
          _).hom
        ((simplex.{u} n).subdivision.fundamentalSingularChain ⊤
          ((simplex.{u} n).subdivisionIso.orientationEquiv (subdivisionIso_idxIso_apply _ ⊤)
            (stdSimplexOrientation ⊤)))) =
      (singularSubdivisionX (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (simplexModel.{u} n) n).hom
        (((TopCat.toSSet.obj (simplexModel.{u} n)).ιChainComplex
          (R := ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (idSimplex n)).hom 1) := by
  rw [fundamentalSingularChain_apply]
  exact XIsoOfEq_chainComplexMap_affineSingularChainLinearMap _ _
    (toFinsetFinsupp_subdivision_fundamentalChain n)

end PLCell

end SymplecticGeometry

end
