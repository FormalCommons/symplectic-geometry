/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CodimensionOneTriple
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.PolyhedronTriple

/-!
# The incidence map through relative singular homology of a triple

Let `t < s` be strata of a cell `X` (`SymplecticGeometry.PLCell`) with `X.dim s = X.dim t + 1`.
The closed stratum `X.stratum ⁻¹' Iic s`, the union `A = X.stratum ⁻¹' Iio s` of the closed strata
below `s`, and its part `B = A \ X.stratum ⁻¹' {t}` off the open stratum of `t` form a triple of
nested subsets of `X`, `SymplecticGeometry.PLCell.lowerStrataTriple t s`. Its outer pair is
`X.closedStratumPair s` and its inner pair is `X.lowerStrataPair t s`.

This file shows that the incidence map `SymplecticGeometry.PLCell.incidence` is read off from the
connecting morphism `H_{X.dim s}(closedStratumPair s) ⟶ H_{X.dim t}(A, B)` of this triple: through
the identifications `SymplecticGeometry.PLCell.orientationEquivSingularHomology` of the orientation
modules with relative singular homology, that connecting morphism agrees with the incidence map
followed by the map of singular homology induced by the inclusion of pairs
`X.closedStratumPair t ⟶ X.lowerStrataPair t s`. That map is injective in degree `X.dim t`
(`SymplecticGeometry.PLCell.injective_singularHomologyMap_closedStratumPairToLowerStrataPair`), so
this determines the incidence map. Everything in the statement is defined by the topology of the
strata, without the triangulation.

The proof moves `SymplecticGeometry.PLCell.triple_δ_eq_homologyMap_incidence`, the same statement
for relative ordered simplicial homology of the triangulating complex, to singular homology. The
triangulation homeomorphism is a map of triples from the triple of polyhedra
(`AbstractSimplicialComplex.realizationPolyhedronTriple`) to `lowerStrataTriple t s`
(`SymplecticGeometry.PLCell.lowerStrataPolyhedronTripleHom`), so the connecting morphisms of the two
triples correspond (`TauCeti.TopTriple.singularHomologyδ_naturality`). The simplicial–singular
comparison carries the simplicial connecting morphism of the triple to the singular one
(`TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology_hom_comp_triple_singularHomologyδ`),
and the map of the inclusions of subcomplexes to the map of pairs of polyhedra
(`TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology_hom_naturality`), which is the
inclusion of pairs (`SymplecticGeometry.PLCell.closedStratumPairToLowerStrataPair_eq`).

## Main definitions

* `SymplecticGeometry.PLCell.lowerStrataTriple t s`: the triple of the closed stratum of `s`, the
  union of the closed strata below `s`, and its part off the open stratum of `t`.
* `SymplecticGeometry.PLCell.lowerStrataPolyhedronTripleHom`: for `X.dim s = X.dim t + 1`, the map
  of triples from the triple of polyhedra to `lowerStrataTriple t s` given by the triangulation
  homeomorphism.

## Main results

* `SymplecticGeometry.PLCell.lowerStrataTriple_singularHomologyδ_orientationEquivSingularHomology`:
  the connecting morphism of `lowerStrataTriple t s` sends the singular class of `z` to the image
  of the singular class of `X.incidence hts hdim z` under the inclusion of pairs.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1–8.7.2
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.1 (the long exact sequence of a
  triple) and Theorem 2.27 (simplicial and singular homology of pairs agree, compatibly with
  their long exact sequences).
-/

public section

noncomputable section

open CategoryTheory Set TauCeti PreAbstractSimplicialComplex AbstractSimplicialComplex

universe u

namespace SymplecticGeometry

namespace PLCell

variable (X : PLCell.{u})

/-- The triple of nested subsets of `X` formed by the closed stratum `X.stratum ⁻¹' Iic s`, the
union `X.stratum ⁻¹' Iio s` of the closed strata below `s`, and its part
`X.stratum ⁻¹' Iio s \ X.stratum ⁻¹' {t}` off the open stratum of `t`. Its outer pair is
`X.closedStratumPair s` and its inner pair is `X.lowerStrataPair t s`. -/
abbrev lowerStrataTriple (t s : X.Idx) : TopTriple.{u} :=
  TopTriple.ofInclusions (X := TopCat.of X) (s := X.stratum ⁻¹' Iio s \ X.stratum ⁻¹' {t})
    (t := X.stratum ⁻¹' Iio s) (w := X.stratum ⁻¹' Iic s) sdiff_subset
    (preimage_mono Iio_subset_Iic_self)

variable {X}

/-- For `X.dim s = X.dim t + 1`, the triangulation homeomorphism as a map of triples from the
triple of polyhedra of `X.lowerStrataSubcomplex t s ≤ ∂(X.subcomplex s) ≤ X.subcomplex s`, in the
realization of the triangulating complex, to `X.lowerStrataTriple t s`. -/
def lowerStrataPolyhedronTripleHom {t s : X.Idx} (hdim : X.dim s = X.dim t + 1) :
    X.triangulation.K.realizationPolyhedronTriple
        (X.lowerStrataSubcomplex_le_pseudomanifoldBoundary t s)
        ((X.subcomplex s).pseudomanifoldBoundary_le (k := X.dim s)) ⟶
      X.lowerStrataTriple t s :=
  TopTriple.homMk (TopPair.Hom.snd (lowerStrataPolyhedronPairIso hdim).hom)
    (TopPair.Hom.fst (lowerStrataPolyhedronPairIso hdim).hom)
    (TopPair.Hom.fst (X.realizationPolyhedronPairIso s).hom)
    (TopPair.Hom.w (lowerStrataPolyhedronPairIso hdim).hom).symm
    (by
      ext x
      exact Subtype.ext ((X.realizationPolyhedronPairIso_hom_fst_apply s _).trans
        (lowerStrataPolyhedronPairIso_hom_fst_apply hdim x).symm))

/-- On outer pairs, `PLCell.lowerStrataPolyhedronTripleHom` is
`PLCell.realizationPolyhedronPairIso`. -/
theorem outerPair_map_lowerStrataPolyhedronTripleHom {t s : X.Idx}
    (hdim : X.dim s = X.dim t + 1) :
    TopTriple.outerPair.map (lowerStrataPolyhedronTripleHom hdim) =
      (X.realizationPolyhedronPairIso s).hom :=
  TopPair.hom_ext_of_fst _ <| by
    rw [lowerStrataPolyhedronTripleHom]
    exact (TopTriple.outerPair_map_fst _).trans (TopTriple.homFst_homMk _ _ _ _ _)

/-- On inner pairs, `PLCell.lowerStrataPolyhedronTripleHom` is
`PLCell.lowerStrataPolyhedronPairIso`. -/
theorem innerPair_map_lowerStrataPolyhedronTripleHom {t s : X.Idx}
    (hdim : X.dim s = X.dim t + 1) :
    TopTriple.innerPair.map (lowerStrataPolyhedronTripleHom hdim) =
      (lowerStrataPolyhedronPairIso hdim).hom :=
  TopPair.hom_ext_of_fst _ <| by
    rw [lowerStrataPolyhedronTripleHom]
    exact (TopTriple.innerPair_map_fst _).trans (TopTriple.homSnd_homMk _ _ _ _ _)

/-- **The incidence map through the connecting morphism of a triple of strata.** Let `t < s` be
strata of a cell `X` with `X.dim s = X.dim t + 1`. The connecting morphism
`H_{X.dim s}(X.closedStratumPair s) ⟶ H_{X.dim t}(X.lowerStrataPair t s)` of the triple
`X.lowerStrataTriple t s`, with coefficients in `ULift ℤ`, sends the singular class
`X.orientationEquivSingularHomology s z` of `z : X.orientation s` to the image of the singular
class of `X.incidence hts hdim z` under the map induced by the inclusion of pairs
`X.closedStratumPair t ⟶ X.lowerStrataPair t s`. -/
theorem lowerStrataTriple_singularHomologyδ_orientationEquivSingularHomology {t s : X.Idx}
    (hts : t < s) (hdim : X.dim s = X.dim t + 1) (z : X.orientation s) :
    ((X.lowerStrataTriple t s).singularHomologyδ (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
        (X.dim s) (X.dim t) hdim.symm).hom (X.orientationEquivSingularHomology s z) =
      (TopPair.singularHomologyMap (X.closedStratumPairToLowerStrataPair hts)
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim t)).hom
        (X.orientationEquivSingularHomology t (X.incidence hts hdim z)) := by
  have hM : (X.subcomplex t).map
      (SimplicialMap.id X.triangulation.K.toPreAbstractSimplicialComplex) ≤
        (X.subcomplex s).pseudomanifoldBoundary (X.dim s) := by
    rw [SimplicialMap.coe_id, PreAbstractSimplicialComplex.map_id]
    exact X.subcomplex_le_pseudomanifoldBoundary hts
  have hL : ((X.subcomplex t).pseudomanifoldBoundary (X.dim t)).map
      (SimplicialMap.id X.triangulation.K.toPreAbstractSimplicialComplex) ≤
        X.lowerStrataSubcomplex t s := by
    rw [SimplicialMap.coe_id, PreAbstractSimplicialComplex.map_id]
    exact pseudomanifoldBoundary_le_lowerStrataSubcomplex hts
  -- The simplicial–singular comparison and the connecting morphisms of the triples, in degrees
  -- `n` and `m` with `m + 1 = n`, since `X.dim s` is not syntactically a successor.
  have hδ : ∀ (n m : ℕ) (h : m + 1 = n),
      (relativeOrderedSimplicialChainComplexTripleShortComplex_shortExact
          (K := X.triangulation.K) (ULift.{u} ℤ)
          (X.lowerStrataSubcomplex_le_pseudomanifoldBoundary t s)
          ((X.subcomplex s).pseudomanifoldBoundary_le (X.dim s))).δ n m h ≫
        (relativeOrderedSimplicialHomologyIsoSingularHomology X.triangulation.K (ULift.{u} ℤ)
          (X.lowerStrataSubcomplex_le_pseudomanifoldBoundary t s) m).hom =
      (relativeOrderedSimplicialHomologyIsoSingularHomology X.triangulation.K (ULift.{u} ℤ)
          ((X.subcomplex s).pseudomanifoldBoundary_le (k := X.dim s)) n).hom ≫
        (X.triangulation.K.realizationPolyhedronTriple
          (X.lowerStrataSubcomplex_le_pseudomanifoldBoundary t s)
          ((X.subcomplex s).pseudomanifoldBoundary_le (k := X.dim s))).singularHomologyδ
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) n m h := by
    rintro _ m rfl
    exact relativeOrderedSimplicialHomologyIsoSingularHomology_hom_comp_triple_singularHomologyδ
      _ _ _ _ m
  have hnat := relativeOrderedSimplicialHomologyIsoSingularHomology_hom_naturality (ULift.{u} ℤ)
    _ ((X.subcomplex t).pseudomanifoldBoundary_le (k := X.dim t))
    (X.lowerStrataSubcomplex_le_pseudomanifoldBoundary t s) hM hL (X.dim t)
  rw [relativeOrderedSimplicialChainComplexSimplicialMap_id_eq_map _ hM hL
    (X.subcomplex_le_pseudomanifoldBoundary hts)
    (pseudomanifoldBoundary_le_lowerStrataSubcomplex hts)] at hnat
  have hT := TopTriple.singularHomologyδ_naturality (lowerStrataPolyhedronTripleHom hdim)
    (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s) (X.dim t) hdim.symm
  rw [outerPair_map_lowerStrataPolyhedronTripleHom,
    innerPair_map_lowerStrataPolyhedronTripleHom] at hT
  -- The inclusion of pairs, read through the identifications with pairs of polyhedra.
  have hincl := (Iso.inv_comp_eq _).mp (closedStratumPairToLowerStrataPair_eq hts hdim hM hL).symm
  have h1 := hδ _ _ hdim.symm =≫
    TopPair.singularHomologyMap (lowerStrataPolyhedronPairIso hdim).hom
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim t)
  rw [Category.assoc, Category.assoc, hT] at h1
  have h2 := hnat =≫
    TopPair.singularHomologyMap (lowerStrataPolyhedronPairIso hdim).hom
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim t)
  rw [Category.assoc, Category.assoc, ← TopPair.singularHomologyMap_comp, hincl,
    TopPair.singularHomologyMap_comp] at h2
  have e1 := fun x ↦ LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) x
  have e2 := fun x ↦ LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h2) x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1 e2
  rw [orientationEquivSingularHomology_apply, orientationEquivSingularHomology_apply, ← e1,
    triple_δ_eq_homologyMap_incidence ULift.ringEquiv.symm hts hdim z, e2]

end PLCell

end SymplecticGeometry

end
