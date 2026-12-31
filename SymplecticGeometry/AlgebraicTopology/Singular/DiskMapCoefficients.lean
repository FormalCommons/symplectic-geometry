/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.DiskSphere
public import SymplecticGeometry.AlgebraicTopology.Singular.RelativeMapCoefficients
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars
import SymplecticGeometry.AlgebraicTopology.Singular.SphereMapCoefficients
import TauCeti.AlgebraicTopology.Singular.Coefficients.Disk

/-!
# The homology of the disk pair along an exact functor of coefficients

Let `F : C ⥤ D` be an additive functor between abelian categories with coproducts that preserves
coproducts and homology, and let `R : C`. Tau Ceti identifies the relative homology
`Hₘ(Dᵐ, ∂Dᵐ; R)` of the disk pair in its dimension with `R`
(`TauCeti.singularHomologyDiskBoundaryPairIso`), and the library identifies `F (Hₘ(P; R))` with
`Hₘ(P; F R)` for a topological pair `P` (`TopPair.singularHomologyMapCoefficientsIso`). This file
shows that the two agree: the comparison followed by the identification with coefficients `F R`
is `F` applied to the identification with coefficients `R`
(`TauCeti.singularHomologyDiskBoundaryPairIso_hom_functor_naturality`). So `F` carries the
generator of `Hₘ(Dᵐ, ∂Dᵐ; R)` to that of `Hₘ(Dᵐ, ∂Dᵐ; F R)`.

The proof follows that of Tau Ceti's
`TauCeti.singularHomologyDiskBoundaryPairIso_hom_coefficient_naturality`, which compares the
identifications for two coefficient objects of one category. In dimension zero the quotient map
from the homology of the point and the augmentation commute with the comparison
(`TopPair.map_singularHomologyπ_comp_singularHomologyMapCoefficientsIso_hom` and
`CategoryTheory.Functor.singularHomologyFunctorObjCompIso_hom_app_singularHomology₀ε`); in
positive dimension the reduced connecting morphism of the pair and the standard generator of the
boundary sphere do
(`TopPair.map_reducedSingularHomologyδ_comp_reducedSingularHomologyFunctorCompIso_hom` and
`TauCeti.reducedSingularHomologyTopCatSphereIso_hom_functor_naturality`).

Restriction of scalars along a ring homomorphism `f : R →+* S` is such a functor, whatever the
universes of `R` and `S`. For an `R`-linear map `g : M ⟶ f^* N`, the change of coefficients
`SSetPair.restrictScalarsHomologyMap f g` on the disk pair, followed by the restriction of scalars
of the identification with coefficients `N`, is the identification with coefficients `M` followed
by `g` (`TauCeti.singularHomologyDiskBoundaryPairIso_hom_restrictScalars_naturality`). The change
of coefficients is written with the comparison for the restriction of scalars
(`SSetPair.restrictScalarsHomologyMap_eq_homologyMap_comp_homologyMapCoefficientsIso_inv`), so
the statement follows from the one above and from Tau Ceti's
`TauCeti.singularHomologyDiskBoundaryPairIso_hom_coefficient_naturality` for `g` in the category
of `R`-modules.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (Example 2.23) and
  Section 2.2 (homology with coefficients).
-/

public section

open CategoryTheory Limits AlgebraicTopology

universe w v v' u u' w'

namespace TauCeti

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [HasCoproducts.{w} C] [HasCoproducts.{w} D] (F : C ⥤ D) [F.Additive]
  [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] [F.PreservesHomology] (R : C)

/-- **The identification of the relative homology of a disk with the coefficients commutes with an
exact functor of coefficients.** The comparison `F (Hₘ(Dᵐ, ∂Dᵐ; R)) ≅ Hₘ(Dᵐ, ∂Dᵐ; F R)` followed by
the identification `Hₘ(Dᵐ, ∂Dᵐ; F R) ≅ F R` of `TauCeti.singularHomologyDiskBoundaryPairIso` is `F`
applied to the identification `Hₘ(Dᵐ, ∂Dᵐ; R) ≅ R`, in every dimension `m`, zero included. -/
@[reassoc]
theorem singularHomologyDiskBoundaryPairIso_hom_functor_naturality (m : ℕ) :
    ((diskBoundaryPair.{w} m).singularHomologyMapCoefficientsIso F R m).hom ≫
        (singularHomologyDiskBoundaryPairIso (F.obj R) m).hom =
      F.map (singularHomologyDiskBoundaryPairIso R m).hom := by
  cases m with
  | zero =>
    have hπ := TopPair.map_singularHomologyπ_comp_singularHomologyMapCoefficientsIso_hom
      F R (diskBoundaryPair.{w} 0) 0
    have hR := IsIso.hom_inv_id_assoc ((diskBoundaryPair.{w} 0).singularHomologyπ R 0)
      ((TopCat.disk.{w} 0).singularHomology₀ε R)
    have hFR := IsIso.hom_inv_id_assoc ((diskBoundaryPair.{w} 0).singularHomologyπ (F.obj R) 0)
      ((TopCat.disk.{w} 0).singularHomology₀ε (F.obj R))
    rw [← cancel_epi (F.map ((diskBoundaryPair.{w} 0).singularHomologyπ R 0)),
      singularHomologyDiskBoundaryPairIso_zero_hom, singularHomologyDiskBoundaryPairIso_zero_hom]
    -- The homology of the point `D⁰` is written both through the singular homology functor and
    -- through the simplicial set of the pair, which agree only up to unfolding, so the square of
    -- the quotient map and that of the augmentation are composed as terms.
    exact ((reassoc_of% hπ) _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hFR).trans
      ((Functor.singularHomologyFunctorObjCompIso_hom_app_singularHomology₀ε F R _).trans
        ((congrArg F.map hR.symm).trans (F.map_comp _ _)))))
  | succ m =>
    have hδ := TopPair.map_reducedSingularHomologyδ_comp_reducedSingularHomologyFunctorCompIso_hom
      F R (diskBoundaryPair.{w} (m + 1)) m
    have hS := reducedSingularHomologyTopCatSphereIso_hom_functor_naturality F R m
    rw [singularHomologyDiskBoundaryPairIso_succ_hom, singularHomologyDiskBoundaryPairIso_succ_hom]
    -- The boundary of the disk is `TopCat.sphere m` only up to unfolding, so the square of the
    -- connecting morphism and the statement for the sphere are composed as terms.
    exact ((reassoc_of% hδ) _).symm.trans ((congrArg (_ ≫ ·) hS).trans (F.map_comp _ _).symm)

section RestrictScalars

variable {R : Type v} {S : Type w'} [Ring R] [Ring S] (f : R →+* S) {M : ModuleCat.{w} R}
  {N : ModuleCat.{w} S} (g : M ⟶ (ModuleCat.restrictScalars f).obj N)

/-- **The identification of the relative homology of a disk with the coefficients commutes with a
change of rings.** For a ring homomorphism `f : R →+* S` and an `R`-linear map `g : M ⟶ f^* N`,
the change of coefficients `Hₘ(Dᵐ, ∂Dᵐ; M) ⟶ f^* Hₘ(Dᵐ, ∂Dᵐ; N)` along `g`, followed by the
restriction of scalars of the identification `Hₘ(Dᵐ, ∂Dᵐ; N) ≅ N`, is the identification
`Hₘ(Dᵐ, ∂Dᵐ; M) ≅ M` followed by `g`, in every dimension `m`, zero included. -/
@[reassoc]
theorem singularHomologyDiskBoundaryPairIso_hom_restrictScalars_naturality (m : ℕ) :
    SSetPair.restrictScalarsHomologyMap f g (TopPair.toSSetPair.obj (diskBoundaryPair.{w} m)) m ≫
        (ModuleCat.restrictScalars f).map (singularHomologyDiskBoundaryPairIso N m).hom =
      (singularHomologyDiskBoundaryPairIso M m).hom ≫ g := by
  refine SSetPair.restrictScalarsHomologyMap_comp_map_eq_of_naturality f g
    (e' := (singularHomologyDiskBoundaryPairIso ((ModuleCat.restrictScalars f).obj N) m).hom) ?_ ?_
  · rw [← TopPair.singularHomologyMapCoefficientsIso_def]
    exact singularHomologyDiskBoundaryPairIso_hom_functor_naturality _ N m
  · rw [← TopPair.singularHomologyCoefficientMap_def]
    exact singularHomologyDiskBoundaryPairIso_hom_coefficient_naturality g m

end RestrictScalars

end TauCeti

end
