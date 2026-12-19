/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Sphere
public import SymplecticGeometry.AlgebraicTopology.Singular.ReducedMapCoefficients
import SymplecticGeometry.AlgebraicTopology.Singular.MayerVietoris.MapCoefficients

/-!
# The generators of the homology of spheres along an exact functor of coefficients

Let `F : C ⥤ D` be an additive functor between abelian categories with coproducts that preserves
coproducts and homology, and let `R : C`. The library's
`CategoryTheory.Functor.reducedSingularHomologyFunctorCompIso` identifies `F (H̃ₙ(X; R))` with
`H̃ₙ(X; F R)`. Tau Ceti identifies the reduced homology of a sphere in its dimension with the
coefficient object. This file shows that the two identifications agree: on `F (H̃ₙ(S; R))`, the
comparison followed by the identification of the sphere with coefficients `F R` is `F` applied to
the identification with coefficients `R`. So `F` carries the generator of `H̃ₙ(S; R)` to the
generator of `H̃ₙ(S; F R)`.

The proofs check each step of the identification against the comparison, and follow those of
Tau Ceti's `TauCeti.reducedSingularHomologySphereZeroIso_inv_coefficient_naturality`,
`TauCeti.reducedSingularHomologySphereZeroIso_hom_coefficient_naturality`,
`TauCeti.reducedSingularHomologySphereSuccIso_hom_coefficient_naturality`,
`TauCeti.reducedSingularHomologySphereIso_hom_coefficient_naturality` and
`TauCeti.reducedSingularHomologyTopCatSphereIso_hom_coefficient_naturality`, which compare the
identifications for two coefficient objects of one category. In degree zero the class of a point
is preserved
(`CategoryTheory.Functor.map_singularHomology₀Section_comp_singularHomologyFunctorObjCompIso_hom`);
in positive degree the reduced Mayer–Vietoris connecting morphism is
(`TopCat.reducedMayerVietorisδ_functor_naturality`), and the maps induced by continuous maps are
by naturality of the comparison in the space.

## Main results

* `TauCeti.reducedSingularHomologySphereZeroIso_hom_functor_naturality`: the zero-sphere.
* `TauCeti.reducedSingularHomologySphereSuccIso_hom_functor_naturality`: the suspension
  isomorphism.
* `TauCeti.reducedSingularHomologySphereIso_hom_functor_naturality`: the generator selected by an
  orthonormal basis.
* `TauCeti.reducedSingularHomologyTopCatSphereIso_hom_functor_naturality`: the standard generator
  of the homology of `TopCat.sphere n`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2, the homology of
  spheres and homology with coefficients.
-/

public section

open CategoryTheory Limits Metric Module AlgebraicTopology

universe w v v' u u'

namespace TauCeti

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [HasCoproducts.{w} C] [HasCoproducts.{w} D] (F : C ⥤ D) [F.Additive]
  [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] [F.PreservesHomology] (R : C)

section Normed

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `F` applied to the inverse of the identification of the reduced homology of the zero-sphere
`{p, -p}` with `R`, followed by the comparison `F (H̃₀(S; R)) ≅ H̃₀(S; F R)`, is the inverse of the
identification with `F R`: both pick out the class `[-p] - [p]` with coefficients `F R`. -/
@[reassoc]
lemma reducedSingularHomologySphereZeroIso_inv_functor_naturality
    (h : finrank ℝ E = 1) (p : sphere (0 : E) 1) :
    F.map (reducedSingularHomologySphereZeroIso R h p).inv ≫
        (F.reducedSingularHomologyFunctorCompIso R 0).hom.app (TopCat.of (sphere (0 : E) 1)) =
      (reducedSingularHomologySphereZeroIso (F.obj R) h p).inv := by
  rw [← cancel_mono ((reducedSingularHomologyι (F.obj R) 0).app (TopCat.of (sphere (0 : E) 1))),
    Category.assoc, Functor.reducedSingularHomologyFunctorCompIso_hom_app_ι, ← F.map_comp_assoc,
    reducedSingularHomologySphereZeroIso_inv_ι, reducedSingularHomologySphereZeroIso_inv_ι,
    F.map_sub, Preadditive.sub_comp,
    Functor.map_singularHomology₀Section_comp_singularHomologyFunctorObjCompIso_hom,
    Functor.map_singularHomology₀Section_comp_singularHomologyFunctorObjCompIso_hom]

/-- **The identification of the reduced homology of the zero-sphere with the coefficients commutes
with an exact functor of coefficients**: the comparison `F (H̃₀(S; R)) ≅ H̃₀(S; F R)` followed by
the identification with `F R` is `F` applied to the identification with `R`. -/
@[reassoc]
lemma reducedSingularHomologySphereZeroIso_hom_functor_naturality (h : finrank ℝ E = 1)
    (p : sphere (0 : E) 1) :
    (F.reducedSingularHomologyFunctorCompIso R 0).hom.app (TopCat.of (sphere (0 : E) 1)) ≫
        (reducedSingularHomologySphereZeroIso (F.obj R) h p).hom =
      F.map (reducedSingularHomologySphereZeroIso R h p).hom := by
  rw [← cancel_epi (F.map (reducedSingularHomologySphereZeroIso R h p).inv),
    reducedSingularHomologySphereZeroIso_inv_functor_naturality_assoc, Iso.inv_hom_id,
    ← F.map_comp, Iso.inv_hom_id, F.map_id]

end Normed

section InnerProduct

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The suspension isomorphism `H̃ₖ₊₁(S) ≅ H̃ₖ(S ∩ pᗮ)` commutes with an exact functor of
coefficients**: it carries the comparison `F (H̃ₖ₊₁(S; R)) ≅ H̃ₖ₊₁(S; F R)` to the comparison
`F (H̃ₖ(S ∩ pᗮ; R)) ≅ H̃ₖ(S ∩ pᗮ; F R)`. -/
@[reassoc]
lemma reducedSingularHomologySphereSuccIso_hom_functor_naturality (p : sphere (0 : E) 1)
    (k : ℕ) :
    (F.reducedSingularHomologyFunctorCompIso R (k + 1)).hom.app (TopCat.of (sphere (0 : E) 1)) ≫
        (reducedSingularHomologySphereSuccIso (F.obj R) p k).hom =
      F.map (reducedSingularHomologySphereSuccIso R p k).hom ≫
        (F.reducedSingularHomologyFunctorCompIso R k).hom.app
          (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) := by
  have : HasUniqueDiv E := .of_isTorsionFree ℝ E
  have hδ := TopCat.reducedMayerVietorisδ_functor_naturality F R
    (X := TopCat.of (sphere (0 : E) 1)) isOpen_compl_singleton isOpen_compl_singleton
    (compl_singleton_union_compl_singleton_neg one_ne_zero p) k
  have hm := (F.reducedSingularHomologyFunctorCompIso R k).hom.naturality
    (TopCat.ofHom (equatorHomotopyEquiv p).toFun)
  rw [reducedSingularHomologySphereSuccIso_hom, reducedSingularHomologySphereSuccIso_hom,
    Functor.reducedSingularHomologyFunctorCompIso_hom_app_ι_assoc, F.map_comp, Category.assoc]
  -- The connecting morphism starts at the homology of the singular simplicial set, which is the
  -- target of the comparison of ordinary homology only up to unfolding, so the naturality squares
  -- of the connecting morphism and of the equator map are composed as terms.
  exact congrArg (_ ≫ ·)
    ((((congrArg (· ≫ _) (F.map_comp _ _)).trans (Category.assoc _ _ _)).trans
      ((congrArg (_ ≫ ·) hm).trans (((reassoc_of% hδ) _).trans (Category.assoc _ _ _)))).symm)

/-- **The generator of the homology of a sphere selected by an orthonormal basis commutes with an
exact functor of coefficients.** For an orthonormal basis `b` of `E`, indexed by `Fin (n + 1)`,
the comparison `F (H̃ₙ(S; R)) ≅ H̃ₙ(S; F R)` followed by the identification `H̃ₙ(S; F R) ≅ F R`
selected by `b` is `F` applied to the identification `H̃ₙ(S; R) ≅ R` selected by `b`. -/
@[reassoc]
theorem reducedSingularHomologySphereIso_hom_functor_naturality {n : ℕ}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ E) :
    (F.reducedSingularHomologyFunctorCompIso R n).hom.app (TopCat.of (sphere (0 : E) 1)) ≫
        (reducedSingularHomologySphereIso (F.obj R) b).hom =
      F.map (reducedSingularHomologySphereIso R b).hom := by
  induction n generalizing E with
  | zero =>
    rw [reducedSingularHomologySphereIso_zero, reducedSingularHomologySphereIso_zero]
    exact reducedSingularHomologySphereZeroIso_hom_functor_naturality F R _ _
  | succ n ih =>
    rw [reducedSingularHomologySphereIso_succ, reducedSingularHomologySphereIso_succ,
      Iso.trans_hom, Iso.trans_hom,
      reducedSingularHomologySphereSuccIso_hom_functor_naturality_assoc,
      ih, F.map_comp]

/-- **The standard generator of the homology of `TopCat.sphere n` commutes with an exact functor
of coefficients.** The comparison `F (H̃ₙ(Sⁿ; R)) ≅ H̃ₙ(Sⁿ; F R)` followed by the identification
`H̃ₙ(Sⁿ; F R) ≅ F R` of `TauCeti.reducedSingularHomologyTopCatSphereIso` is `F` applied to the
identification `H̃ₙ(Sⁿ; R) ≅ R`, in every dimension `n`, zero included. -/
@[reassoc]
theorem reducedSingularHomologyTopCatSphereIso_hom_functor_naturality (n : ℕ) :
    (F.reducedSingularHomologyFunctorCompIso R n).hom.app (TopCat.sphere.{w} n) ≫
        (reducedSingularHomologyTopCatSphereIso (F.obj R) n).hom =
      F.map (reducedSingularHomologyTopCatSphereIso R n).hom := by
  have h := (F.reducedSingularHomologyFunctorCompIso R n).hom.naturality
    (TopCat.ofHom (diskBoundaryHomeomorph (n + 1)).toHomotopyEquiv.toFun)
  rw [reducedSingularHomologyTopCatSphereIso_hom, reducedSingularHomologyTopCatSphereIso_hom]
  -- The boundary of the disk is `TopCat.sphere n` only up to unfolding, so the naturality square
  -- of the homeomorphism and the statement for the unit sphere are composed as terms.
  exact ((reassoc_of% h) _).symm.trans ((congrArg (_ ≫ ·)
    (reducedSingularHomologySphereIso_hom_functor_naturality F R _)).trans (F.map_comp _ _).symm)

end InnerProduct

end TauCeti

end
