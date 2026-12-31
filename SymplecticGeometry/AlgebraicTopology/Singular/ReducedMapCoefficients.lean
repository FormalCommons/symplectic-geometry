/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.MapCoefficients

/-!
# Reduced singular homology along an exact functor of coefficients

Let `F : C ⥤ D` be an additive functor that preserves coproducts and homology, and let `R : C`.
Tau Ceti's `CategoryTheory.Functor.singularHomologyFunctorObjCompIso` identifies `F (Hₙ(X; R))`
with `Hₙ(X; F R)`, naturally in the space `X`. This file shows that the identification is
compatible with the augmentation in degree zero and deduces the same identification for reduced
singular homology. The degree-zero statements are those of
`SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.MapCoefficients` for the singular
simplicial set. The component at a space of Tau Ceti's chain-level comparison
`CategoryTheory.Functor.singularChainComplexFunctorObjCompMapIso` is Mathlib's comparison at its
singular simplicial set; this file states that as
`CategoryTheory.Functor.singularChainComplexFunctorObjCompMapIso_hom_app`, and deduces that the
component of `singularHomologyFunctorObjCompIso` is `SSet.homologyMapCoefficientsIso` at the
singular simplicial set
(`singularHomologyFunctorObjCompIso_hom_app_eq_homologyMapCoefficientsIso_hom`).

## Main declarations

* `CategoryTheory.Functor.map_singularHomology₀Section_comp_singularHomologyFunctorObjCompIso_hom`:
  the identification sends `F` applied to the class of a point to the class of that point.
* `CategoryTheory.Functor.singularHomologyFunctorObjCompIso_hom_app_singularHomology₀ε`:
  the identification in degree zero followed by the augmentation for `F R` is `F` applied to the
  augmentation for `R`.
* `CategoryTheory.Functor.reducedSingularHomologyFunctorCompIso`: `F (H̃ₙ(X; R)) ≅ H̃ₙ(X; F R)`,
  naturally in `X`. In degree zero it is the comparison of `F` applied to the kernel of the
  augmentation with the kernel of `F` applied to it, followed by the map of kernels induced by
  the identification of zeroth homology; in positive degree it is
  `singularHomologyFunctorObjCompIso` through `TauCeti.reducedSingularHomologySuccIso`.
* `CategoryTheory.Functor.reducedSingularHomologyFunctorCompIso_hom_app_ι`: the identification
  commutes with the inclusions `TauCeti.reducedSingularHomologyι` of reduced into ordinary
  homology.
* `TauCeti.reducedSingularHomologySuccIso_inv_coefficient_naturality`: for a morphism of
  coefficients inside one category, the identification of ordinary with reduced homology in
  positive degree commutes with the coefficient maps.

The degree-zero map is built as Tau Ceti's `TauCeti.reducedSingularHomologyCoefficientMap` builds
the map induced by a morphism of coefficients inside one category, and the proof of its
compatibility with `TauCeti.reducedSingularHomologyι` and of its naturality follow those of
`TauCeti.reducedSingularHomologyCoefficientMap_app_comp_ι` and
`TauCeti.reducedSingularHomologyCoefficientMap`. The compatibility with the augmentation plays the
part of `TopCat.singularHomology₀ε_coefficient_naturality`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti

universe w v v' u u'

namespace CategoryTheory.Functor

section Chains

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  (F : C ⥤ D) [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] (R : C)

/-- The component of `F (C(X; R)) ≅ C(X; F R)` at a space `X` is Mathlib's simplicial comparison
at the singular simplicial set of `X`. -/
lemma singularChainComplexFunctorObjCompMapIso_hom_app (X : TopCat.{w}) :
    (singularChainComplexFunctorObjCompMapIso F R).hom.app X =
      (SSet.chainComplexFunctorObjCompMapIso F R).hom.app (TopCat.toSSet.obj X) :=
  (Iso.inv_eq_inv ((singularChainComplexFunctorObjCompMapIso F R).app X)
    ((SSet.chainComplexFunctorObjCompMapIso F R).app (TopCat.toSSet.obj X))).1
    (singularChainComplexFunctorObjCompMapIso_inv_app F R X)

end Chains

section Augmentation

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  (F : C ⥤ D) [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] (R : C)
  [CategoryWithHomology C] [CategoryWithHomology D] [F.PreservesHomology]

/-- The component at a space `X` of `F (Hₙ(X; R)) ≅ Hₙ(X; F R)` is the simplicial identification
`SSet.homologyMapCoefficientsIso` at the singular simplicial set of `X`. -/
lemma singularHomologyFunctorObjCompIso_hom_app_eq_homologyMapCoefficientsIso_hom (n : ℕ)
    (X : TopCat.{w}) :
    (singularHomologyFunctorObjCompIso F R n).hom.app X =
      (SSet.homologyMapCoefficientsIso F R (TopCat.toSSet.obj X) n).hom := by
  rw [singularHomologyFunctorObjCompIso_hom_app, singularChainComplexFunctorObjCompMapIso_hom_app,
    SSet.homologyMapCoefficientsIso_hom]
  -- Mathlib defines the singular chain complex of `X` as the chain complex of its singular
  -- simplicial set, so the two sides are the same composite on objects that agree by definition.
  rfl

/-- The identification `F (H₀(X; R)) ≅ H₀(X; F R)` sends `F` applied to the class of a point `x`
to the class of `x` with coefficients in `F R`. -/
@[reassoc (attr := simp)]
lemma map_singularHomology₀Section_comp_singularHomologyFunctorObjCompIso_hom {X : TopCat.{w}}
    (x : X) :
    F.map (singularHomology₀Section R x) ≫ (singularHomologyFunctorObjCompIso F R 0).hom.app X =
      singularHomology₀Section (F.obj R) x := by
  rw [singularHomologyFunctorObjCompIso_hom_app_eq_homologyMapCoefficientsIso_hom,
    singularHomology₀Section_def, singularHomology₀Section_def]
  -- Mathlib defines singular homology as the homology of the singular simplicial set, so the goal
  -- is the simplicial statement for `TopCat.toSSet.obj X`.
  exact SSet.map_ιHomology₀_comp_homologyMapCoefficientsIso_hom F R _

/-- **The augmentation commutes with an exact functor of coefficients**: the identification
`F (H₀(X; R)) ≅ H₀(X; F R)` followed by the augmentation for `F R` is `F` applied to the
augmentation for `R`. -/
@[reassoc (attr := simp)]
lemma singularHomologyFunctorObjCompIso_hom_app_singularHomology₀ε (X : TopCat.{w}) :
    (singularHomologyFunctorObjCompIso F R 0).hom.app X ≫ X.singularHomology₀ε (F.obj R) =
      F.map (X.singularHomology₀ε R) := by
  rw [singularHomologyFunctorObjCompIso_hom_app_eq_homologyMapCoefficientsIso_hom,
    TopCat.singularHomology₀ε, TopCat.singularHomology₀ε]
  -- Mathlib defines singular homology as the homology of the singular simplicial set, so the goal
  -- is the simplicial statement for `TopCat.toSSet.obj X`.
  exact SSet.homologyMapCoefficientsIso_hom_homology₀ε F R

end Augmentation

section Reduced

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  [CategoryWithHomology C] [CategoryWithHomology D] [HasKernels C] [HasKernels D]
  (F : C ⥤ D) [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] (R : C)
  [F.PreservesHomology]

/-- In degree zero, `F (H̃₀(X; R)) ≅ H̃₀(X; F R)`: `F` applied to the kernel of the augmentation
is the kernel of `F` applied to it, which the identification of zeroth homology carries to the
kernel of the augmentation for `F R`. -/
private def reducedSingularHomologyFunctorCompIsoZeroApp (X : TopCat.{w}) :
    F.obj ((reducedSingularHomologyFunctor R 0).obj X) ≅
      (reducedSingularHomologyFunctor (F.obj R) 0).obj X :=
  have := PreservesHomology.preservesKernel F (X.singularHomology₀ε R)
  F.mapIso (eqToIso (reducedSingularHomologyFunctor_zero_obj R X)) ≪≫
    PreservesKernel.iso F (X.singularHomology₀ε R) ≪≫
    kernel.mapIso _ _ ((singularHomologyFunctorObjCompIso F R 0).app X) (Iso.refl _)
      (by simp) ≪≫
    eqToIso (reducedSingularHomologyFunctor_zero_obj (F.obj R) X).symm

@[reassoc]
private lemma reducedSingularHomologyFunctorCompIsoZeroApp_hom_comp_ι (X : TopCat.{w}) :
    (reducedSingularHomologyFunctorCompIsoZeroApp F R X).hom ≫
        (reducedSingularHomologyι (F.obj R) 0).app X =
      F.map ((reducedSingularHomologyι R 0).app X) ≫
        (singularHomologyFunctorObjCompIso F R 0).hom.app X := by
  have := PreservesHomology.preservesKernel F (X.singularHomology₀ε R)
  simp [reducedSingularHomologyFunctorCompIsoZeroApp, PreservesKernel.iso_hom]

/-- **Reduced singular homology commutes with an exact coproduct-preserving functor of
coefficients**: for an additive functor `F : C ⥤ D` of preadditive categories with
homology and kernels, preserving coproducts and homology, `F (H̃ₙ(X; R)) ≅ H̃ₙ(X; F R)`,
naturally in the space. It is compatible with the inclusions into ordinary singular homology and
the identification `singularHomologyFunctorObjCompIso`
(`reducedSingularHomologyFunctorCompIso_hom_app_ι`). -/
def reducedSingularHomologyFunctorCompIso (n : ℕ) :
    reducedSingularHomologyFunctor R n ⋙ F ≅ reducedSingularHomologyFunctor (F.obj R) n :=
  match n with
  | 0 => NatIso.ofComponents (reducedSingularHomologyFunctorCompIsoZeroApp F R) fun {X Y} f ↦ by
      rw [← cancel_mono ((reducedSingularHomologyι (F.obj R) 0).app Y), Category.assoc,
        Category.assoc, reducedSingularHomologyFunctorCompIsoZeroApp_hom_comp_ι,
        (reducedSingularHomologyι (F.obj R) 0).naturality,
        reducedSingularHomologyFunctorCompIsoZeroApp_hom_comp_ι_assoc, Functor.comp_map,
        ← F.map_comp_assoc, (reducedSingularHomologyι R 0).naturality, F.map_comp,
        Category.assoc]
      exact congrArg (F.map ((reducedSingularHomologyι R 0).app X) ≫ ·)
        ((singularHomologyFunctorObjCompIso F R 0).hom.naturality f)
  | n + 1 => isoWhiskerRight (reducedSingularHomologySuccIso R n) F ≪≫
      singularHomologyFunctorObjCompIso F R (n + 1) ≪≫
      (reducedSingularHomologySuccIso (F.obj R) n).symm

/-- In degree zero, the identification `F (H̃₀(X; R)) ≅ H̃₀(X; F R)` is the comparison of `F`
applied to the kernel of the augmentation with the kernel of `F` applied to it, followed by the
map of kernels induced by `F (H₀(X; R)) ≅ H₀(X; F R)`. -/
lemma reducedSingularHomologyFunctorCompIso_zero_hom_app (X : TopCat.{w}) :
    (reducedSingularHomologyFunctorCompIso F R 0).hom.app X =
      F.map (eqToHom (reducedSingularHomologyFunctor_zero_obj R X)) ≫
        kernelComparison (X.singularHomology₀ε R) F ≫
        kernel.map _ _ ((singularHomologyFunctorObjCompIso F R 0).hom.app X) (𝟙 (F.obj R))
          (by simp) ≫
        eqToHom (reducedSingularHomologyFunctor_zero_obj (F.obj R) X).symm := by
  have := PreservesHomology.preservesKernel F (X.singularHomology₀ε R)
  simp [reducedSingularHomologyFunctorCompIso, reducedSingularHomologyFunctorCompIsoZeroApp,
    PreservesKernel.iso_hom]

/-- In positive degree, the identification `F (H̃ₙ₊₁(X; R)) ≅ H̃ₙ₊₁(X; F R)` is
`F (Hₙ₊₁(X; R)) ≅ Hₙ₊₁(X; F R)` through the identifications of reduced with ordinary homology. -/
lemma reducedSingularHomologyFunctorCompIso_succ_hom_app (n : ℕ) (X : TopCat.{w}) :
    (reducedSingularHomologyFunctorCompIso F R (n + 1)).hom.app X =
      F.map ((reducedSingularHomologySuccIso R n).hom.app X) ≫
        (singularHomologyFunctorObjCompIso F R (n + 1)).hom.app X ≫
        (reducedSingularHomologySuccIso (F.obj R) n).inv.app X :=
  (rfl)

/-- The identification `F (H̃ₙ(X; R)) ≅ H̃ₙ(X; F R)` followed by the inclusion of reduced into
ordinary homology for `F R` is `F` applied to the inclusion for `R` followed by the identification
`F (Hₙ(X; R)) ≅ Hₙ(X; F R)`. -/
@[reassoc (attr := simp)]
lemma reducedSingularHomologyFunctorCompIso_hom_app_ι (n : ℕ) (X : TopCat.{w}) :
    (reducedSingularHomologyFunctorCompIso F R n).hom.app X ≫
        (reducedSingularHomologyι (F.obj R) n).app X =
      F.map ((reducedSingularHomologyι R n).app X) ≫
        (singularHomologyFunctorObjCompIso F R n).hom.app X := by
  cases n with
  | zero => exact reducedSingularHomologyFunctorCompIsoZeroApp_hom_comp_ι F R X
  | succ n =>
    rw [reducedSingularHomologyFunctorCompIso_succ_hom_app, Category.assoc, Category.assoc,
      ← reducedSingularHomologySuccIso_hom, Iso.inv_hom_id_app, Category.comp_id,
      reducedSingularHomologySuccIso_hom]

/-- The inverse form of `reducedSingularHomologyFunctorCompIso_hom_app_ι`: the inverse of
`F (H̃ₙ(X; R)) ≅ H̃ₙ(X; F R)` followed by `F` applied to the inclusion for `R` is the inclusion for
`F R` followed by the inverse of `F (Hₙ(X; R)) ≅ Hₙ(X; F R)`. -/
@[reassoc (attr := simp)]
lemma reducedSingularHomologyFunctorCompIso_inv_app_map_ι (n : ℕ) (X : TopCat.{w}) :
    (reducedSingularHomologyFunctorCompIso F R n).inv.app X ≫
        F.map ((reducedSingularHomologyι R n).app X) =
      (reducedSingularHomologyι (F.obj R) n).app X ≫
        (singularHomologyFunctorObjCompIso F R n).inv.app X := by
  rw [← cancel_epi ((reducedSingularHomologyFunctorCompIso F R n).hom.app X),
    Iso.hom_inv_id_app_assoc, reducedSingularHomologyFunctorCompIso_hom_app_ι_assoc,
    Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

end Reduced

end CategoryTheory.Functor

namespace TauCeti

section Coefficient

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R R' : C}

/-- The identification `Hₙ₊₁(X; R) ≅ H̃ₙ₊₁(X; R)` of ordinary with reduced homology in positive
degree is natural in the coefficients: for `φ : R ⟶ R'`, its inverse followed by the coefficient
map of reduced homology is the coefficient map of ordinary homology followed by its inverse. -/
@[reassoc]
lemma reducedSingularHomologySuccIso_inv_coefficient_naturality (φ : R ⟶ R') (n : ℕ)
    (X : TopCat.{w}) :
    (reducedSingularHomologySuccIso R n).inv.app X ≫
        (reducedSingularHomologyCoefficientMap φ (n + 1)).app X =
      ((singularHomologyFunctor C (n + 1)).map φ).app X ≫
        (reducedSingularHomologySuccIso R' n).inv.app X := by
  rw [← cancel_mono ((reducedSingularHomologySuccIso R' n).hom.app X), Category.assoc,
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id, reducedSingularHomologySuccIso_hom,
    reducedSingularHomologyCoefficientMap_app_comp_ι, ← reducedSingularHomologySuccIso_hom,
    Iso.inv_hom_id_app_assoc]

end Coefficient

end TauCeti

end
