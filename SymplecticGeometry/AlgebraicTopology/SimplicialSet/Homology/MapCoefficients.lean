/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Zero
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import SymplecticGeometry.Algebra.Homology.Additive
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Pairing

/-!
# Simplicial homology along a functor of coefficients

Let `F : C ⥤ D` be an additive functor that preserves coproducts and homology, and let `R : C`.
For a simplicial set `X`, `F` applied to the homology of `X` with coefficients in `R` is the
homology of `X` with coefficients in `F R` (`SSet.homologyMapCoefficientsIso`), naturally in `X`
(`SSet.homologyMapCoefficientsIso_hom_naturality`, and
`SSet.homologyMapCoefficientsIso_inv_naturality` for its inverse): first commute `F` with the
homology of the chain complex
(`CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso`), then apply Mathlib's
identification of chain complexes `SSet.chainComplexFunctorObjCompMapIso`. This is the simplicial
counterpart of Tau Ceti's `CategoryTheory.Functor.singularHomologyFunctorObjCompIso`, and is built
in the same way; it is stated on each simplicial set, as Tau Ceti's `SSet.homologyExtendScalarsIso`
is, so that it composes with maps into and out of `X.homology R n`.

In degree zero this identification sends `F` applied to the class of a vertex to the class of that
vertex (`SSet.map_ιHomology₀_comp_homologyMapCoefficientsIso_hom`), and so carries the
augmentation for `F R` to `F` applied to the augmentation for `R`
(`SSet.homologyMapCoefficientsIso_hom_homology₀ε`).

Mathlib's identification `F (C(X; R)) ≅ C(X; F R)` is natural in the functor `F`: a natural
transformation `τ : F ⟶ G` corresponds to the chain map induced by the coefficient morphism
`τ R` (`SSet.app_chainComplex_comp_chainComplexFunctorObjCompMapIso_hom_app`). For the identity
functor both identifications are the canonical ones
(`SSet.chainComplexFunctorObjCompMapIso_id_hom_app`, `SSet.homologyMapCoefficientsIso_id_hom`,
and their inverse forms).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial

namespace SSet

universe w v v' u u'

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  [CategoryWithHomology C] [CategoryWithHomology D]
  (F : C ⥤ D) [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F]
  [F.PreservesHomology] (R : C) (X : SSet.{w})

/-- **Simplicial homology commutes with an exact coproduct-preserving functor of coefficients**:
for an additive functor `F : C ⥤ D` preserving coproducts and homology,
`F (Hₙ(X; R)) ≅ Hₙ(X; F R)`. It is the comparison of `F` applied to the homology of `C(X; R)`
with the homology of `F (C(X; R))`, followed by the map induced by `F (C(X; R)) ≅ C(X; F R)`.
It is natural in `X` (`SSet.homologyMapCoefficientsIso_hom_naturality`). -/
def homologyMapCoefficientsIso (n : ℕ) :
    F.obj (X.homology R n) ≅ X.homology (F.obj R) n :=
  ((F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).app (X.chainComplex R)).symm ≪≫
    HomologicalComplex.homologyMapIso ((chainComplexFunctorObjCompMapIso F R).app X) n

lemma homologyMapCoefficientsIso_hom (n : ℕ) :
    (homologyMapCoefficientsIso F R X n).hom =
      (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.app (X.chainComplex R) ≫
        HomologicalComplex.homologyMap ((chainComplexFunctorObjCompMapIso F R).hom.app X) n :=
  (rfl)

lemma homologyMapCoefficientsIso_inv (n : ℕ) :
    (homologyMapCoefficientsIso F R X n).inv =
      HomologicalComplex.homologyMap ((chainComplexFunctorObjCompMapIso F R).inv.app X) n ≫
        (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).hom.app (X.chainComplex R) :=
  (rfl)

variable {X}

/-- The identification `F (Hₙ(X; R)) ≅ Hₙ(X; F R)` is natural in the simplicial set `X`. -/
@[reassoc]
lemma homologyMapCoefficientsIso_hom_naturality {Y : SSet.{w}} (f : X ⟶ Y) (n : ℕ) :
    F.map (SSet.homologyMap f R n) ≫ (homologyMapCoefficientsIso F R Y n).hom =
      (homologyMapCoefficientsIso F R X n).hom ≫ SSet.homologyMap f (F.obj R) n := by
  rw [homologyMapCoefficientsIso_hom, homologyMapCoefficientsIso_hom, Category.assoc,
    ← HomologicalComplex.homologyMap_comp, ← NatTrans.naturality,
    HomologicalComplex.homologyMap_comp]
  exact (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.naturality_assoc
    (chainComplexMap f R) _

/-- The inverse identification `Hₙ(X; F R) ≅ F (Hₙ(X; R))` is natural in the simplicial set
`X`. -/
@[reassoc]
lemma homologyMapCoefficientsIso_inv_naturality {Y : SSet.{w}} (f : X ⟶ Y) (n : ℕ) :
    SSet.homologyMap f (F.obj R) n ≫ (homologyMapCoefficientsIso F R Y n).inv =
      (homologyMapCoefficientsIso F R X n).inv ≫ F.map (SSet.homologyMap f R n) := by
  rw [Iso.comp_inv_eq, Category.assoc, homologyMapCoefficientsIso_hom_naturality,
    Iso.inv_hom_id_assoc]

open HomologicalComplex in
/-- The identification `F (H₀(X; R)) ≅ H₀(X; F R)` sends `F` applied to the class of a vertex `x`
to the class of `x`. -/
@[reassoc (attr := simp)]
lemma map_ιHomology₀_comp_homologyMapCoefficientsIso_hom (x : X _⦋0⦌) :
    F.map (ιHomology₀ R x) ≫ (homologyMapCoefficientsIso F R X 0).hom =
      ιHomology₀ (F.obj R) x := by
  rw [ιHomology₀_def, ιHomology₀_def, homologyMapCoefficientsIso_hom]
  refine ((liftCycles_map_comp_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app
    F _ _ 0 (by simp) (by simp)).symm =≫ _).trans ?_
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_app_assoc, homologyπ_naturality,
    liftCycles_comp_cyclesMap_assoc]
  simp only [Functor.mapHomologicalComplex_obj_X,
    map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f]

/-- The identification `F (H₀(X; R)) ≅ H₀(X; F R)`, followed by the augmentation for `F R`, is `F`
applied to the augmentation for `R`. -/
@[reassoc (attr := simp)]
lemma homologyMapCoefficientsIso_hom_homology₀ε :
    (homologyMapCoefficientsIso F R X 0).hom ≫ X.homology₀ε (F.obj R) =
      F.map (X.homology₀ε R) := by
  rw [← Iso.eq_inv_comp]
  ext x
  rw [ιHomology₀_homology₀ε, ← map_ιHomology₀_comp_homologyMapCoefficientsIso_hom_assoc,
    Iso.hom_inv_id_assoc, ← F.map_comp, ιHomology₀_homology₀ε, F.map_id]

section NatTrans

omit [CategoryWithHomology C] [CategoryWithHomology D] [F.PreservesHomology]

variable {F} {G : C ⥤ D} [G.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) G]
  (τ : F ⟶ G) (X)

/-- The identification `F (C(X; R)) ≅ C(X; F R)` is natural in the functor: for a natural
transformation `τ : F ⟶ G`, applying `τ` termwise and then identifying with `C(X; G R)` is the
same as identifying with `C(X; F R)` and then applying the chain map induced by the coefficient
morphism `τ R : F R ⟶ G R`. -/
@[reassoc]
lemma app_chainComplex_comp_chainComplexFunctorObjCompMapIso_hom_app :
    (NatTrans.mapHomologicalComplex τ _).app (X.chainComplex R) ≫
        (chainComplexFunctorObjCompMapIso G R).hom.app X =
      (chainComplexFunctorObjCompMapIso F R).hom.app X ≫
        ((chainComplexFunctor D).map (τ.app R)).app X := by
  rw [← cancel_epi ((chainComplexFunctorObjCompMapIso F R).inv.app X), Iso.inv_hom_id_app_assoc]
  ext n : 1
  refine X.chainComplex_hom_ext fun x ↦ ?_
  simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
    ιChainComplex_chainComplexFunctorObjCompMapIso_inv_app_f_assoc,
    ιChainComplex_chainComplexFunctor_map_app_f]
  rw [τ.naturality_assoc]
  simp

end NatTrans

section Id

variable (X)

omit [CategoryWithHomology C] in
/-- For the identity functor, the identification `𝟭 (C(X; R)) ≅ C(X; R)` is the canonical one,
`CategoryTheory.Functor.mapHomologicalComplexIdIso`. -/
lemma chainComplexFunctorObjCompMapIso_id_hom_app :
    (chainComplexFunctorObjCompMapIso (𝟭 C) R).hom.app X =
      (Functor.mapHomologicalComplexIdIso C _).hom.app (X.chainComplex R) := by
  ext n : 1
  refine X.chainComplex_hom_ext fun x ↦ ?_
  have := map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f (F := 𝟭 C) (X := X)
    (R := R) x
  simp only [Functor.id_map] at this
  simp [Functor.mapHomologicalComplexIdIso, this]

omit [CategoryWithHomology C] in
/-- For the identity functor, the inverse identification `C(X; R) ≅ 𝟭 (C(X; R))` is the canonical
one, `CategoryTheory.Functor.mapHomologicalComplexIdIso`. -/
lemma chainComplexFunctorObjCompMapIso_id_inv_app :
    (chainComplexFunctorObjCompMapIso (𝟭 C) R).inv.app X =
      (Functor.mapHomologicalComplexIdIso C _).inv.app (X.chainComplex R) := by
  rw [← Iso.app_inv, ← Iso.app_inv, Iso.inv_eq_inv, Iso.app_hom, Iso.app_hom,
    chainComplexFunctorObjCompMapIso_id_hom_app]

/-- For the identity functor, the identification `𝟭 (Hₙ(X; R)) ≅ Hₙ(X; R)` is the identity. -/
@[simp]
lemma homologyMapCoefficientsIso_id_hom (n : ℕ) :
    (homologyMapCoefficientsIso (𝟭 C) R X n).hom = 𝟙 _ := by
  rw [homologyMapCoefficientsIso_hom, chainComplexFunctorObjCompMapIso_id_hom_app,
    Functor.mapHomologicalComplexCompHomologyFunctorIso_id_inv_app,
    ← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id_app, HomologicalComplex.homologyMap_id]
  -- the two sides differ only by `Functor.id_obj` in the objects
  rfl

/-- For the identity functor, the inverse identification `Hₙ(X; R) ≅ 𝟭 (Hₙ(X; R))` is the
identity. -/
@[simp]
lemma homologyMapCoefficientsIso_id_inv (n : ℕ) :
    (homologyMapCoefficientsIso (𝟭 C) R X n).inv = 𝟙 _ :=
  Iso.inv_ext (by simp)

end Id

end SSet

end
