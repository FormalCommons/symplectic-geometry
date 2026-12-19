/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Bifunctor

/-!
# The bicomplex of a bifunctor as the image of a complex

Let `F : C₁ ⥤ C₂ ⥤ D` be a bifunctor and `M` a homological complex in `C₂`. The functor
`CategoryTheory.Functor.mapHomologicalComplexFlipObj F c₂ M : C₁ ⥤ HomologicalComplex D c₂`
sends `X` to the complex `F(X, M)`, obtained by applying `F.obj X` to `M` degreewise. Applying
it degreewise to a complex `K` in `C₁` gives the bicomplex `F(K, M)` of Mathlib's
`Functor.mapBifunctorHomologicalComplex`. The two bicomplexes agree up to unfolding of the
definitions, and `CategoryTheory.Functor.mapBifunctorHomologicalComplexObjObjIso` is the
isomorphism between them whose components are identities, natural in `K`
(`CategoryTheory.Functor.mapBifunctorHomologicalComplexObjObjIso_hom_naturality`).

This lets constructions about the image of a complex by an additive functor, such as Mathlib's
`CochainComplex.mappingCone.mapHomologicalComplexIso`, be used for the bicomplex of a bifunctor,
and so for `HomologicalComplex.mapBifunctor`, its total complex.
-/

public section

open CategoryTheory Category Limits

namespace CategoryTheory.Functor

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]

section

variable [HasZeroMorphisms C₂] [HasZeroMorphisms D] (F : C₁ ⥤ C₂ ⥤ D)
  [∀ X₁, (F.obj X₁).PreservesZeroMorphisms] {I₂ : Type*} (c₂ : ComplexShape I₂)
  (M : HomologicalComplex C₂ c₂)

/-- For a bifunctor `F : C₁ ⥤ C₂ ⥤ D` and a complex `M` in `C₂`, the functor `X ↦ F(X, M)` from
`C₁` to complexes in `D`, which applies `F.obj X` to `M` degreewise. -/
@[expose, simps]
def mapHomologicalComplexFlipObj : C₁ ⥤ HomologicalComplex D c₂ where
  obj X := ((F.obj X).mapHomologicalComplex c₂).obj M
  map f := (NatTrans.mapHomologicalComplex (F.map f) c₂).app M

end

variable [Preadditive C₁] [Preadditive C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive]
  [∀ X₁, (F.obj X₁).Additive] {I₁ I₂ : Type*} (c₁ : ComplexShape I₁) (c₂ : ComplexShape I₂)
  (M : HomologicalComplex C₂ c₂)

instance : (F.mapHomologicalComplexFlipObj c₂ M).Additive where
  map_add {X Y f g} := by
    ext i
    simp only [mapHomologicalComplexFlipObj_map, NatTrans.mapHomologicalComplex_app_f, F.map_add,
      NatTrans.app_add]
    -- the two sums differ only in how the objects of the summands are written
    (rfl)

/-- The bicomplex `F(K, M)` is the image of `K` by the functor `X ↦ F(X, M)` to complexes. The
components of this isomorphism are identities. -/
def mapBifunctorHomologicalComplexObjObjIso (K : HomologicalComplex C₁ c₁) :
    ((F.mapBifunctorHomologicalComplex c₁ c₂).obj K).obj M ≅
      ((F.mapHomologicalComplexFlipObj c₂ M).mapHomologicalComplex c₁).obj K :=
  -- the two bicomplexes have the same objects and differentials, up to unfolding of
  -- `mapHomologicalComplexFlipObj` and `Functor.mapHomologicalComplex`
  HomologicalComplex.Hom.isoOfComponents
    (fun p ↦ HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _)
      (fun _ _ _ ↦ (id_comp _).trans (comp_id _).symm))
    (fun _ _ _ ↦ by ext; exact (id_comp _).trans (comp_id _).symm)

@[simp]
lemma mapBifunctorHomologicalComplexObjObjIso_hom_f_f (K : HomologicalComplex C₁ c₁)
    (p : I₁) (q : I₂) :
    ((F.mapBifunctorHomologicalComplexObjObjIso c₁ c₂ M K).hom.f p).f q = 𝟙 _ :=
  (rfl)

@[simp]
lemma mapBifunctorHomologicalComplexObjObjIso_inv_f_f (K : HomologicalComplex C₁ c₁)
    (p : I₁) (q : I₂) :
    ((F.mapBifunctorHomologicalComplexObjObjIso c₁ c₂ M K).inv.f p).f q = 𝟙 _ :=
  (rfl)

/-- The isomorphism `mapBifunctorHomologicalComplexObjObjIso` is natural in the complex `K`. -/
@[reassoc]
lemma mapBifunctorHomologicalComplexObjObjIso_hom_naturality {K L : HomologicalComplex C₁ c₁}
    (φ : K ⟶ L) :
    ((F.mapBifunctorHomologicalComplex c₁ c₂).map φ).app M ≫
        (F.mapBifunctorHomologicalComplexObjObjIso c₁ c₂ M L).hom =
      (F.mapBifunctorHomologicalComplexObjObjIso c₁ c₂ M K).hom ≫
        ((F.mapHomologicalComplexFlipObj c₂ M).mapHomologicalComplex c₁).map φ := by
  ext
  simp only [HomologicalComplex.comp_f, mapBifunctorHomologicalComplexObjObjIso_hom_f_f]
  -- the two sides are `F(φ, M)` in a degree, written in the two ways
  exact (comp_id _).trans (id_comp _).symm

end CategoryTheory.Functor

namespace HomologicalComplex

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Preadditive C₁] [Preadditive C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive]
  [∀ X₁, (F.obj X₁).Additive] {I₁ I₂ J : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  (M : HomologicalComplex C₂ c₂) (c : ComplexShape J) [TotalComplexShape c₁ c₂ c]
  (K : HomologicalComplex C₁ c₁) [HasMapBifunctor K M F c]

instance : HomologicalComplex₂.HasTotal
    (((F.mapHomologicalComplexFlipObj c₂ M).mapHomologicalComplex c₁).obj K) c :=
  HomologicalComplex₂.hasTotal_of_iso (F.mapBifunctorHomologicalComplexObjObjIso c₁ c₂ M K) c

variable [DecidableEq J]

/-- Through `mapBifunctorHomologicalComplexObjObjIso`, the inclusion of a summand of the total
complex of the image of `K` by `X ↦ F(X, M)` is the inclusion `ιMapBifunctor` of the same
summand of `mapBifunctor K M F c`. -/
@[reassoc]
lemma ιTotal_total_map_mapBifunctorHomologicalComplexObjObjIso_inv_f (i₁ : I₁) (i₂ : I₂) (j : J)
    (h : ComplexShape.π c₁ c₂ c (i₁, i₂) = j) :
    HomologicalComplex₂.ιTotal
        (((F.mapHomologicalComplexFlipObj c₂ M).mapHomologicalComplex c₁).obj K) c i₁ i₂ j h ≫
        (HomologicalComplex₂.total.map (F.mapBifunctorHomologicalComplexObjObjIso c₁ c₂ M K).inv
          c).f j =
      ιMapBifunctor K M F c i₁ i₂ j h := by
  rw [HomologicalComplex₂.ιTotal_map, Functor.mapBifunctorHomologicalComplexObjObjIso_inv_f_f]
  -- the identity is that of the summand `F(K^{i₁}, M^{i₂})`
  exact id_comp _

end HomologicalComplex

end
