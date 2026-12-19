/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Coefficients

/-!
# The Čech coefficient comparison under composition and natural transformations

For an additive functor `F : A ⥤ B`, Tau Ceti's `TauCeti.CategoryTheory.cechComplexFunctorMap`
compares `F` applied termwise to the Čech complex `Č(U, P)` of a presheaf `P` with the Čech
complex `Č(U, P ⋙ F)`. This file shows how this comparison behaves as a function of `F`:

* `TauCeti.CategoryTheory.cechComplexFunctorMap_comp_app_f`: the comparison for a composite
  `F ⋙ G` is `G` applied to the comparison for `F`, followed by the comparison for `G` at the
  presheaf `P ⋙ F`;
* `TauCeti.CategoryTheory.cechComplexFunctorMap_app_f_naturality`: the comparison is natural in
  `F`: for a natural transformation `τ : F ⟶ F'`, it commutes with `τ` on the terms of `Č(U, P)`
  and with the Čech map of the whiskered transformation `P ⋙ F ⟶ P ⋙ F'`.

Together they relate the comparisons for `F ⋙ G` and for a functor `H` given with a natural
transformation `F ⋙ G ⟶ H`, such as extension from `ℕ` to `ℤ` followed by evaluation in degree
`0`, against evaluation in degree `0`
(`TauCeti.CategoryTheory.cechComplexFunctorMap_app_f_comp_map_whiskerLeft`). The first two are
checked on the factors of the products, through
`TauCeti.CategoryTheory.cechComplexFunctorMap_app_f_π` and `CategoryTheory.Limits.Pi.hom_ext`.

On the factors of the products, the inverse of the coefficient isomorphism
`TauCeti.CategoryTheory.cechComplexFunctorMapIso`, followed by `F` applied to a projection, is
the projection (`TauCeti.CategoryTheory.cechComplexFunctorMapIso_inv_app_f_comp_map_π`).
-/

public section

open CategoryTheory Limits Opposite

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {A : Type u₁} [Category.{v₁} A] [Preadditive A] [HasProducts.{w} A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasProducts.{w} B]
  {D : Type u₃} [Category.{v₃} D] [Preadditive D] [HasProducts.{w} D]
  {ι : Type w} (U : ι → C)

/-- The Čech coefficient comparison for a composite `F ⋙ G` is `G` applied to the comparison
for `F`, followed by the comparison for `G` at the presheaf `P ⋙ F`. -/
@[reassoc]
theorem cechComplexFunctorMap_comp_app_f (F : A ⥤ B) (G : B ⥤ D) [F.Additive] [G.Additive]
    (P : Cᵒᵖ ⥤ A) (n : ℕ) :
    ((cechComplexFunctorMap U (F ⋙ G)).app P).f n =
      G.map (((cechComplexFunctorMap U F).app P).f n) ≫
        ((cechComplexFunctorMap U G).app (P ⋙ F)).f n := by
  refine (cancel_mono (cechXIso U (P ⋙ F ⋙ G) n).hom).1 (Pi.hom_ext _ _ fun a ↦ ?_)
  simp only [Category.assoc, cechXIso_hom_π]
  exact (cechComplexFunctorMap_app_f_π U (F ⋙ G) P n a).trans <|
    (congrArg G.map (cechComplexFunctorMap_app_f_π U F P n a)).symm.trans <|
      (G.map_comp _ _).trans (_ ≫= (cechComplexFunctorMap_app_f_π U G (P ⋙ F) n a).symm)

/-- The Čech coefficient comparison is natural in the functor: for a natural transformation
`τ : F ⟶ F'`, applying `τ` to a term of `Č(U, P)` and then the comparison for `F'` is the
comparison for `F` followed by the Čech map of `P ⋙ F ⟶ P ⋙ F'`. -/
@[reassoc]
theorem cechComplexFunctorMap_app_f_naturality {F F' : A ⥤ B} [F.Additive] [F'.Additive]
    (τ : F ⟶ F') (P : Cᵒᵖ ⥤ A) (n : ℕ) :
    τ.app (((cechComplexFunctor U).obj P).X n) ≫ ((cechComplexFunctorMap U F').app P).f n =
      ((cechComplexFunctorMap U F).app P).f n ≫
        ((cechComplexFunctor U).map (Functor.whiskerLeft P τ)).f n := by
  refine (cancel_mono (cechXIso U (P ⋙ F') n).hom).1 (Pi.hom_ext _ _ fun a ↦ ?_)
  simp only [Category.assoc, cechXIso_hom_π]
  exact (_ ≫= cechComplexFunctorMap_app_f_π U F' P n a).trans <| (τ.naturality _).symm.trans <|
    (cechComplexFunctorMap_app_f_π U F P n a =≫ _).symm.trans <|
      (Category.assoc _ _ _).trans (_ ≫= (cechComplexFunctor_map_f_π U (P ⋙ F)
        (Functor.whiskerLeft P τ) n a).symm)

/-- The Čech coefficient comparisons for `F ⋙ G` and for `H`, given a natural transformation
`τ : F ⋙ G ⟶ H`: `G` applied to the comparison for `F`, then the comparison for `G` at `P ⋙ F`,
then the Čech map of `P ⋙ F ⋙ G ⟶ P ⋙ H`, is `τ` on the terms of `Č(U, P)` followed by the
comparison for `H`. -/
@[reassoc]
theorem cechComplexFunctorMap_app_f_comp_map_whiskerLeft (F : A ⥤ B) (G : B ⥤ D) (H : A ⥤ D)
    [F.Additive] [G.Additive] [H.Additive] (τ : F ⋙ G ⟶ H) (P : Cᵒᵖ ⥤ A) (n : ℕ) :
    G.map (((cechComplexFunctorMap U F).app P).f n) ≫
        ((cechComplexFunctorMap U G).app (P ⋙ F)).f n ≫
        ((cechComplexFunctor U).map (Functor.whiskerLeft P τ)).f n =
      τ.app (((cechComplexFunctor U).obj P).X n) ≫ ((cechComplexFunctorMap U H).app P).f n := by
  rw [← cechComplexFunctorMap_comp_app_f_assoc, cechComplexFunctorMap_app_f_naturality]

/-- The inverse of the Čech coefficient isomorphism on the factors: the inverse comparison from
`Č(U, P ⋙ F)` to `F` applied to `Č(U, P)`, followed by `F` applied to the projection to the
factor of a tuple `a`, is the projection of `Č(U, P ⋙ F)` to that factor. -/
@[reassoc]
theorem cechComplexFunctorMapIso_inv_app_f_comp_map_π (F : A ⥤ B) [F.Additive]
    [∀ n : ℕ, PreservesLimitsOfShape (Discrete (Fin (n + 1) → ι)) F] (P : Cᵒᵖ ⥤ A) (n : ℕ)
    (a : Fin (n + 1) → ι) :
    ((cechComplexFunctorMapIso U F).inv.app P).f n ≫
        F.map (Pi.π (fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) a) =
      Pi.π _ a := by
  have h : ((cechComplexFunctorMapIso U F).inv.app P).f n ≫
      ((cechComplexFunctorMap U F).app P).f n = 𝟙 _ := by
    rw [← cechComplexFunctorMapIso_hom, ← HomologicalComplex.comp_f, ← NatTrans.comp_app,
      Iso.inv_hom_id, NatTrans.id_app, HomologicalComplex.id_f]
  -- the projections of the Čech terms agree with `Pi.π` only up to unfolding, so the steps are
  -- composed as terms
  exact (_ ≫= (cechComplexFunctorMap_app_f_π U F P n a).symm).trans
    ((Category.assoc _ _ _).symm.trans ((h =≫ _).trans (Category.id_comp _)))

end TauCeti.CategoryTheory

end
