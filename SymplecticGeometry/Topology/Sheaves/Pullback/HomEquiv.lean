/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Compose.Basic
public import SymplecticGeometry.Topology.Sheaves.Pullback.Comp

/-!
# Adjoint transposes along a composite map and past a functor

Two computations of adjoint transposes for the adjunctions
`TopCat.Sheaf.pullbackPushforwardAdjunction` between the sheaf pullback `f^*` and the
pushforward `f_*` along a continuous map `f`.

* `TopCat.Sheaf.pullbackPushforwardAdjunction_homEquiv_homEquiv`: for `f : X ⟶ Y` and
  `g : Y ⟶ Z`, transposing a morphism `φ : f^* g^* F ⟶ H` first along `f` and then along `g`
  gives the transpose along `f ≫ g` of `φ`, read through the identification
  `(f ≫ g)^* F ≅ f^* g^* F` of Tau Ceti's `TopCat.Sheaf.pullbackCompIsoOfEq` and the
  identification `(f ≫ g)_* ≅ g_* f_*` of `TopCat.Sheaf.pushforwardComp`. It follows from the
  factorization `TopCat.Sheaf.pullbackPushforwardAdjunction_comp_unit_app` of the unit for
  `f ≫ g`. `TopCat.Sheaf.pullbackPushforwardAdjunction_homEquiv_homEquiv_of_eq` is the same for a
  map `h` with `f ≫ g = h`, through `TopCat.Sheaf.pushforwardCompIsoOfEq`.
* `TopCat.Sheaf.pullbackPushforwardAdjunction_homEquiv_eqToHom_comp`: for equal maps `f = g`,
  the transpose along `f` of a morphism out of `g^* F`, read through the equality
  `f^* F = g^* F`, is its transpose along `g` followed by `TopCat.Sheaf.pushforwardEq`.
* `TopCat.Sheaf.homEquiv_symm_sheafCompose_map_comp_pushforwardSheafComposeIso_hom`: for a
  functor `G` and a morphism `a : F ⟶ f_* F'`, the transpose `f^* (G ∘ F) ⟶ G ∘ F'` of
  `G ∘ a` followed by the identification `G ∘ f_* F' ≅ f_* (G ∘ F')` of
  `TopCat.Sheaf.pushforwardSheafComposeIso` is the comparison `f^* (G ∘ F) ≅ G ∘ f^* F` of
  `TopCat.Sheaf.pullbackSheafComposeIso`, followed by `G` applied to the transpose of `a`. Since
  that comparison is the mate of the identification, this is Mathlib's
  `CategoryTheory.unit_mateEquiv_symm`.
-/

public section

open CategoryTheory TopologicalSpace Opposite Limits

universe u v w

namespace TopCat.Sheaf

section Comp

variable {A : Type u} [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{v} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {X Y Z : TopCat.{v}}

/-- For `f : X ⟶ Y` and `g : Y ⟶ Z`, the adjoint transpose along `g` of the adjoint transpose
along `f` of a morphism `φ : f^* g^* F ⟶ H` is the transpose along `f ≫ g` of the identification
`(f ≫ g)^* F ≅ f^* g^* F` (`TopCat.Sheaf.pullbackCompIsoOfEq`) followed by `φ`, followed by the
identification `(f ≫ g)_* H ≅ g_* f_* H` (`TopCat.Sheaf.pushforwardComp`). -/
theorem pullbackPushforwardAdjunction_homEquiv_homEquiv (f : X ⟶ Y) (g : Y ⟶ Z)
    {F : Z.Sheaf A} {H : X.Sheaf A} (φ : (pullback A f).obj ((pullback A g).obj F) ⟶ H) :
    (pullbackPushforwardAdjunction A g).homEquiv _ _
        ((pullbackPushforwardAdjunction A f).homEquiv _ _ φ) =
      (pullbackPushforwardAdjunction A (f ≫ g)).homEquiv _ _
          ((pullbackCompIsoOfEq A (f := f) (g := g) rfl).inv.app F ≫ φ) ≫
        (pushforwardComp A f g).hom.app H := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    pullbackPushforwardAdjunction_comp_unit_app]
  simp only [Category.assoc]
  erw [← (pushforwardComp A f g).inv.naturality_assoc]
  rw [Iso.inv_hom_id_app, Category.comp_id]
  simp only [Functor.comp_map, ← Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]

/-- For `f : X ⟶ Y`, `g : Y ⟶ Z` and `h : X ⟶ Z` with `f ≫ g = h`, the adjoint transpose along
`g` of the adjoint transpose along `f` of a morphism `φ : f^* g^* F ⟶ H` is the transpose along
`h` of the identification `h^* F ≅ f^* g^* F` (`TopCat.Sheaf.pullbackCompIsoOfEq`) followed by
`φ`, followed by the identification `h_* H ≅ g_* f_* H` (`TopCat.Sheaf.pushforwardCompIsoOfEq`).
For `h = f ≫ g` this is `TopCat.Sheaf.pullbackPushforwardAdjunction_homEquiv_homEquiv`; the
equality `f ≫ g = h` lets `h` be written in another form than `f ≫ g`. -/
theorem pullbackPushforwardAdjunction_homEquiv_homEquiv_of_eq {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (w : f ≫ g = h) {F : Z.Sheaf A} {H : X.Sheaf A}
    (φ : (pullback A f).obj ((pullback A g).obj F) ⟶ H) :
    (pullbackPushforwardAdjunction A g).homEquiv _ _
        ((pullbackPushforwardAdjunction A f).homEquiv _ _ φ) =
      (pullbackPushforwardAdjunction A h).homEquiv _ _
          ((pullbackCompIsoOfEq A w).inv.app F ≫ φ) ≫
        (pushforwardCompIsoOfEq A w).inv.app H := by
  subst w
  rw [pullbackPushforwardAdjunction_homEquiv_homEquiv, pushforwardComp_hom_app,
    pushforwardCompIsoOfEq_inv_app]

/-- For equal maps `f = g : X ⟶ Y`, the adjoint transpose along `f` of a morphism
`φ : g^* F ⟶ H`, read on `f^* F` through the equality `f^* F = g^* F`, is the transpose of `φ`
along `g` followed by the identification `g_* H ≅ f_* H` (`TopCat.Sheaf.pushforwardEq`). -/
theorem pullbackPushforwardAdjunction_homEquiv_eqToHom_comp {f g : X ⟶ Y} (e : f = g)
    {F : Y.Sheaf A} {H : X.Sheaf A} (φ : (pullback A g).obj F ⟶ H) :
    (pullbackPushforwardAdjunction A f).homEquiv _ _
        (eqToHom (congrArg (fun f ↦ (pullback A f).obj F) e) ≫ φ) =
      (pullbackPushforwardAdjunction A g).homEquiv _ _ φ ≫ (pushforwardEq A e).inv.app H := by
  subst e
  simp [pushforwardEq_inv_app]

end Comp

section Compose

variable {A : Type v} {B : Type w} [Category.{u} A] [Category.{u} B]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {FB : B → B → Type*} {CB : B → Type u} [∀ X Y, FunLike (FB X Y) (CB X) (CB Y)]
  [ConcreteCategory.{u} B FB] [HasColimits B] [HasLimits B]
  [PreservesLimits (CategoryTheory.forget B)] [PreservesFilteredColimits (CategoryTheory.forget B)]
  [(CategoryTheory.forget B).ReflectsIsomorphisms]
  (G : A ⥤ B) {X Y : TopCat.{u}} (f : X ⟶ Y)
  [(Opens.grothendieckTopology X).HasSheafCompose G]
  [(Opens.grothendieckTopology Y).HasSheafCompose G]

/-- The adjoint transpose along `f` of the comparison `f^* (G ∘ F) ⟶ G ∘ f^* F` followed by `G`
applied to a morphism `ψ : f^* F ⟶ F'` is `G` applied to the transpose `F ⟶ f_* F'` of `ψ`,
followed by the identification `G ∘ f_* F' ≅ f_* (G ∘ F')`. -/
theorem homEquiv_pullbackSheafComposeComparison_app_comp_sheafCompose_map {F : Y.Sheaf A}
    {F' : X.Sheaf A} (ψ : (pullback A f).obj F ⟶ F') :
    (pullbackPushforwardAdjunction B f).homEquiv _ _
        ((pullbackSheafComposeComparison G f).app F ≫ (sheafCompose _ G).map ψ) =
      (sheafCompose _ G).map ((pullbackPushforwardAdjunction A f).homEquiv _ _ ψ) ≫
        (pushforwardSheafComposeIso G f F').hom := by
  have hu := unit_mateEquiv_symm (pullbackPushforwardAdjunction A f)
    (pullbackPushforwardAdjunction B f)
    ((Opens.map f).sheafPushforwardContinuousCompSheafComposeIso G _ _).hom F
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    pullbackSheafComposeComparison_def]
  erw [← hu]
  rw [Functor.map_comp, Category.assoc, Category.assoc, pushforwardSheafComposeIso_hom]
  congr 1
  exact (((Opens.map f).sheafPushforwardContinuousCompSheafComposeIso G
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).hom.naturality ψ).symm

/-- For a morphism `a : F ⟶ f_* F'`, the adjoint transpose `f^* (G ∘ F) ⟶ G ∘ F'` along `f` of
`G` applied to `a`, followed by the identification `G ∘ f_* F' ≅ f_* (G ∘ F')`
(`pushforwardSheafComposeIso`), is the isomorphism `f^* (G ∘ F) ≅ G ∘ f^* F` of
`pullbackSheafComposeIso`, followed by `G` applied to the transpose `f^* F ⟶ F'` of `a`. -/
theorem homEquiv_symm_sheafCompose_map_comp_pushforwardSheafComposeIso_hom
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G] {F : Y.Sheaf A} {F' : X.Sheaf A}
    (a : F ⟶ (pushforward A f).obj F') :
    ((pullbackPushforwardAdjunction B f).homEquiv _ _).symm
        ((sheafCompose _ G).map a ≫ (pushforwardSheafComposeIso G f F').hom) =
      (pullbackSheafComposeIso G f).hom.app F ≫
        (sheafCompose _ G).map (((pullbackPushforwardAdjunction A f).homEquiv _ _).symm a) := by
  rw [Equiv.symm_apply_eq, pullbackSheafComposeIso_hom,
    homEquiv_pullbackSheafComposeComparison_app_comp_sheafCompose_map, Equiv.apply_symm_apply]

end Compose

end TopCat.Sheaf

end
