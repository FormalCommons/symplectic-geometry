/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Compose.Basic

/-!
# Removing a twist by the unit commutes with pullback

Let `A` be a closed monoidal concrete category and `f : X ⟶ Y` a continuous map. For an
isomorphism `e : L ≅ 𝟙_ A`, the twist `Hom(L, -) = ihom L` of a sheaf with values in `A` can be
removed through `CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e`. This file shows that this
identification commutes with moving the twist past the pullback `f^*`: with the comparison
morphism `TopCat.Sheaf.pullbackSheafComposeComparison`, and with the inverse of the isomorphism
`TopCat.Sheaf.pullbackSheafComposeIso`, both from
`SymplecticGeometry.Topology.Sheaves.Compose.Basic`.
The swap of two twists past a pullback is in
`SymplecticGeometry.Topology.Sheaves.Pullback.Ihom.Swap`.

## Main declarations

In the namespace `TopCat.Sheaf`:

* `pullbackSheafComposeComparison_app_comp_sheafComposeIhomIsoOfIsoUnit_hom_app`: the comparison
  for the twist `Hom(L, -)`, followed by removing the twist at `f^* F`, is the pullback of removing
  the twist at `F`;
* `pullbackSheafComposeIso_inv_app_comp_map_sheafComposeIhomIsoOfIsoUnit_hom_app`: its form for
  the inverse of `pullbackSheafComposeIso`;
* `sheafCompose_map_comp_pullbackSheafComposeIso_inv_app_comp_map_of_eq`: hence a morphism
  `Hom(L, F') ⟶ f^* G` made of the twist of a morphism `a : F' ⟶ f^* F` and the pullback of a
  morphism `Hom(L, F) ⟶ G` that removes the twist and then applies `R`, removes the twist and then
  applies `a` and `f^* R`.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe u v

namespace TopCat.Sheaf

section PullbackIhomIsoUnit

open MonoidalCategory

variable {A : Type v} [Category.{u} A] [MonoidalCategory A] [MonoidalClosed A]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {X Y : TopCat.{u}} (f : X ⟶ Y) {L : A} (e : L ≅ 𝟙_ A)
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom L)]
  [(Opens.grothendieckTopology Y).HasSheafCompose (ihom L)]

/-- The comparison morphism `f^* Hom(L, F) ⟶ Hom(L, f^* F)` followed by the identification
`CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e` of `Hom(L, f^* F)` with `f^* F`, for
`e : L ≅ 𝟙_ A`, is the pullback of that identification at `F`. -/
@[reassoc]
theorem pullbackSheafComposeComparison_app_comp_sheafComposeIhomIsoOfIsoUnit_hom_app
    (F : Y.Sheaf A) :
    (pullbackSheafComposeComparison (ihom L) f).app F ≫
        (CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e).hom.app ((pullback A f).obj F) =
      (pullback A f).map ((CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e).hom.app F) := by
  refine pullback_hom_ext' (NatTrans.ext (funext fun ⟨U⟩ ↦ ?_))
  simp [← pullbackPushforwardUnit_naturality_app,
    pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app_assoc]

/-- The form of `pullbackSheafComposeComparison_app_comp_sheafComposeIhomIsoOfIsoUnit_hom_app`
for the inverse `Hom(L, f^* F) ≅ f^* Hom(L, F)` of `pullbackSheafComposeIso`: followed by the
pullback of `CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e` at `F`, it is that
identification at `f^* F`. -/
@[reassoc]
theorem pullbackSheafComposeIso_inv_app_comp_map_sheafComposeIhomIsoOfIsoUnit_hom_app
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L)]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (ihom L)] (F : Y.Sheaf A) :
    (pullbackSheafComposeIso (ihom L) f).inv.app F ≫
        (pullback A f).map ((CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e).hom.app F) =
      (CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e).hom.app ((pullback A f).obj F) := by
  rw [← cancel_epi ((pullbackSheafComposeIso (ihom L) f).hom.app F), Iso.hom_inv_id_app_assoc,
    pullbackSheafComposeIso_hom,
    pullbackSheafComposeComparison_app_comp_sheafComposeIhomIsoOfIsoUnit_hom_app]

/-- Let `N : Hom(L, F) ⟶ G` be a morphism of sheaves on `Y` that is the identification
`CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e` of `Hom(L, F)` with `F`, for
`e : L ≅ 𝟙_ A`, followed by `R : F ⟶ G`. For a morphism `a : F' ⟶ f^* F` of sheaves on `X`, the
twist of `a`, then the inverse `Hom(L, f^* F) ≅ f^* Hom(L, F)` of `pullbackSheafComposeIso`, then
`f^* N`, is that identification at `F'`, followed by `a` and `f^* R`. -/
@[reassoc]
theorem sheafCompose_map_comp_pullbackSheafComposeIso_inv_app_comp_map_of_eq
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L)]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (ihom L)] {F G : Y.Sheaf A}
    {F' : X.Sheaf A} (a : F' ⟶ (pullback A f).obj F)
    {N : (sheafCompose (Opens.grothendieckTopology Y) (ihom L)).obj F ⟶ G} {R : F ⟶ G}
    (h : N = (CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e).hom.app F ≫ R) :
    (sheafCompose (Opens.grothendieckTopology X) (ihom L)).map a ≫
        (pullbackSheafComposeIso (ihom L) f).inv.app F ≫ (pullback A f).map N =
      (CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e).hom.app F' ≫ a ≫
        (pullback A f).map R := by
  rw [h, Functor.map_comp,
    pullbackSheafComposeIso_inv_app_comp_map_sheafComposeIhomIsoOfIsoUnit_hom_app_assoc]
  simp [NatTrans.naturality_assoc]

end PullbackIhomIsoUnit

end TopCat.Sheaf

end
