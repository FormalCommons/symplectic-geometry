/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import SymplecticGeometry.CategoryTheory.Sites.Whiskering.Basic
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom
import TauCeti.CategoryTheory.Monoidal.Closed.Preadditive

/-!
# Twists of sheaves of modules by a module isomorphic to the ring

For a commutative ring `R` and a sheaf `F` of `R`-modules on a site, this file reads on sections
the isomorphisms of `SymplecticGeometry.CategoryTheory.Sites.Whiskering.Basic` that remove a twist
`Hom(L, -)` by a module `L` isomorphic to `R`, and shows that precomposition takes integer
multiples of a morphism of modules to the same multiples.

## Main declarations

* `CategoryTheory.Sheaf.sheafCompose_map_pre_zsmul_app`: precomposition of `Hom(L', F)` with
  `n • u`, for `u : L ⟶ L'` and an integer `n`, is `n` times precomposition with `u`, by
  Tau Ceti's `CategoryTheory.MonoidalClosed.pre_app_smul` on sections.
* `CategoryTheory.Sheaf.sheafComposeIhomUnitIso_hom_app_hom_app_apply`: the identification of
  `Hom(R, F)` with `F` sends a section `φ : R ⟶ F(U)` to `φ 1`.
* `CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit_hom_app_hom_app_apply`: for `e : L ≅ R`, the
  identification of `Hom(L, F)` with `F` evaluates a section at `e⁻¹ 1`. Changing `e⁻¹` to its
  negative changes the identification to its negative
  (`CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit_hom_app_of_inv_eq_neg`).
* `CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso_hom_app_comp_sheafComposeIhomIsoOfIsoUnit`:
  swapping two twists and then removing the inner one, by a module isomorphic to `R`, removes it
  directly; `sheafComposeIhomCompIhomIso_hom_app_comp_sheafComposeIhomIsoOfIsoUnit_hom_app` is
  the same with the exchange the other way.
-/

public section

universe v u w

namespace CategoryTheory.Sheaf

open MonoidalCategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

variable {R : Type w} [CommRing R]

/-- For a sheaf of `R`-modules, the identification of `Hom(R, F)` with `F` maps a section
`φ : R ⟶ F(U)` to `φ 1`. -/
theorem sheafComposeIhomUnitIso_hom_app_hom_app_apply (F : Sheaf J (ModuleCat.{w} R)) (U : Cᵒᵖ)
    (φ : ((sheafCompose J (ihom (𝟙_ (ModuleCat.{w} R)))).obj F).obj.obj U) :
    (sheafComposeIhomUnitIso.hom.app F).hom.app U φ =
      (φ : ModuleCat.of R R ⟶ F.obj.obj U).hom 1 := by
  rw [sheafComposeIhomUnitIso_hom_app_hom_app]
  exact ModuleCat.unitNatIso_inv_app_hom_apply _ φ

/-- For a sheaf of `R`-modules and an isomorphism `e : L ≅ R`, the identification
`(sheafComposeIhomIsoOfIsoUnit e).app F` of `Hom(L, F)` with `F` maps a section `φ : L ⟶ F(U)` to
`φ (e⁻¹ 1)`. -/
theorem sheafComposeIhomIsoOfIsoUnit_hom_app_hom_app_apply {L : ModuleCat.{w} R}
    (e : L ≅ 𝟙_ (ModuleCat.{w} R)) (F : Sheaf J (ModuleCat.{w} R)) (U : Cᵒᵖ)
    (φ : ((sheafCompose J (ihom L)).obj F).obj.obj U) :
    ((sheafComposeIhomIsoOfIsoUnit e).hom.app F).hom.app U φ =
      (φ : L ⟶ F.obj.obj U).hom (e.inv.hom (1 : R)) := by
  rw [sheafComposeIhomIsoOfIsoUnit_hom_app_hom_app, ConcreteCategory.comp_apply]
  exact ModuleCat.pre_app_hom_apply e.inv _ φ 1

/-- For sheaves of `R`-modules, precomposition with an integer multiple `n • u` of a morphism
`u : L ⟶ L'` of modules is `n` times precomposition with `u`. -/
theorem sheafCompose_map_pre_zsmul_app {L L' : ModuleCat.{w} R} (n : ℤ) (u : L ⟶ L')
    (F : Sheaf J (ModuleCat.{w} R)) :
    (sheafCompose_map J (MonoidalClosed.pre (n • u))).app F =
      n • (sheafCompose_map J (MonoidalClosed.pre u)).app F := by
  refine (sheafToPresheaf J _).map_injective ?_
  rw [Functor.map_zsmul]
  refine NatTrans.ext (funext fun U ↦ ?_)
  rw [NatTrans.app_zsmul, ← Int.cast_smul_eq_zsmul R n u]
  exact (MonoidalClosed.pre_app_smul (n : R) u _).trans (Int.cast_smul_eq_zsmul R n _)

/-- For sheaves of `R`-modules and two isomorphisms `e e' : L ≅ R` with `e'⁻¹ = -e⁻¹`, the
identification of `Hom(L, F)` with `F` given by `e'` is minus the one given by `e`. -/
theorem sheafComposeIhomIsoOfIsoUnit_hom_app_of_inv_eq_neg {L : ModuleCat.{w} R}
    {e e' : L ≅ 𝟙_ (ModuleCat.{w} R)} (h : e'.inv = -e.inv)
    (F : Sheaf J (ModuleCat.{w} R)) :
    (sheafComposeIhomIsoOfIsoUnit e').hom.app F = -(sheafComposeIhomIsoOfIsoUnit e).hom.app F := by
  refine eq_neg_of_add_eq_zero_left (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ?_)))
  refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
  rw [Sheaf.Hom.add_app, ModuleCat.hom_add, LinearMap.add_apply,
    sheafComposeIhomIsoOfIsoUnit_hom_app_hom_app_apply,
    sheafComposeIhomIsoOfIsoUnit_hom_app_hom_app_apply, h, ModuleCat.hom_neg, LinearMap.neg_apply,
    map_neg, neg_add_cancel]
  simp

/-- For sheaves of `R`-modules and two isomorphisms `e e' : L ≅ R` with `e'⁻¹ = -e⁻¹`, the inverse
of the identification of `Hom(L, F)` with `F` given by `e'` is minus the one given by `e`. -/
theorem sheafComposeIhomIsoOfIsoUnit_inv_app_of_inv_eq_neg {L : ModuleCat.{w} R}
    {e e' : L ≅ 𝟙_ (ModuleCat.{w} R)} (h : e'.inv = -e.inv)
    (F : Sheaf J (ModuleCat.{w} R)) :
    (sheafComposeIhomIsoOfIsoUnit e').inv.app F = -(sheafComposeIhomIsoOfIsoUnit e).inv.app F := by
  refine ((Iso.hom_comp_eq_id ((sheafComposeIhomIsoOfIsoUnit e').app F)).1 ?_).symm
  rw [Iso.app_hom, sheafComposeIhomIsoOfIsoUnit_hom_app_of_inv_eq_neg h,
    Preadditive.neg_comp_neg, Iso.hom_inv_id_app]

/-- For sheaves of `R`-modules, an `R`-module `L` and an isomorphism `e : L' ≅ R`, the exchange
`sheafComposeIhomCompIhomIso L L' : Hom(L', Hom(L, F)) ≅ Hom(L, Hom(L', F))` followed by
`Hom(L, -)` of the identification `(sheafComposeIhomIsoOfIsoUnit e).app F : Hom(L', F) ≅ F` is the
identification `sheafComposeIhomIsoOfIsoUnit e` at `Hom(L, F)`: on sections, both evaluate a map
`L' ⟶ Hom(L, F(U))` at `e⁻¹ 1`. -/
@[reassoc]
theorem sheafComposeIhomCompIhomIso_hom_app_comp_sheafComposeIhomIsoOfIsoUnit
    (L : ModuleCat.{w} R) {L' : ModuleCat.{w} R} (e : L' ≅ 𝟙_ (ModuleCat.{w} R))
    (F : Sheaf J (ModuleCat.{w} R)) :
    (sheafComposeIhomCompIhomIso L L').hom.app F ≫
        (sheafCompose J (ihom L)).map ((sheafComposeIhomIsoOfIsoUnit e).hom.app F) =
      (sheafComposeIhomIsoOfIsoUnit e).hom.app ((sheafCompose J (ihom L)).obj F) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ?_))
  refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ModuleCat.hom_comp,
    LinearMap.comp_apply, sheafComposeIhomIsoOfIsoUnit_hom_app_hom_app_apply, sheafCompose_map_hom,
    Functor.whiskerRight_app, ModuleCat.ihom_map_hom_apply,
    sheafComposeIhomIsoOfIsoUnit_hom_app_hom_app_apply, sheafComposeIhomCompIhomIso_hom_app_hom_app]
  exact ModuleCat.ihomCompIhomIso_hom_app_hom_apply_hom_apply φ a _

/-- The exchange of `sheafComposeIhomCompIhomIso_hom_app_comp_sheafComposeIhomIsoOfIsoUnit` read
the other way: for sheaves of `R`-modules, an `R`-module `L` and an isomorphism `e : L' ≅ R`, the
exchange `sheafComposeIhomCompIhomIso L' L : Hom(L, Hom(L', F)) ≅ Hom(L', Hom(L, F))` followed by
the identification `sheafComposeIhomIsoOfIsoUnit e` at `Hom(L, F)` is `Hom(L, -)` of that
identification at `F`: on sections, both send a map `φ : L ⟶ Hom(L', F(U))` to
`a ↦ φ a (e⁻¹ 1)`. -/
@[reassoc]
theorem sheafComposeIhomCompIhomIso_hom_app_comp_sheafComposeIhomIsoOfIsoUnit_hom_app
    (L : ModuleCat.{w} R) {L' : ModuleCat.{w} R} (e : L' ≅ 𝟙_ (ModuleCat.{w} R))
    (F : Sheaf J (ModuleCat.{w} R)) :
    (sheafComposeIhomCompIhomIso L' L).hom.app F ≫
        (sheafComposeIhomIsoOfIsoUnit e).hom.app ((sheafCompose J (ihom L)).obj F) =
      (sheafCompose J (ihom L)).map ((sheafComposeIhomIsoOfIsoUnit e).hom.app F) := by
  rw [← sheafComposeIhomCompIhomIso_inv, ← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom,
    sheafComposeIhomCompIhomIso_hom_app_comp_sheafComposeIhomIsoOfIsoUnit]

end CategoryTheory.Sheaf

end
