/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Whiskering
public import SymplecticGeometry.CategoryTheory.Monoidal.Closed.InternalCurrying
public import SymplecticGeometry.CategoryTheory.Monoidal.Closed.IsoUnit

/-!
# Composing a sheaf with a functor: whiskering, composites, and internal homs

For a natural transformation `η : G ⟶ G'`, the morphism of sheaves
`(sheafCompose_map J η).app F` is, on presheaves, `η` whiskered by `F`; Mathlib defines it so but
states no lemma for it, and this file gives one. An isomorphism `e : G ≅ G'` gives in the same way
an isomorphism of functors `sheafCompose J G ≅ sheafCompose J G'`. Composing with `G ⋙ G'` is
composing with `G` and then with `G'`, by an isomorphism that is the identity on presheaves.

For a closed monoidal category `A` and a sheaf `F` with values in `A`, composing `F` with the
internal hom functor `ihom (𝟙_ A)` gives `F` back, by Mathlib's natural isomorphism
`MonoidalClosed.unitNatIso : 𝟭 A ≅ ihom (𝟙_ A)`; so does composing it with `ihom L` for an object
`L` isomorphic to the unit, by `MonoidalClosed.unitNatIsoOfIsoUnit`. The forms on sections of
these isomorphisms for sheaves of modules are in
`SymplecticGeometry.CategoryTheory.Sites.Whiskering.ModuleCat`, so that this file does not depend
on the theory of modules.
Composing with the internal hom out of a tensor product `x ⊗ y` is composing with `ihom x` and
then with `ihom y`, by internal currying (`MonoidalClosed.ihomCurryNatIso`). For three objects,
the two ways of currying agree up to the associator of `A`.

## Main declarations

* `CategoryTheory.sheafCompose_map_app_hom`: the presheaf morphism underlying
  `(sheafCompose_map J η).app F` is `Functor.whiskerLeft F.obj η`.
* `CategoryTheory.GrothendieckTopology.HasSheafCompose.comp`: `G ⋙ G'` sends sheaves to sheaves
  when `G` and `G'` do.
* `CategoryTheory.sheafComposeMapIso`: the isomorphism `sheafCompose J G ≅ sheafCompose J G'`
  given by an isomorphism `G ≅ G'`.
* `CategoryTheory.sheafComposeIsoOfIsoId`: the isomorphism `sheafCompose J G ≅ 𝟭 (Sheaf J A)`
  given by an isomorphism `G ≅ 𝟭 A`; `sheafComposeIhomUnitIso` and `sheafComposeIhomIsoOfIsoUnit`
  are instances of it.
* `CategoryTheory.sheafComposeCompIso`: the isomorphism
  `sheafCompose J (G ⋙ G') ≅ sheafCompose J G ⋙ sheafCompose J G'`.
* `CategoryTheory.Sheaf.sheafComposeIhomUnitIso`: the isomorphism of functors
  `sheafCompose J (ihom (𝟙_ A)) ≅ 𝟭 (Sheaf J A)`.
* `CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit`: for `e : L ≅ 𝟙_ A`, the isomorphism of
  functors `sheafCompose J (ihom L) ≅ 𝟭 (Sheaf J A)`.
* `CategoryTheory.Sheaf.sheafComposeIhomTensorIso`: the isomorphism of functors
  `sheafCompose J (ihom (x ⊗ y)) ≅ sheafCompose J (ihom x) ⋙ sheafCompose J (ihom y)`, whose
  component at a sheaf `F` and an object `U` is `MonoidalClosed.ihomCurryIso x y (F.obj.obj U)`,
  whose two directions `MonoidalClosed.ihomCurry` and `MonoidalClosed.ihomUncurry` the simp lemmas
  `CategoryTheory.Sheaf.sheafComposeIhomTensorIso_hom_app_hom_app` and
  `CategoryTheory.Sheaf.sheafComposeIhomTensorIso_inv_app_hom_app` give.
* `CategoryTheory.Sheaf.sheafComposeIhomTensorIso_trans_isoWhiskerRight_trans_associator`:
  `sheafComposeIhomTensorIso` is coherent with the associator of `A`, for three objects, as
  internal currying is (`MonoidalClosed.ihomCurry_comp_ihom_map_ihomCurry`).
* `CategoryTheory.Sheaf.sheafCompose_map_pre_app_comp_sheafComposeIhomTensorIso_hom_app_eq`: for
  two ways of writing an object as a triple tensor product, by morphisms that agree up to the
  associator, precomposition followed by currying twice gives the same morphism of sheaves, as
  `MonoidalClosed.pre_app_comp_ihomCurry_comp_ihom_map_eq` says on sections.
* `CategoryTheory.Sheaf.sheafCompose_map_pre_app_comp_sheafComposeIhomTensorIso_hom_app_comp_eq`:
  precomposition followed by currying is natural in both factors of the tensor product.
* `CategoryTheory.Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom`: the twist along
  `MonoidalClosed.internalHom.mapIso e.op`, for an isomorphism `e`, is precomposition with `e`;
  so precomposition with an isomorphism is an isomorphism
  (`CategoryTheory.Sheaf.isIso_sheafCompose_map_pre`).
* `CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoTensor`: for `e : z ≅ x ⊗ y`, the isomorphism of
  functors `sheafCompose J (ihom z) ≅ sheafCompose J (ihom x) ⋙ sheafCompose J (ihom y)`,
  precomposition with `e.inv` followed by the currying `sheafComposeIhomTensorIso x y`.
* `CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso`: for a braided `A`, the isomorphism of
  functors `sheafCompose J (ihom x) ⋙ sheafCompose J (ihom y) ≅
  sheafCompose J (ihom y) ⋙ sheafCompose J (ihom x)` given by Tau Ceti's
  `MonoidalClosed.ihomCompIhomIso`. By
  `CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso_hom_app_eq`, it is uncurrying, precomposing
  with the braiding and currying again.
* `CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso_symm`: for a symmetric `A`, the exchanges
  `sheafComposeIhomCompIhomIso x y` and `sheafComposeIhomCompIhomIso y x` are inverse to each
  other.
* `Sheaf.sheafCompose_map_sheafCompose_map_pre_app_comp_sheafComposeIhomCompIhomIso_hom_app`,
  `Sheaf.sheafCompose_map_pre_app_comp_sheafComposeIhomCompIhomIso_hom_app`:
  `sheafComposeIhomCompIhomIso x y` is natural in `x` and in `y`, as the exchange of internal homs
  is on sections.
* `CategoryTheory.Sheaf.map_sheafComposeIhomTensorIso_hom_app_comp_sheafComposeIhomCompIhomIso`:
  exchanging the twist by `y` past the twist by `x₁ ⊗ x₂` is exchanging it past `x₂` and then,
  inside the twist by `x₂`, past `x₁`, through `sheafComposeIhomTensorIso x₁ x₂`;
  `Sheaf.map_sheafComposeIhomTensorIso_inv_app_comp_sheafComposeIhomCompIhomIso_hom_app`
  is the same with the uncurrying in place of the currying.
* `CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso_hom_app_comp_map_sheafComposeIhomTensorIso`:
  likewise, exchanging the twist by `x₁ ⊗ x₂` past the twist by `y`.
-/

public section

universe v u w

namespace CategoryTheory

/-- The morphism of sheaves `(sheafCompose_map J η).app F`, from `F` composed with `G` to `F`
composed with `G'`, is `η` whiskered by the presheaf of `F`. -/
@[simp]
theorem sheafCompose_map_app_hom {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {A B : Type*} [Category A] [Category B] {G G' : A ⥤ B} [J.HasSheafCompose G]
    [J.HasSheafCompose G'] (η : G ⟶ G') (F : Sheaf J A) :
    ((sheafCompose_map J η).app F).hom = Functor.whiskerLeft F.obj η :=
  (rfl)

section Comp

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {A B D : Type*} [Category A]
  [Category B] [Category D]

/-- If `G` and `G'` send sheaves to sheaves, so does `G ⋙ G'`. -/
instance GrothendieckTopology.HasSheafCompose.comp (G : A ⥤ B) (G' : B ⥤ D)
    [J.HasSheafCompose G] [J.HasSheafCompose G'] : J.HasSheafCompose (G ⋙ G') where
  isSheaf P hP := HasSheafCompose.isSheaf (F := G') (P ⋙ G) (HasSheafCompose.isSheaf P hP)

/-- An isomorphism of functors `e : G ≅ G'` gives an isomorphism
`sheafCompose J G ≅ sheafCompose J G'`, whose components are `e` whiskered by the presheaves. -/
def sheafComposeMapIso {G G' : A ⥤ B} [J.HasSheafCompose G] [J.HasSheafCompose G'] (e : G ≅ G') :
    sheafCompose J G ≅ sheafCompose J G' where
  hom := sheafCompose_map J e.hom
  inv := sheafCompose_map J e.inv
  hom_inv_id := by rw [← sheafCompose_comp, e.hom_inv_id, sheafCompose_id]
  inv_hom_id := by rw [← sheafCompose_comp, e.inv_hom_id, sheafCompose_id]

@[simp]
theorem sheafComposeMapIso_hom {G G' : A ⥤ B} [J.HasSheafCompose G] [J.HasSheafCompose G']
    (e : G ≅ G') : (sheafComposeMapIso J e).hom = sheafCompose_map J e.hom :=
  (rfl)

@[simp]
theorem sheafComposeMapIso_inv {G G' : A ⥤ B} [J.HasSheafCompose G] [J.HasSheafCompose G']
    (e : G ≅ G') : (sheafComposeMapIso J e).inv = sheafCompose_map J e.inv :=
  (rfl)

/-- An isomorphism `e : G ≅ 𝟭 A` gives an isomorphism `sheafCompose J G ≅ 𝟭 (Sheaf J A)`, whose
component at a sheaf `F` is, on presheaves, `e` whiskered by `F`. -/
def sheafComposeIsoOfIsoId {G : A ⥤ A} [J.HasSheafCompose G] (e : G ≅ 𝟭 A) :
    sheafCompose J G ≅ 𝟭 (Sheaf J A) :=
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ (Functor.isoWhiskerLeft F.obj e))
    (fun φ ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦
      e.hom.naturality (φ.hom.app U))))

@[simp]
theorem sheafComposeIsoOfIsoId_hom_app_hom_app {G : A ⥤ A} [J.HasSheafCompose G] (e : G ≅ 𝟭 A)
    (F : Sheaf J A) (U : Cᵒᵖ) :
    ((sheafComposeIsoOfIsoId J e).hom.app F).hom.app U = e.hom.app (F.obj.obj U) :=
  (rfl)

@[simp]
theorem sheafComposeIsoOfIsoId_inv_app_hom_app {G : A ⥤ A} [J.HasSheafCompose G] (e : G ≅ 𝟭 A)
    (F : Sheaf J A) (U : Cᵒᵖ) :
    ((sheafComposeIsoOfIsoId J e).inv.app F).hom.app U = e.inv.app (F.obj.obj U) :=
  (rfl)

variable (G : A ⥤ B) (G' : B ⥤ D) [J.HasSheafCompose G] [J.HasSheafCompose G']
  [J.HasSheafCompose (G ⋙ G')]

/-- Composing a sheaf with `G ⋙ G'` is composing it with `G` and then with `G'`. On underlying
presheaves this isomorphism is the identity. -/
def sheafComposeCompIso : sheafCompose J (G ⋙ G') ≅ sheafCompose J G ⋙ sheafCompose J G' :=
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ (Functor.associator F.obj G G').symm)

@[simp]
theorem sheafComposeCompIso_hom_app_hom (F : Sheaf J A) :
    ((sheafComposeCompIso J G G').hom.app F).hom = 𝟙 (F.obj ⋙ G ⋙ G') :=
  (rfl)

@[simp]
theorem sheafComposeCompIso_inv_app_hom (F : Sheaf J A) :
    ((sheafComposeCompIso J G G').inv.app F).hom = 𝟙 (F.obj ⋙ G ⋙ G') :=
  (rfl)

end Comp

end CategoryTheory

namespace CategoryTheory.Sheaf

open MonoidalCategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section General

variable {A : Type*} [Category A] [MonoidalCategory A] [MonoidalClosed A]
  [J.HasSheafCompose (ihom (𝟙_ A))]

/-- Composing sheaves with the internal hom out of the unit is the identity functor: the
component at a sheaf `F` is, on presheaves, the inverse of `MonoidalClosed.unitNatIso` whiskered
by `F`. -/
def sheafComposeIhomUnitIso : sheafCompose J (ihom (𝟙_ A)) ≅ 𝟭 (Sheaf J A) :=
  sheafComposeIsoOfIsoId J MonoidalClosed.unitNatIso.symm

theorem sheafComposeIhomUnitIso_def :
    sheafComposeIhomUnitIso (J := J) (A := A) =
      sheafComposeIsoOfIsoId J MonoidalClosed.unitNatIso.symm :=
  (rfl)

@[simp]
theorem sheafComposeIhomUnitIso_hom_app_hom_app (F : Sheaf J A) (U : Cᵒᵖ) :
    (sheafComposeIhomUnitIso.hom.app F).hom.app U =
      MonoidalClosed.unitNatIso.inv.app (F.obj.obj U) :=
  (rfl)

@[simp]
theorem sheafComposeIhomUnitIso_inv_app_hom_app (F : Sheaf J A) (U : Cᵒᵖ) :
    (sheafComposeIhomUnitIso.inv.app F).hom.app U =
      MonoidalClosed.unitNatIso.hom.app (F.obj.obj U) :=
  (rfl)

end General

section IsoUnit

variable {A : Type*} [Category A] [MonoidalCategory A] [MonoidalClosed A] {L : A}

/-- For an object `L` with an isomorphism `e : L ≅ 𝟙_ A` to the unit, composing sheaves with the
internal hom functor `ihom L` is the identity functor: the component at a sheaf `F` is, on
presheaves, the inverse of `MonoidalClosed.unitNatIsoOfIsoUnit e : 𝟭 A ≅ ihom L`, whiskered by
`F`. Unlike `sheafComposeIhomUnitIso`, this needs no `HasSheafCompose` instance for
`ihom (𝟙_ A)`. -/
noncomputable def sheafComposeIhomIsoOfIsoUnit (e : L ≅ 𝟙_ A) [J.HasSheafCompose (ihom L)] :
    sheafCompose J (ihom L) ≅ 𝟭 (Sheaf J A) :=
  sheafComposeIsoOfIsoId J (MonoidalClosed.unitNatIsoOfIsoUnit e).symm

theorem sheafComposeIhomIsoOfIsoUnit_def (e : L ≅ 𝟙_ A) [J.HasSheafCompose (ihom L)] :
    sheafComposeIhomIsoOfIsoUnit (J := J) e =
      sheafComposeIsoOfIsoId J (MonoidalClosed.unitNatIsoOfIsoUnit e).symm :=
  (rfl)

@[simp]
theorem sheafComposeIhomIsoOfIsoUnit_hom_app_hom_app (e : L ≅ 𝟙_ A) [J.HasSheafCompose (ihom L)]
    (F : Sheaf J A) (U : Cᵒᵖ) :
    ((sheafComposeIhomIsoOfIsoUnit e).hom.app F).hom.app U =
      (MonoidalClosed.pre e.inv).app (F.obj.obj U) ≫
        MonoidalClosed.unitNatIso.inv.app (F.obj.obj U) := by
  rw [sheafComposeIhomIsoOfIsoUnit_def, sheafComposeIsoOfIsoId_hom_app_hom_app, Iso.symm_hom,
    MonoidalClosed.unitNatIsoOfIsoUnit_inv, NatTrans.comp_app]

@[simp]
theorem sheafComposeIhomIsoOfIsoUnit_inv_app_hom_app (e : L ≅ 𝟙_ A) [J.HasSheafCompose (ihom L)]
    (F : Sheaf J A) (U : Cᵒᵖ) :
    ((sheafComposeIhomIsoOfIsoUnit e).inv.app F).hom.app U =
      MonoidalClosed.unitNatIso.hom.app (F.obj.obj U) ≫
        (MonoidalClosed.pre e.hom).app (F.obj.obj U) := by
  rw [sheafComposeIhomIsoOfIsoUnit_def, sheafComposeIsoOfIsoId_inv_app_hom_app, Iso.symm_inv,
    MonoidalClosed.unitNatIsoOfIsoUnit_hom, NatTrans.comp_app]

end IsoUnit

section Tensor

variable {A : Type*} [Category A] [MonoidalCategory A] [MonoidalClosed A] (x y : A)
  [J.HasSheafCompose (ihom x)] [J.HasSheafCompose (ihom y)] [J.HasSheafCompose (ihom (x ⊗ y))]

/-- Composing sheaves with the internal hom out of `x ⊗ y` is composing them with `ihom x` and
then with `ihom y`: the isomorphism of functors given by internal currying,
`MonoidalClosed.ihomCurryNatIso x y : ihom (x ⊗ y) ≅ ihom x ⋙ ihom y`. -/
def sheafComposeIhomTensorIso :
    sheafCompose J (ihom (x ⊗ y)) ≅ sheafCompose J (ihom x) ⋙ sheafCompose J (ihom y) :=
  sheafComposeMapIso J (MonoidalClosed.ihomCurryNatIso x y) ≪≫
    sheafComposeCompIso J (ihom x) (ihom y)

theorem sheafComposeIhomTensorIso_def :
    sheafComposeIhomTensorIso (J := J) x y =
      sheafComposeMapIso J (MonoidalClosed.ihomCurryNatIso x y) ≪≫
        sheafComposeCompIso J (ihom x) (ihom y) :=
  (rfl)

/-- The component of `sheafComposeIhomTensorIso x y` at a sheaf `F` and an object `U` is internal
currying `MonoidalClosed.ihomCurry x y (F.obj.obj U)`, the forward map of the isomorphism
`MonoidalClosed.ihomCurryIso x y (F.obj.obj U)`. -/
@[simp]
theorem sheafComposeIhomTensorIso_hom_app_hom_app (F : Sheaf J A) (U : Cᵒᵖ) :
    ((sheafComposeIhomTensorIso x y).hom.app F).hom.app U =
      MonoidalClosed.ihomCurry x y (F.obj.obj U) := by
  simp [sheafComposeIhomTensorIso]

/-- The component of the inverse of `sheafComposeIhomTensorIso x y` at a sheaf `F` and an object
`U` is internal uncurrying `MonoidalClosed.ihomUncurry x y (F.obj.obj U)`, the inverse map of the
isomorphism `MonoidalClosed.ihomCurryIso x y (F.obj.obj U)`. -/
@[simp]
theorem sheafComposeIhomTensorIso_inv_app_hom_app (F : Sheaf J A) (U : Cᵒᵖ) :
    ((sheafComposeIhomTensorIso x y).inv.app F).hom.app U =
      MonoidalClosed.ihomUncurry x y (F.obj.obj U) := by
  simp [sheafComposeIhomTensorIso]

/-- The isomorphism `sheafComposeIhomTensorIso x y` is natural in the sheaf, written with the
composite functor unfolded, the form in which `rw` finds it. -/
@[reassoc]
theorem sheafComposeIhomTensorIso_hom_naturality {F F' : Sheaf J A} (φ : F ⟶ F') :
    (sheafCompose J (ihom (x ⊗ y))).map φ ≫ (sheafComposeIhomTensorIso x y).hom.app F' =
      (sheafComposeIhomTensorIso x y).hom.app F ≫
        (sheafCompose J (ihom y)).map ((sheafCompose J (ihom x)).map φ) :=
  (sheafComposeIhomTensorIso x y).hom.naturality φ

/-- The inverse form of `CategoryTheory.Sheaf.sheafComposeIhomTensorIso_hom_naturality`. -/
@[reassoc]
theorem sheafComposeIhomTensorIso_inv_naturality {F F' : Sheaf J A} (φ : F ⟶ F') :
    (sheafCompose J (ihom y)).map ((sheafCompose J (ihom x)).map φ) ≫
        (sheafComposeIhomTensorIso x y).inv.app F' =
      (sheafComposeIhomTensorIso x y).inv.app F ≫ (sheafCompose J (ihom (x ⊗ y))).map φ :=
  (sheafComposeIhomTensorIso x y).inv.naturality φ

end Tensor

section Swap

variable {A : Type*} [Category A] [MonoidalCategory A] [MonoidalClosed A] [BraidedCategory A]
  (x y : A) [J.HasSheafCompose (ihom x)] [J.HasSheafCompose (ihom y)]

/-- Composing sheaves with `ihom x` and then with `ihom y` is composing them with `ihom y` and
then with `ihom x`: the isomorphism of functors given by Tau Ceti's exchange of internal homs,
`MonoidalClosed.ihomCompIhomIso x y : ihom x ⋙ ihom y ≅ ihom y ⋙ ihom x`. -/
noncomputable def sheafComposeIhomCompIhomIso :
    sheafCompose J (ihom x) ⋙ sheafCompose J (ihom y) ≅
      sheafCompose J (ihom y) ⋙ sheafCompose J (ihom x) :=
  (sheafComposeCompIso J (ihom x) (ihom y)).symm ≪≫
    sheafComposeMapIso J (MonoidalClosed.ihomCompIhomIso x y) ≪≫
    sheafComposeCompIso J (ihom y) (ihom x)

theorem sheafComposeIhomCompIhomIso_def :
    sheafComposeIhomCompIhomIso (J := J) x y =
      (sheafComposeCompIso J (ihom x) (ihom y)).symm ≪≫
        sheafComposeMapIso J (MonoidalClosed.ihomCompIhomIso x y) ≪≫
        sheafComposeCompIso J (ihom y) (ihom x) :=
  (rfl)

/-- The component of `sheafComposeIhomCompIhomIso x y` at a sheaf `F` and an object `U` is the
component of `MonoidalClosed.ihomCompIhomIso x y` at `F.obj.obj U`. -/
@[simp]
theorem sheafComposeIhomCompIhomIso_hom_app_hom_app (F : Sheaf J A) (U : Cᵒᵖ) :
    ((sheafComposeIhomCompIhomIso x y).hom.app F).hom.app U =
      (MonoidalClosed.ihomCompIhomIso x y).hom.app (F.obj.obj U) := by
  simp [sheafComposeIhomCompIhomIso]

/-- The component of the inverse of `sheafComposeIhomCompIhomIso x y` at a sheaf `F` and an
object `U` is the component of the inverse of `MonoidalClosed.ihomCompIhomIso x y` at
`F.obj.obj U`. -/
@[simp]
theorem sheafComposeIhomCompIhomIso_inv_app_hom_app (F : Sheaf J A) (U : Cᵒᵖ) :
    ((sheafComposeIhomCompIhomIso x y).inv.app F).hom.app U =
      (MonoidalClosed.ihomCompIhomIso x y).inv.app (F.obj.obj U) := by
  simp [sheafComposeIhomCompIhomIso]

/-- The component of `sheafComposeIhomCompIhomIso x y` at a sheaf is uncurrying along
`sheafComposeIhomTensorIso x y`, precomposing with the braiding `β_ y x : y ⊗ x ⟶ x ⊗ y`, and
currying along `sheafComposeIhomTensorIso y x`, as
`MonoidalClosed.ihomUncurry_comp_pre_app_comp_ihomCurry` says on sections. -/
theorem sheafComposeIhomCompIhomIso_hom_app_eq
    [J.HasSheafCompose (ihom (x ⊗ y))] [J.HasSheafCompose (ihom (y ⊗ x))] (F : Sheaf J A) :
    (sheafComposeIhomCompIhomIso x y).hom.app F =
      (sheafComposeIhomTensorIso x y).inv.app F ≫
        (sheafCompose_map J (MonoidalClosed.pre (β_ y x).hom)).app F ≫
        (sheafComposeIhomTensorIso y x).hom.app F := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ?_))
  simp [sheafCompose_map_app_hom, MonoidalClosed.ihomUncurry_comp_pre_app_comp_ihomCurry]

end Swap

section SwapSymmetric

variable {A : Type*} [Category A] [MonoidalCategory A] [MonoidalClosed A] [SymmetricCategory A]
  (x y : A) [J.HasSheafCompose (ihom x)] [J.HasSheafCompose (ihom y)]

/-- For a symmetric `A`, the inverse of the exchange of sheaves of internal homs
`sheafComposeIhomCompIhomIso x y` is the exchange `sheafComposeIhomCompIhomIso y x`, as
`MonoidalClosed.ihomCompIhomIso_inv` says on sections. -/
@[simp]
theorem sheafComposeIhomCompIhomIso_inv :
    (sheafComposeIhomCompIhomIso (J := J) x y).inv = (sheafComposeIhomCompIhomIso y x).hom := by
  ext F : 2
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ?_))
  simp

/-- For a symmetric `A`, the exchanges of sheaves of internal homs
`sheafComposeIhomCompIhomIso x y` and `sheafComposeIhomCompIhomIso y x` are inverse to each
other. -/
@[simp]
theorem sheafComposeIhomCompIhomIso_symm :
    (sheafComposeIhomCompIhomIso (J := J) x y).symm = sheafComposeIhomCompIhomIso y x :=
  Iso.ext (sheafComposeIhomCompIhomIso_inv x y)

end SwapSymmetric

section SwapNaturality

open MonoidalClosed

variable {A : Type*} [Category A] [MonoidalCategory A] [MonoidalClosed A] [BraidedCategory A]

/-- The exchange of sheaves of internal homs `sheafComposeIhomCompIhomIso x y` is natural in `x`:
for `f : x' ⟶ x` and a sheaf `F`, precomposition with `f` in the inner internal hom of
`Hom(y, Hom(x, F))` corresponds to precomposition with `f` in the outer internal hom of
`Hom(x, Hom(y, F))`, as `MonoidalClosed.ihom_map_pre_app_comp_ihomCompIhomIso_hom_app` says on
sections. -/
@[reassoc]
theorem sheafCompose_map_sheafCompose_map_pre_app_comp_sheafComposeIhomCompIhomIso_hom_app
    {x x' : A} (f : x' ⟶ x) (y : A) [J.HasSheafCompose (ihom x)] [J.HasSheafCompose (ihom x')]
    [J.HasSheafCompose (ihom y)] (F : Sheaf J A) :
    (sheafCompose J (ihom y)).map ((sheafCompose_map J (pre f)).app F) ≫
        (sheafComposeIhomCompIhomIso x' y).hom.app F =
      (sheafComposeIhomCompIhomIso x y).hom.app F ≫
        (sheafCompose_map J (pre f)).app ((sheafCompose J (ihom y)).obj F) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ?_))
  simpa using ihom_map_pre_app_comp_ihomCompIhomIso_hom_app f y (F.obj.obj U)

/-- The exchange of sheaves of internal homs `sheafComposeIhomCompIhomIso x y` is natural in `y`:
for `g : y' ⟶ y` and a sheaf `F`, precomposition with `g` in the outer internal hom of
`Hom(y, Hom(x, F))` corresponds to precomposition with `g` in the inner internal hom of
`Hom(x, Hom(y, F))`, as `MonoidalClosed.pre_app_comp_ihomCompIhomIso_hom_app` says on
sections. -/
@[reassoc]
theorem sheafCompose_map_pre_app_comp_sheafComposeIhomCompIhomIso_hom_app (x : A) {y y' : A}
    (g : y' ⟶ y) [J.HasSheafCompose (ihom x)] [J.HasSheafCompose (ihom y)]
    [J.HasSheafCompose (ihom y')] (F : Sheaf J A) :
    (sheafCompose_map J (pre g)).app ((sheafCompose J (ihom x)).obj F) ≫
        (sheafComposeIhomCompIhomIso x y').hom.app F =
      (sheafComposeIhomCompIhomIso x y).hom.app F ≫
        (sheafCompose J (ihom x)).map ((sheafCompose_map J (pre g)).app F) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ?_))
  simpa using pre_app_comp_ihomCompIhomIso_hom_app x g (F.obj.obj U)

end SwapNaturality

section SwapTensor

variable {A : Type*} [Category A] [MonoidalCategory A] [MonoidalClosed A] [BraidedCategory A]
  (x₁ x₂ y : A) [J.HasSheafCompose (ihom x₁)] [J.HasSheafCompose (ihom x₂)]
  [J.HasSheafCompose (ihom y)] [J.HasSheafCompose (ihom (x₁ ⊗ x₂))]

/-- The exchange of twists past a tensor product: for a sheaf `F`, currying `x₁ ⊗ x₂` inside the
twist by `y`, exchanging `y` with `x₂` and then, inside the twist by `x₂`, `y` with `x₁`, agrees
with exchanging `y` with `x₁ ⊗ x₂` and then currying, as
`MonoidalClosed.ihom_map_ihomCurry_comp_ihomCompIhomIso_hom_app_comp_ihom_map` says on
sections. -/
@[reassoc]
theorem map_sheafComposeIhomTensorIso_hom_app_comp_sheafComposeIhomCompIhomIso
    (F : Sheaf J A) :
    (sheafCompose J (ihom y)).map ((sheafComposeIhomTensorIso x₁ x₂).hom.app F) ≫
        (sheafComposeIhomCompIhomIso x₂ y).hom.app ((sheafCompose J (ihom x₁)).obj F) ≫
        (sheafCompose J (ihom x₂)).map ((sheafComposeIhomCompIhomIso x₁ y).hom.app F) =
      (sheafComposeIhomCompIhomIso (x₁ ⊗ x₂) y).hom.app F ≫
        (sheafComposeIhomTensorIso x₁ x₂).hom.app ((sheafCompose J (ihom y)).obj F) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ?_))
  simpa using
    MonoidalClosed.ihom_map_ihomCurry_comp_ihomCompIhomIso_hom_app_comp_ihom_map x₁ x₂ y
      (F.obj.obj U)

/-- The exchange of the twist by a tensor product past another twist: for a sheaf `F`,
exchanging `x₁ ⊗ x₂` with `y` and then currying `x₁ ⊗ x₂` inside the twist by `y` agrees with
currying, exchanging `x₁` with `y` inside the twist by `x₂` and then `x₂` with `y`, as
`MonoidalClosed.ihomCompIhomIso_hom_app_comp_ihom_map_ihomCurry` says on sections. -/
@[reassoc]
theorem sheafComposeIhomCompIhomIso_hom_app_comp_map_sheafComposeIhomTensorIso
    (F : Sheaf J A) :
    (sheafComposeIhomCompIhomIso y (x₁ ⊗ x₂)).hom.app F ≫
        (sheafCompose J (ihom y)).map ((sheafComposeIhomTensorIso x₁ x₂).hom.app F) =
      (sheafComposeIhomTensorIso x₁ x₂).hom.app ((sheafCompose J (ihom y)).obj F) ≫
        (sheafCompose J (ihom x₂)).map ((sheafComposeIhomCompIhomIso y x₁).hom.app F) ≫
        (sheafComposeIhomCompIhomIso y x₂).hom.app ((sheafCompose J (ihom x₁)).obj F) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ?_))
  simpa using
    MonoidalClosed.ihomCompIhomIso_hom_app_comp_ihom_map_ihomCurry x₁ x₂ y (F.obj.obj U)

/-- The inverse form of `map_sheafComposeIhomTensorIso_hom_app_comp_sheafComposeIhomCompIhomIso`:
for a sheaf `F`, uncurrying `x₁ ⊗ x₂` inside the twist by `y` and then exchanging `y` with
`x₁ ⊗ x₂` agrees with exchanging `y` with `x₂`, then, inside the twist by `x₂`, `y` with `x₁`,
and then uncurrying. -/
@[reassoc]
theorem map_sheafComposeIhomTensorIso_inv_app_comp_sheafComposeIhomCompIhomIso_hom_app
    (F : Sheaf J A) :
    (sheafCompose J (ihom y)).map ((sheafComposeIhomTensorIso x₁ x₂).inv.app F) ≫
        (sheafComposeIhomCompIhomIso (x₁ ⊗ x₂) y).hom.app F =
      (sheafComposeIhomCompIhomIso x₂ y).hom.app ((sheafCompose J (ihom x₁)).obj F) ≫
        (sheafCompose J (ihom x₂)).map ((sheafComposeIhomCompIhomIso x₁ y).hom.app F) ≫
        (sheafComposeIhomTensorIso x₁ x₂).inv.app ((sheafCompose J (ihom y)).obj F) := by
  rw [← cancel_epi ((sheafCompose J (ihom y)).map ((sheafComposeIhomTensorIso x₁ x₂).hom.app F)),
    ← Functor.map_comp_assoc, Iso.hom_inv_id_app, Functor.map_id, Category.id_comp,
    map_sheafComposeIhomTensorIso_hom_app_comp_sheafComposeIhomCompIhomIso_assoc,
    Iso.hom_inv_id_app, Category.comp_id]

end SwapTensor

section Assoc

variable {A : Type*} [Category A] [MonoidalCategory A] [MonoidalClosed A] (L₁ L₂ L₃ : A)
  [J.HasSheafCompose (ihom L₁)] [J.HasSheafCompose (ihom L₂)] [J.HasSheafCompose (ihom L₃)]
  [J.HasSheafCompose (ihom (L₁ ⊗ L₂))] [J.HasSheafCompose (ihom (L₂ ⊗ L₃))]
  [J.HasSheafCompose (ihom ((L₁ ⊗ L₂) ⊗ L₃))] [J.HasSheafCompose (ihom (L₁ ⊗ (L₂ ⊗ L₃)))]

/-- Currying sheaves of internal homs is coherent with the associator: as isomorphisms
`sheafCompose J (ihom ((L₁ ⊗ L₂) ⊗ L₃)) ≅
sheafCompose J (ihom L₁) ⋙ sheafCompose J (ihom L₂) ⋙ sheafCompose J (ihom L₃)`, splitting off
`L₃` from `L₁ ⊗ L₂` and then `L₂` from `L₁` agrees with passing along the associator
`(α_ L₁ L₂ L₃).ihomCongrLeft`, splitting off `L₂ ⊗ L₃` from `L₁` and then `L₃` from `L₂`. -/
theorem sheafComposeIhomTensorIso_trans_isoWhiskerRight_trans_associator :
    sheafComposeIhomTensorIso (J := J) (L₁ ⊗ L₂) L₃ ≪≫
        Functor.isoWhiskerRight (sheafComposeIhomTensorIso L₁ L₂) (sheafCompose J (ihom L₃)) ≪≫
        Functor.associator _ _ _ =
      sheafComposeMapIso J (α_ L₁ L₂ L₃).ihomCongrLeft ≪≫
        sheafComposeIhomTensorIso L₁ (L₂ ⊗ L₃) ≪≫
        Functor.isoWhiskerLeft (sheafCompose J (ihom L₁)) (sheafComposeIhomTensorIso L₂ L₃) := by
  refine Iso.ext (NatTrans.ext (funext fun F ↦ ObjectProperty.hom_ext _
    (NatTrans.ext (funext fun U ↦ ?_))))
  simp [MonoidalClosed.ihomCurry_comp_ihom_map_ihomCurry]

end Assoc

section Pre

open MonoidalClosed

variable {A : Type*} [Category A] [MonoidalCategory A] [MonoidalClosed A] {x₁ x₂ y l m n : A}
  [J.HasSheafCompose (ihom x₁)] [J.HasSheafCompose (ihom x₂)] [J.HasSheafCompose (ihom y)]
  [J.HasSheafCompose (ihom l)] [J.HasSheafCompose (ihom m)] [J.HasSheafCompose (ihom n)]
  [J.HasSheafCompose (ihom (x₁ ⊗ x₂))] [J.HasSheafCompose (ihom (y ⊗ l))]
  [J.HasSheafCompose (ihom (x₁ ⊗ n))] [J.HasSheafCompose (ihom (x₂ ⊗ l))]

/-- Precomposition and currying of sheaves of internal homs along two ways of writing an object as
a triple tensor product agree. Let `fIK : y ⊗ l ⟶ m`, `κ : x₁ ⊗ x₂ ⟶ y`, `fJK : x₁ ⊗ n ⟶ m` and
`fIJ : x₂ ⊗ l ⟶ n` satisfy `(κ ▷ l) ≫ fIK = (α_ x₁ x₂ l).hom ≫ (x₁ ◁ fIJ) ≫ fJK`. Then, for a
sheaf `G`, precomposing `Hom(m, G)` with `fIK`, currying off `l`, and precomposing with `κ` and
currying off `x₂` under `Hom(l, -)` agrees with precomposing with `fJK`, currying off `n`, and
precomposing with `fIJ` and currying off `l`; this is
`MonoidalClosed.pre_app_comp_ihomCurry_comp_ihom_map_eq` on sections. -/
theorem sheafCompose_map_pre_app_comp_sheafComposeIhomTensorIso_hom_app_eq
    (fIK : y ⊗ l ⟶ m) (κ : x₁ ⊗ x₂ ⟶ y) (fJK : x₁ ⊗ n ⟶ m) (fIJ : x₂ ⊗ l ⟶ n)
    (h : κ ▷ l ≫ fIK = (α_ x₁ x₂ l).hom ≫ x₁ ◁ fIJ ≫ fJK) (G : Sheaf J A) :
    (sheafCompose_map J (pre fIK)).app G ≫ (sheafComposeIhomTensorIso y l).hom.app G ≫
        (sheafCompose J (ihom l)).map
          ((sheafCompose_map J (pre κ)).app G ≫ (sheafComposeIhomTensorIso x₁ x₂).hom.app G) =
      (sheafCompose_map J (pre fJK)).app G ≫ (sheafComposeIhomTensorIso x₁ n).hom.app G ≫
        (sheafCompose_map J (pre fIJ) ≫ (sheafComposeIhomTensorIso x₂ l).hom).app
          ((sheafCompose J (ihom x₁)).obj G) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ?_))
  simpa using pre_app_comp_ihomCurry_comp_ihom_map_eq fIK κ fJK fIJ h (G.obj.obj U)

/-- For an isomorphism `e : x₁ ≅ y`, the twist of sheaves along the isomorphism
`MonoidalClosed.internalHom.mapIso e.op : ihom y ≅ ihom x₁` is precomposition with `e`: its
forward map is `sheafCompose_map J (pre e.hom)`. -/
theorem sheafComposeMapIso_internalHom_mapIso_op_hom (e : x₁ ≅ y) :
    (sheafComposeMapIso J (G := ihom y) (G' := ihom x₁) (internalHom.mapIso e.op)).hom =
      sheafCompose_map J (pre e.hom) :=
  (rfl)

/-- For an isomorphism `e : x₁ ≅ y`, the inverse of the twist of sheaves along
`MonoidalClosed.internalHom.mapIso e.op : ihom y ≅ ihom x₁` is precomposition with the inverse of
`e`: it is `sheafCompose_map J (pre e.inv)`. -/
theorem sheafComposeMapIso_internalHom_mapIso_op_inv (e : x₁ ≅ y) :
    (sheafComposeMapIso J (G := ihom y) (G' := ihom x₁) (internalHom.mapIso e.op)).inv =
      sheafCompose_map J (pre e.inv) :=
  (rfl)

/-- Precomposition of sheaves of internal homs with an isomorphism `f : x₁ ⟶ y` is an isomorphism
`sheafCompose J (ihom y) ⟶ sheafCompose J (ihom x₁)`. -/
instance isIso_sheafCompose_map_pre (f : x₁ ⟶ y) [IsIso f] :
    IsIso (sheafCompose_map J (pre f)) :=
  (sheafComposeMapIso J (G := ihom y) (G' := ihom x₁)
    (internalHom.mapIso (asIso f).op)).isIso_hom

end Pre

section IsoTensor

open MonoidalClosed

variable {A : Type*} [Category A] [MonoidalCategory A] [MonoidalClosed A] {x y z : A}
  [J.HasSheafCompose (ihom x)] [J.HasSheafCompose (ihom y)] [J.HasSheafCompose (ihom z)]
  [J.HasSheafCompose (ihom (x ⊗ y))]

/-- For an isomorphism `e : z ≅ x ⊗ y`, composing sheaves with the internal hom out of `z` is
composing them with `ihom x` and then with `ihom y`: the twist along
`MonoidalClosed.internalHom.mapIso e.symm.op : ihom z ≅ ihom (x ⊗ y)`, which is precomposition
with `e.inv`, followed by the currying `sheafComposeIhomTensorIso x y`. -/
def sheafComposeIhomIsoOfIsoTensor (e : z ≅ x ⊗ y) :
    sheafCompose J (ihom z) ≅ sheafCompose J (ihom x) ⋙ sheafCompose J (ihom y) :=
  sheafComposeMapIso J (G := ihom z) (G' := ihom (x ⊗ y)) (internalHom.mapIso e.symm.op) ≪≫
    sheafComposeIhomTensorIso x y

theorem sheafComposeIhomIsoOfIsoTensor_def (e : z ≅ x ⊗ y) :
    sheafComposeIhomIsoOfIsoTensor (J := J) e =
      sheafComposeMapIso J (G := ihom z) (G' := ihom (x ⊗ y)) (internalHom.mapIso e.symm.op) ≪≫
        sheafComposeIhomTensorIso x y :=
  (rfl)

/-- The forward map of `sheafComposeIhomIsoOfIsoTensor e` is precomposition with `e.inv`
followed by the currying `sheafComposeIhomTensorIso x y`. -/
theorem sheafComposeIhomIsoOfIsoTensor_hom (e : z ≅ x ⊗ y) :
    (sheafComposeIhomIsoOfIsoTensor (J := J) e).hom =
      sheafCompose_map J (pre e.inv) ≫ (sheafComposeIhomTensorIso x y).hom := by
  rw [sheafComposeIhomIsoOfIsoTensor_def, Iso.trans_hom,
    sheafComposeMapIso_internalHom_mapIso_op_hom, Iso.symm_hom]

/-- The inverse of `sheafComposeIhomIsoOfIsoTensor e` is the uncurrying, the inverse of
`sheafComposeIhomTensorIso x y`, followed by precomposition with `e.hom`. -/
theorem sheafComposeIhomIsoOfIsoTensor_inv (e : z ≅ x ⊗ y) :
    (sheafComposeIhomIsoOfIsoTensor (J := J) e).inv =
      (sheafComposeIhomTensorIso x y).inv ≫ sheafCompose_map J (pre e.hom) := by
  rw [sheafComposeIhomIsoOfIsoTensor_def, Iso.trans_inv,
    sheafComposeMapIso_internalHom_mapIso_op_inv, Iso.symm_inv]

/-- The component of `sheafComposeIhomIsoOfIsoTensor e` at a sheaf `F` and an object `U` is
precomposition with `e.inv` followed by internal currying. -/
@[simp]
theorem sheafComposeIhomIsoOfIsoTensor_hom_app_hom_app (e : z ≅ x ⊗ y) (F : Sheaf J A)
    (U : Cᵒᵖ) :
    ((sheafComposeIhomIsoOfIsoTensor (J := J) e).hom.app F).hom.app U =
      (pre e.inv).app (F.obj.obj U) ≫ ihomCurry x y (F.obj.obj U) := by
  simp [sheafComposeIhomIsoOfIsoTensor_hom, sheafCompose_map_app_hom]

/-- The component of the inverse of `sheafComposeIhomIsoOfIsoTensor e` at a sheaf `F` and an
object `U` is internal uncurrying followed by precomposition with `e.hom`. -/
@[simp]
theorem sheafComposeIhomIsoOfIsoTensor_inv_app_hom_app (e : z ≅ x ⊗ y) (F : Sheaf J A)
    (U : Cᵒᵖ) :
    ((sheafComposeIhomIsoOfIsoTensor (J := J) e).inv.app F).hom.app U =
      ihomUncurry x y (F.obj.obj U) ≫ (pre e.hom).app (F.obj.obj U) := by
  simp [sheafComposeIhomIsoOfIsoTensor_inv, sheafCompose_map_app_hom]

end IsoTensor

section PreNaturality

open MonoidalClosed

variable {A : Type*} [Category A] [MonoidalCategory A] [MonoidalClosed A] {y y' l l' m m' : A}
  [J.HasSheafCompose (ihom y)] [J.HasSheafCompose (ihom y')] [J.HasSheafCompose (ihom l)]
  [J.HasSheafCompose (ihom l')] [J.HasSheafCompose (ihom m)] [J.HasSheafCompose (ihom m')]
  [J.HasSheafCompose (ihom (y ⊗ l))] [J.HasSheafCompose (ihom (y' ⊗ l'))]

/-- Precomposition and currying of sheaves of internal homs are natural in both factors. Let
`s : y ⊗ l ⟶ m`, `p : m ⟶ m'`, `μ : y' ⟶ y`, `s' : y' ⊗ l' ⟶ m'` and `q : l ⟶ l'` satisfy
`(μ ▷ l) ≫ s ≫ p = (y' ◁ q) ≫ s'`. Then, for a sheaf `G`, precomposing `Hom(m', G)` with `p`
and with `s`, currying off `l`, and precomposing with `μ` under `Hom(l, -)` agrees with
precomposing with `s'`, currying off `l'`, and precomposing with `q`, as
`MonoidalClosed.pre_app_comp_pre_app_comp_ihomCurry_comp_ihom_map_pre_app_eq` says on sections. -/
theorem sheafCompose_map_pre_app_comp_sheafComposeIhomTensorIso_hom_app_comp_eq
    (s : y ⊗ l ⟶ m) (p : m ⟶ m') (μ : y' ⟶ y) (s' : y' ⊗ l' ⟶ m') (q : l ⟶ l')
    (h : μ ▷ l ≫ s ≫ p = y' ◁ q ≫ s') (G : Sheaf J A) :
    (sheafCompose_map J (pre p)).app G ≫ (sheafCompose_map J (pre s)).app G ≫
        (sheafComposeIhomTensorIso y l).hom.app G ≫
        (sheafCompose J (ihom l)).map ((sheafCompose_map J (pre μ)).app G) =
      (sheafCompose_map J (pre s')).app G ≫ (sheafComposeIhomTensorIso y' l').hom.app G ≫
        (sheafCompose_map J (pre q)).app ((sheafCompose J (ihom y')).obj G) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ?_))
  simpa using
    pre_app_comp_pre_app_comp_ihomCurry_comp_ihom_map_pre_app_eq s p μ s' q h (G.obj.obj U)

end PreNaturality

end CategoryTheory.Sheaf

end
