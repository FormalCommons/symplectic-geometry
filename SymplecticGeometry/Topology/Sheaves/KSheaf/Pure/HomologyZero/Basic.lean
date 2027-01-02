/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.KSheaf.Stalk
public import TauCeti.Topology.Sheaves.KSheaf.Pure.Basic
import SymplecticGeometry.Topology.Sheaves.Stalks.Basic

/-!
# The K-sheaf of the cohomology in degree `0` of a pure K-presheaf

Let `F` be a pure K-presheaf of cochain complexes of modules on a weakly locally compact Hausdorff
space `X` (Tau Ceti's `TopCat.KPresheaf.IsPure`). Its cohomology in degree `0`, `K ↦ H⁰(F K)`, is
a K-sheaf by Tau Ceti's `TopCat.KPresheaf.IsPure.isKSheaf_homology_zero` (Pardon, Lemma A.5.3).
This file bundles it as a K-sheaf and as the sheaf on `X` that corresponds to it under
`TopCat.sheafEquivKSheaf`, and computes the stalks of the latter.

## Main definitions

* `TopCat.KPresheaf.IsPure.homologyZeroKSheaf hF`: the K-sheaf `F ⋙ H⁰` for a pure `F`.
* `TopCat.KPresheaf.IsPure.homologyZeroSheaf hF`: the sheaf on `X` that corresponds to it.
* `TopCat.KPresheaf.IsPure.homologyZeroSheafStalkIso hF x`: the stalk at `x` of that sheaf is the
  cohomology in degree `0` of `F {x}` (`TopCat.KSheaf.sheafStalkIso`);
  `TopCat.KPresheaf.IsPure.germ_homologyZeroSheafStalkIso_hom` says that it sends a germ to the
  restriction of its section to `{x}`, and `TopCat.KPresheaf.IsPure.homologyZeroSheafStalkIso_hom`
  that it is `TopCat.KSheaf.sheafStalkIso` up to the defining equalities.
* `TopCat.KPresheaf.IsPure.homologyZeroIsoOfSheafIso hF e`: an isomorphism of sheaves
  `e : hF.homologyZeroSheaf ≅ 𝒮` read as an isomorphism of K-presheaves `F ⋙ H⁰ ≅ 𝒮`, through the
  equivalence of sheaves and K-sheaves.
* `TopCat.KPresheaf.IsPure.homologyZeroKSheafMap hF hG φ` and
  `TopCat.KPresheaf.IsPure.homologyZeroSheafMap hF hG φ`: the morphisms of K-sheaves and of
  sheaves induced on the cohomology in degree `0` by a morphism `φ : F ⟶ G` of pure
  K-presheaves.

## Main results

* `TopCat.KPresheaf.IsPure.isZero_stalk_homologyZeroSheaf_iff hF x`: the stalk at `x` vanishes
  if and only if the cohomology in degree `0` of `F {x}` does. So it vanishes where `F {x}` is
  exact in degree `0` (`TopCat.KPresheaf.IsPure.isZero_stalk_homologyZeroSheaf_of_exactAt`) and
  where `F {x}` is zero (`TopCat.KPresheaf.IsPure.isZero_stalk_homologyZeroSheaf_of_isZero`).
* `TopCat.KPresheaf.IsPure.homologyZeroSheafStalkIso_hom_naturality`: on stalks,
  `homologyZeroSheafMap` is the map induced on the cohomology in degree `0` of the complexes on
  the points.
* `TopCat.KPresheaf.IsPure.homologyZeroIsoOfSheafIso_hom_naturality`: `homologyZeroIsoOfSheafIso`
  is natural in `F`, for a morphism of sheaves that commutes with `homologyZeroSheafMap`.
* `TopCat.KPresheaf.IsPure.homologyZeroSheafMap_comp_hom_eq_of_stalk`: that square of sheaves
  commutes as soon as it does on the stalks at every point, read through
  `homologyZeroSheafStalkIso` (by `TopCat.Sheaf.hom_ext_of_stalkFunctor_map`), and
  `TopCat.KPresheaf.IsPure.homologyZeroSheafMap_comp_hom_eq_of_stalk_of_isZero` asks this only at
  the points of a set off which the stalks of the source sheaf vanish.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.5.3.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex

universe w

namespace TopCat.KPresheaf.IsPure

variable {X : TopCat.{w}} [T2Space X] [WeaklyLocallyCompactSpace X] {R : Type w} [Ring R]
  {F : KPresheaf (CochainComplex (ModuleCat.{w} R) ℤ) X} (hF : F.IsPure)

/-- The K-sheaf `K ↦ H⁰(F K)` of the cohomology in degree `0` of a pure K-presheaf `F` of cochain
complexes of modules on a weakly locally compact Hausdorff space. -/
def homologyZeroKSheaf : KSheaf (ModuleCat.{w} R) X :=
  ⟨F ⋙ homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℤ) 0, hF.isKSheaf_homology_zero⟩

@[simp]
lemma homologyZeroKSheaf_obj :
    hF.homologyZeroKSheaf.obj = F ⋙ homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℤ) 0 :=
  (rfl)

/-- The sheaf on `X` that corresponds, under the equivalence of sheaves and K-sheaves, to the
K-sheaf `hF.homologyZeroKSheaf` of the cohomology in degree `0` of a pure K-presheaf `F`. -/
def homologyZeroSheaf : Sheaf (ModuleCat.{w} R) X :=
  (sheafEquivKSheaf (ModuleCat.{w} R) X).inverse.obj hF.homologyZeroKSheaf

lemma homologyZeroSheaf_def :
    hF.homologyZeroSheaf =
      (sheafEquivKSheaf (ModuleCat.{w} R) X).inverse.obj hF.homologyZeroKSheaf :=
  (rfl)

/-- The presheaf underlying `hF.homologyZeroSheaf` is the presheaf of the K-sheaf
`hF.homologyZeroKSheaf`. -/
lemma homologyZeroSheaf_presheaf :
    hF.homologyZeroSheaf.presheaf = hF.homologyZeroKSheaf.obj.toPresheaf :=
  (rfl)

/-- The stalk at `x` of `hF.homologyZeroSheaf` is the cohomology in degree `0` of `F {x}`. -/
def homologyZeroSheafStalkIso (x : X) :
    hF.homologyZeroSheaf.presheaf.stalk x ≅ (F.obj (op {x})).homology 0 :=
  KSheaf.sheafStalkIso hF.homologyZeroKSheaf x

/-- `hF.homologyZeroSheafStalkIso x` is `TopCat.KSheaf.sheafStalkIso` of `hF.homologyZeroKSheaf`,
read through the equalities `homologyZeroSheaf_def` and `homologyZeroKSheaf_obj`. -/
lemma homologyZeroSheafStalkIso_hom (x : X) :
    (hF.homologyZeroSheafStalkIso x).hom =
      eqToHom (congrArg (fun S : Sheaf (ModuleCat.{w} R) X ↦ S.presheaf.stalk x)
          hF.homologyZeroSheaf_def) ≫
        (KSheaf.sheafStalkIso hF.homologyZeroKSheaf x).hom ≫
        eqToHom (congrArg (fun P ↦ P.obj (op {x})) hF.homologyZeroKSheaf_obj) :=
  -- both equalities hold by definition, so the `eqToHom`s are identities
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- `hF.homologyZeroSheafStalkIso x` sends the germ at `x` of a section over `U` to its component
on `{x}`, in the cohomology in degree `0` of `F {x}`. -/
@[reassoc (attr := simp)]
lemma germ_homologyZeroSheafStalkIso_hom (x : X) (U : Opens X) (hx : x ∈ U) :
    hF.homologyZeroSheaf.presheaf.germ U x hx ≫ (hF.homologyZeroSheafStalkIso x).hom =
      eqToHom (congrArg (fun P ↦ P.obj (op U)) hF.homologyZeroSheaf_presheaf) ≫
        hF.homologyZeroKSheaf.obj.kRestrict U {x} (Set.singleton_subset_iff.2 hx) ≫
        eqToHom (congrArg (fun P ↦ P.obj (op {x})) hF.homologyZeroKSheaf_obj) :=
  -- the presheaves agree by definition, so the `eqToHom` is an identity
  (KSheaf.germ_sheafStalkIso_hom hF.homologyZeroKSheaf x U hx).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The stalk at `x` of `hF.homologyZeroSheaf` is zero if and only if the cohomology in degree
`0` of `F {x}` is zero. -/
lemma isZero_stalk_homologyZeroSheaf_iff (x : X) :
    IsZero (hF.homologyZeroSheaf.presheaf.stalk x) ↔ IsZero ((F.obj (op {x})).homology 0) :=
  (hF.homologyZeroSheafStalkIso x).isZero_iff

/-- If `F {x}` is exact in degree `0`, then the stalk at `x` of `hF.homologyZeroSheaf` is zero. -/
lemma isZero_stalk_homologyZeroSheaf_of_exactAt {x : X} (hx : (F.obj (op {x})).ExactAt 0) :
    IsZero (hF.homologyZeroSheaf.presheaf.stalk x) :=
  (hF.isZero_stalk_homologyZeroSheaf_iff x).2 hx.isZero_homology

/-- If `F {x}` is zero, then so is the stalk at `x` of `hF.homologyZeroSheaf`. -/
lemma isZero_stalk_homologyZeroSheaf_of_isZero {x : X} (hx : IsZero (F.obj (op {x}))) :
    IsZero (hF.homologyZeroSheaf.presheaf.stalk x) :=
  (hF.isZero_stalk_homologyZeroSheaf_iff x).2 ((homologyFunctor _ _ 0).map_isZero hx)

/-- An isomorphism of sheaves `e : hF.homologyZeroSheaf ≅ 𝒮` gives an isomorphism of K-presheaves
from the cohomology in degree `0` of `F`, `K ↦ H⁰(F K)`, to the K-presheaf of `𝒮`: the image of
`e` under the equivalence `TopCat.sheafEquivKSheaf` of sheaves and K-sheaves, composed with the
inverse of the counit of that equivalence at `hF.homologyZeroKSheaf`. -/
def homologyZeroIsoOfSheafIso {𝒮 : Sheaf (ModuleCat.{w} R) X} (e : hF.homologyZeroSheaf ≅ 𝒮) :
    F ⋙ homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℤ) 0 ≅ 𝒮.presheaf.toKPresheaf :=
  eqToIso hF.homologyZeroKSheaf_obj.symm ≪≫
    (ObjectProperty.ι _).mapIso
      (((sheafEquivKSheaf _ _).counitIso.app hF.homologyZeroKSheaf).symm ≪≫
        (sheafEquivKSheaf _ _).functor.mapIso (eqToIso hF.homologyZeroSheaf_def.symm ≪≫ e)) ≪≫
    eqToIso (sheafEquivKSheaf_functor_obj_obj _ _ _)

lemma homologyZeroIsoOfSheafIso_def {𝒮 : Sheaf (ModuleCat.{w} R) X}
    (e : hF.homologyZeroSheaf ≅ 𝒮) :
    hF.homologyZeroIsoOfSheafIso e =
      eqToIso hF.homologyZeroKSheaf_obj.symm ≪≫
        (ObjectProperty.ι _).mapIso
          (((sheafEquivKSheaf _ _).counitIso.app hF.homologyZeroKSheaf).symm ≪≫
            (sheafEquivKSheaf _ _).functor.mapIso
              (eqToIso hF.homologyZeroSheaf_def.symm ≪≫ e)) ≪≫
        eqToIso (sheafEquivKSheaf_functor_obj_obj _ _ _) :=
  (rfl)

section Map

variable {G : KPresheaf (CochainComplex (ModuleCat.{w} R) ℤ) X} (hG : G.IsPure)

/-- The morphism of K-sheaves `hF.homologyZeroKSheaf ⟶ hG.homologyZeroKSheaf` induced on the
cohomology in degree `0` by a morphism `φ : F ⟶ G` of pure K-presheaves of cochain complexes. -/
def homologyZeroKSheafMap (φ : F ⟶ G) : hF.homologyZeroKSheaf ⟶ hG.homologyZeroKSheaf :=
  ObjectProperty.homMk (Functor.whiskerRight φ (homologyFunctor _ (ComplexShape.up ℤ) 0))

/-- The morphism of K-presheaves underlying `hF.homologyZeroKSheafMap hG φ` is `φ` followed by
the cohomology in degree `0`. -/
lemma homologyZeroKSheafMap_hom (φ : F ⟶ G) :
    (hF.homologyZeroKSheafMap hG φ).hom =
      eqToHom hF.homologyZeroKSheaf_obj ≫
        Functor.whiskerRight φ (homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℤ) 0) ≫
        eqToHom hG.homologyZeroKSheaf_obj.symm :=
  -- the K-presheaves agree by definition, so the `eqToHom` are identities
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The component at `K` of `hF.homologyZeroKSheafMap hG φ` is the map induced by `φ` on the
cohomology in degree `0` of the complexes on `K`. -/
@[simp]
lemma homologyZeroKSheafMap_hom_app (φ : F ⟶ G) (K : (Compacts X)ᵒᵖ) :
    (hF.homologyZeroKSheafMap hG φ).hom.app K =
      eqToHom (Functor.congr_obj hF.homologyZeroKSheaf_obj K) ≫ homologyMap (φ.app K) 0 ≫
        eqToHom (Functor.congr_obj hG.homologyZeroKSheaf_obj K).symm := by
  rw [homologyZeroKSheafMap_hom, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app,
    Functor.whiskerRight_app, homologyFunctor_map]

/-- `homologyZeroKSheafMap` sends the identity to the identity. -/
@[simp]
lemma homologyZeroKSheafMap_id : hF.homologyZeroKSheafMap hF (𝟙 F) = 𝟙 _ := by
  ext1
  simp [homologyZeroKSheafMap_hom]

/-- `homologyZeroKSheafMap` sends a composition to the composition. The composite of the two maps
is on the left, where the purity `hG` of the middle K-presheaf appears, so that `simp` can merge
such composites. -/
@[reassoc (attr := simp)]
lemma homologyZeroKSheafMap_comp {H : KPresheaf (CochainComplex (ModuleCat.{w} R) ℤ) X}
    (hH : H.IsPure) (φ : F ⟶ G) (ψ : G ⟶ H) :
    hF.homologyZeroKSheafMap hG φ ≫ hG.homologyZeroKSheafMap hH ψ =
      hF.homologyZeroKSheafMap hH (φ ≫ ψ) := by
  ext1
  simp [homologyZeroKSheafMap_hom]

/-- The morphism of sheaves `hF.homologyZeroSheaf ⟶ hG.homologyZeroSheaf` induced on the
cohomology in degree `0` by a morphism `φ : F ⟶ G` of pure K-presheaves of cochain complexes: the
image of `hF.homologyZeroKSheafMap hG φ` under the equivalence of K-sheaves and sheaves. -/
def homologyZeroSheafMap (φ : F ⟶ G) : hF.homologyZeroSheaf ⟶ hG.homologyZeroSheaf :=
  (sheafEquivKSheaf (ModuleCat.{w} R) X).inverse.map (hF.homologyZeroKSheafMap hG φ)

lemma homologyZeroSheafMap_def (φ : F ⟶ G) :
    hF.homologyZeroSheafMap hG φ =
      eqToHom hF.homologyZeroSheaf_def ≫
        (sheafEquivKSheaf (ModuleCat.{w} R) X).inverse.map (hF.homologyZeroKSheafMap hG φ) ≫
        eqToHom hG.homologyZeroSheaf_def.symm :=
  -- the sheaves agree by definition, so the `eqToHom` are identities
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- `homologyZeroSheafMap` sends the identity to the identity. -/
@[simp]
lemma homologyZeroSheafMap_id : hF.homologyZeroSheafMap hF (𝟙 F) = 𝟙 _ := by
  simp [homologyZeroSheafMap_def]

/-- `homologyZeroSheafMap` sends a composition to the composition. The composite of the two maps
is on the left, where the purity `hG` of the middle K-presheaf appears, so that `simp` can merge
such composites. -/
@[reassoc (attr := simp)]
lemma homologyZeroSheafMap_comp {H : KPresheaf (CochainComplex (ModuleCat.{w} R) ℤ) X}
    (hH : H.IsPure) (φ : F ⟶ G) (ψ : G ⟶ H) :
    hF.homologyZeroSheafMap hG φ ≫ hG.homologyZeroSheafMap hH ψ =
      hF.homologyZeroSheafMap hH (φ ≫ ψ) := by
  rw [homologyZeroSheafMap_def, homologyZeroSheafMap_def, homologyZeroSheafMap_def,
    ← homologyZeroKSheafMap_comp hF hG hH, Functor.map_comp]
  simp

/-- The isomorphisms `homologyZeroSheafStalkIso` are natural: on the stalks at `x`,
`hF.homologyZeroSheafMap hG φ` is the map induced by `φ` on the cohomology in degree `0` of the
complexes on `{x}`. -/
@[reassoc]
lemma homologyZeroSheafStalkIso_hom_naturality (φ : F ⟶ G) (x : X) :
    (Presheaf.stalkFunctor _ x).map (hF.homologyZeroSheafMap hG φ).hom ≫
        (hG.homologyZeroSheafStalkIso x).hom =
      (hF.homologyZeroSheafStalkIso x).hom ≫ homologyMap (φ.app (op {x})) 0 :=
  KSheaf.sheafStalkIso_hom_naturality (hF.homologyZeroKSheafMap hG φ) x

/-- The isomorphisms `homologyZeroIsoOfSheafIso` are natural: let `φ : F ⟶ G` be a morphism of
pure K-presheaves, `e : hF.homologyZeroSheaf ≅ 𝒮` and `e' : hG.homologyZeroSheaf ≅ 𝒮'`
isomorphisms of sheaves, and `g : 𝒮 ⟶ 𝒮'` a morphism of sheaves that `e` and `e'` carry to
`hF.homologyZeroSheafMap hG φ`. Then `homologyZeroIsoOfSheafIso` carries the map induced by `φ`
on the cohomology in degree `0` to the morphism of K-presheaves of `g`. -/
lemma homologyZeroIsoOfSheafIso_hom_naturality {𝒮 𝒮' : Sheaf (ModuleCat.{w} R) X}
    (e : hF.homologyZeroSheaf ≅ 𝒮) (e' : hG.homologyZeroSheaf ≅ 𝒮') (φ : F ⟶ G) (g : 𝒮 ⟶ 𝒮')
    (h : hF.homologyZeroSheafMap hG φ ≫ e'.hom = e.hom ≫ g) :
    Functor.whiskerRight φ (homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℤ) 0) ≫
        (hG.homologyZeroIsoOfSheafIso e').hom =
      (hF.homologyZeroIsoOfSheafIso e).hom ≫ Presheaf.toKPresheafFunctor.map g.hom := by
  -- the square of K-sheaves behind the claim, by naturality of the counit of the equivalence;
  -- the `eqToHom` are those of `homologyZeroIsoOfSheafIso`, and are identities
  have key : hF.homologyZeroKSheafMap hG φ ≫
      (sheafEquivKSheaf _ _).counitIso.inv.app hG.homologyZeroKSheaf ≫
        (sheafEquivKSheaf _ _).functor.map (eqToHom hG.homologyZeroSheaf_def.symm ≫ e'.hom) =
      (sheafEquivKSheaf _ _).counitIso.inv.app hF.homologyZeroKSheaf ≫
        (sheafEquivKSheaf _ _).functor.map (eqToHom hF.homologyZeroSheaf_def.symm ≫ e.hom) ≫
        (sheafEquivKSheaf _ _).functor.map g := by
    have n := (sheafEquivKSheaf _ _).counitIso.inv.naturality (hF.homologyZeroKSheafMap hG φ)
    have m : (sheafEquivKSheaf _ _).functor.map (hF.homologyZeroSheafMap hG φ) ≫
        (sheafEquivKSheaf _ _).functor.map e'.hom =
        (sheafEquivKSheaf _ _).functor.map e.hom ≫ (sheafEquivKSheaf _ _).functor.map g := by
      rw [← Functor.map_comp, ← Functor.map_comp, h]
    exact ((reassoc_of% n) ((sheafEquivKSheaf _ _).functor.map e'.hom)).trans
      (congrArg (_ ≫ ·) m)
  have := congrArg (fun ψ ↦ ψ.hom) key
  simp only [homologyZeroIsoOfSheafIso_def] at this ⊢
  -- both sides now differ only by `eqToHom` along equations that hold by definition
  exact this

/-- A criterion on stalks for the hypothesis of `homologyZeroIsoOfSheafIso_hom_naturality`: let
`φ : F ⟶ G` be a morphism of pure K-presheaves, `e : hF.homologyZeroSheaf ≅ 𝒮` and
`e' : hG.homologyZeroSheaf ≅ 𝒮'` isomorphisms of sheaves, and `g : 𝒮 ⟶ 𝒮'`. If at every point
`x` the map on stalks of `g`, read through `e`, `e'` and `homologyZeroSheafStalkIso`, is the map
induced by `φ` on the cohomology in degree `0` of the complexes on `{x}`, then `e` and `e'` carry
`hF.homologyZeroSheafMap hG φ` to `g`. -/
lemma homologyZeroSheafMap_comp_hom_eq_of_stalk {𝒮 𝒮' : Sheaf (ModuleCat.{w} R) X}
    (e : hF.homologyZeroSheaf ≅ 𝒮) (e' : hG.homologyZeroSheaf ≅ 𝒮') (φ : F ⟶ G) (g : 𝒮 ⟶ 𝒮')
    (h : ∀ x : X, homologyMap (φ.app (op {x})) 0 ≫ (hG.homologyZeroSheafStalkIso x).inv ≫
        (Presheaf.stalkFunctor _ x).map e'.hom.hom =
      (hF.homologyZeroSheafStalkIso x).inv ≫ (Presheaf.stalkFunctor _ x).map e.hom.hom ≫
        (Presheaf.stalkFunctor _ x).map g.hom) :
    hF.homologyZeroSheafMap hG φ ≫ e'.hom = e.hom ≫ g := by
  refine Sheaf.hom_ext_of_stalkFunctor_map fun x ↦ ?_
  have h' : (hF.homologyZeroSheafStalkIso x).inv ≫
      (Presheaf.stalkFunctor _ x).map (hF.homologyZeroSheafMap hG φ).hom =
      homologyMap (φ.app (op {x})) 0 ≫ (hG.homologyZeroSheafStalkIso x).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
      homologyZeroSheafStalkIso_hom_naturality]
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    Functor.map_comp, Functor.map_comp, ← cancel_epi (hF.homologyZeroSheafStalkIso x).inv,
    reassoc_of% h']
  exact h x

/-- The criterion `homologyZeroSheafMap_comp_hom_eq_of_stalk` when `𝒮` has zero stalks off a set
`U`: it is then enough to compare the maps on stalks at the points of `U`. -/
lemma homologyZeroSheafMap_comp_hom_eq_of_stalk_of_isZero {𝒮 𝒮' : Sheaf (ModuleCat.{w} R) X}
    (e : hF.homologyZeroSheaf ≅ 𝒮) (e' : hG.homologyZeroSheaf ≅ 𝒮') (φ : F ⟶ G) (g : 𝒮 ⟶ 𝒮')
    (U : Set X) (hU : ∀ x ∉ U, IsZero (𝒮.presheaf.stalk x))
    (h : ∀ x ∈ U, homologyMap (φ.app (op {x})) 0 ≫ (hG.homologyZeroSheafStalkIso x).inv ≫
        (Presheaf.stalkFunctor _ x).map e'.hom.hom =
      (hF.homologyZeroSheafStalkIso x).inv ≫ (Presheaf.stalkFunctor _ x).map e.hom.hom ≫
        (Presheaf.stalkFunctor _ x).map g.hom) :
    hF.homologyZeroSheafMap hG φ ≫ e'.hom = e.hom ≫ g := by
  refine hF.homologyZeroSheafMap_comp_hom_eq_of_stalk hG e e' φ g fun x ↦ ?_
  by_cases hx : x ∈ U
  · exact h x hx
  · exact ((hF.isZero_stalk_homologyZeroSheaf_iff x).1
      (((Presheaf.stalkFunctor _ x).mapIso ((sheafToPresheaf _ _).mapIso e)).isZero_iff.2
        (hU x hx))).eq_of_src _ _

end Map

end TopCat.KPresheaf.IsPure

end
