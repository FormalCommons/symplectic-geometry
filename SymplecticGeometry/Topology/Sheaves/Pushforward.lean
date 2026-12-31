/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Topology.Sheaves.Functors
import Mathlib.CategoryTheory.Sites.Equivalence
import SymplecticGeometry.CategoryTheory.ConcreteCategory.EqToHom
import SymplecticGeometry.Topology.Sheaves.SheafCondition.Sites
import TauCeti.CategoryTheory.Sites.Continuous
import TauCeti.CategoryTheory.Thin
import TauCeti.Topology.Sheaves.Homeomorph

/-!
# Sections of the pushforward of a sheaf

For a continuous map `f : X ⟶ Y` and a sheaf `F` on `X`, the sections of the pushforward `f_* F`
over an open set `U` of `Y` are, by definition, the sections of `F` over `f⁻¹ U`. This file names
that identification, and that of the underlying presheaves, so that statements which mix the two
objects typecheck without unfolding `TopCat.Sheaf.pushforward`. Through it, it also gives the
identifications of pushforwards along equal maps, along the identity, and along a composite.

## Main declarations

* `TopCat.Sheaf.pushforwardObjObjIso`: the identification of the sections of `f_* F` over `U` with
  those of `F` over `f⁻¹ U`, whose two components are identities
  (`TopCat.Sheaf.pushforwardObjObjIso_hom_def`, `TopCat.Sheaf.pushforwardObjObjIso_inv_def`), its
  equation form (`TopCat.Sheaf.pushforward_obj_obj_obj`), which can serve as the proof of an
  `eqToHom` and so merges with other `eqToHom`s under `eqToHom_trans_assoc`, the
  identification and its inverse as `eqToHom`s
  (`TopCat.Sheaf.pushforwardObjObjIso_hom_eq_eqToHom`,
  `TopCat.Sheaf.pushforwardObjObjIso_inv_eq_eqToHom`), and its naturality
  in `U` (`TopCat.Sheaf.pushforwardObjObjIso_hom_naturality`, on sections
  `TopCat.Sheaf.eqToHom_pushforward_obj_obj_obj_pushforward_obj_obj_map_apply`, in inverse form
  `TopCat.Sheaf.pushforward_obj_obj_map_eqToHom_pushforward_obj_obj_obj_symm_apply`, for the
  restrictions of one section of `F` over a larger open
  `TopCat.Sheaf.pushforward_obj_obj_map_eqToHom_pushforward_obj_obj_obj_symm_map_apply`, and for
  their images under a morphism into `f_* F`
  `TopCat.Sheaf.hom_app_map_eq_eqToHom_pushforward_obj_obj_obj_symm_map`) and in the sheaf
  (`TopCat.Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom`), with its form for a
  morphism of sheaves made by `ObjectProperty.homMk` from a morphism of presheaves into the
  presheaf pushforward (`TopCat.Sheaf.homMk_hom_app_comp_pushforwardObjObjIso_hom`), and for one
  made from such a morphism composed with the inverse of `TopCat.Sheaf.pushforwardObjIso`
  (`TopCat.Sheaf.homMk_comp_pushforwardObjIso_inv_hom_app_comp_pushforwardObjObjIso_hom`).
* `TopCat.Sheaf.pushforwardObjIso`: the identification of the underlying presheaf of `f_* F` with
  the pushforward of the underlying presheaf of `F`.
* `TopCat.Sheaf.isZero_pushforward_obj_of_isEmpty`: the pushforward along a map out of an empty
  space is a zero object.
* `TopCat.Sheaf.preservesLimitsOfShape_pushforward`: the pushforward functor preserves the
  limits of every shape that the category of values has. It is Tau Ceti's instance
  `CategoryTheory.Functor.preservesLimitsOfShape_sheafPushforwardContinuous`, which instance
  search does not find through the definition of `TopCat.Sheaf.pushforward`.
  `TopCat.Sheaf.preservesFiniteLimits_pushforward` and `TopCat.Sheaf.additive_pushforward` reach
  Tau Ceti's unnamed instances on `CategoryTheory.Functor.sheafPushforwardContinuous` for finite
  limits and for additivity in the same way. `TopCat.Sheaf.preservesLimitsOfSize_pushforward`,
  for all limits of a given size, has no Tau Ceti counterpart and is built from
  `TopCat.Sheaf.preservesLimitsOfShape_pushforward`. These four are stated for spaces written
  `TopCat.of X` and `TopCat.of Y`, so that instance search finds them for every space.
* `TopCat.Sheaf.pushforwardEq` and `TopCat.Sheaf.pushforwardComp`: the natural isomorphisms
  `f_* ≅ g_*` for `f = g` and `(f ≫ g)_* ≅ g_* ∘ f_*` of pushforward functors, given by
  Mathlib's `CategoryTheory.Functor.sheafPushforwardContinuousIso` and
  `CategoryTheory.Functor.sheafPushforwardContinuousComp'`; and `TopCat.Sheaf.pushforwardId`, the
  natural isomorphism `(𝟙 X)_* ≅ 𝟭`, given by Mathlib's
  `CategoryTheory.Functor.sheafPushforwardContinuousId'`. They are sheaf versions of Mathlib's
  `TopCat.Presheaf.pushforwardEq`, `TopCat.Presheaf.Pushforward.comp` and
  `TopCat.Presheaf.Pushforward.id`. Their components, read through
  `TopCat.Sheaf.pushforwardObjObjIso`, are restrictions of the sheaf; unlike Mathlib's component
  lemmas, these statements typecheck without unfolding `TopCat.Sheaf.pushforward`. At a sheaf, the
  two components of `TopCat.Sheaf.pushforwardComp` are identities of presheaves:
  `TopCat.Sheaf.pushforwardComp_hom_app_hom_eq_id` and
  `TopCat.Sheaf.pushforwardComp_inv_app_hom_eq_id`. At a sheaf, the components of both
  isomorphisms are `eqToHom`s of equalities of sheaves (`TopCat.Sheaf.pushforwardEq_hom_app`,
  `TopCat.Sheaf.pushforwardEq_inv_app`, `TopCat.Sheaf.pushforwardComp_hom_app` and
  `TopCat.Sheaf.pushforwardComp_inv_app`).
* `TopCat.Sheaf.pushforwardCompIsoOfEq`: for continuous maps with `f ≫ g = k`, the natural
  isomorphism `g_* ∘ f_* ≅ k_*`, built from `TopCat.Sheaf.pushforwardComp` and
  `TopCat.Sheaf.pushforwardEq`; its components, read through
  `TopCat.Sheaf.pushforwardObjObjIso`, are restrictions. At a sheaf, its components are
  `eqToHom`s (`TopCat.Sheaf.pushforwardCompIsoOfEq_hom_app` and
  `TopCat.Sheaf.pushforwardCompIsoOfEq_inv_app`), by those of its two pieces. For
  `f' ≫ g = f ≫ g` with `f = f'`, its inverse is `TopCat.Sheaf.pushforwardComp` followed by
  `g_*` of `TopCat.Sheaf.pushforwardEq`
  (`TopCat.Sheaf.pushforwardComp_hom_app_comp_map_pushforwardEq_hom_app`).
* `TopCat.Sheaf.pushforwardCompPushforwardIso`: for a commutative square
  `f₁ ≫ g₁ = f₂ ≫ g₂` of continuous maps, the natural isomorphism between the composites
  `g₁_* ∘ f₁_*` and `g₂_* ∘ f₂_*` of pushforward functors, built from
  `TopCat.Sheaf.pushforwardCompIsoOfEq` and `TopCat.Sheaf.pushforwardComp`; its components, read
  through `TopCat.Sheaf.pushforwardObjObjIso`, are restrictions. For the square
  `𝟙 X ≫ g = g ≫ 𝟙 Y` it agrees with `TopCat.Sheaf.pushforwardId`, by
  `TopCat.Sheaf.pushforward_map_pushforwardId_inv_app_comp_pushforwardCompPushforwardIso_hom_app`.
  At a sheaf, it is the `eqToHom` of the equality of the two iterated pushforwards
  (`TopCat.Sheaf.pushforwardCompPushforwardIso_hom_app`).
* `TopCat.Sheaf.sheafEquivOfIso`: the equivalence of sheaf categories given by an isomorphism of
  spaces, the sheaf version of Mathlib's `TopCat.Presheaf.presheafEquivOfIso`. Its functor is the
  pushforward (`TopCat.Sheaf.sheafEquivOfIso_functor`), which is therefore an equivalence, and
  its inverse the pushforward along the inverse (`TopCat.Sheaf.sheafEquivOfIso_inverse`). It is
  Mathlib's `CategoryTheory.Equivalence.sheafCongr` for the equivalence of the categories of open
  subsets given by the homeomorphism, which Tau Ceti's instance
  `Homeomorph.opensCongr_isDenseSubsite` makes available.
* `TopCat.Sheaf.isRightAdjoint_pushforward`: the pushforward is a right adjoint. It is Mathlib's
  instance, from `TopCat.Sheaf.pullbackPushforwardAdjunction`, stated like
  `TopCat.Sheaf.isEquivalence_pushforward_of_isIso` for spaces written `TopCat.of X` and
  `TopCat.of Y`. Instance search does not try an instance stated for `X Y : TopCat` at such a
  space, since its key records the carrier of a space as a projection, which reduces away there.
-/

public section

open CategoryTheory TopologicalSpace Opposite

universe w w' u

namespace TopCat.Sheaf

section Pushforward

variable {C : Type*} [Category* C] {X Y : TopCat.{u}}

/-- The sections of the pushforward `f_* F` of a sheaf over `U` are the sections of `F` over
`f⁻¹ U`. The two objects are equal by definition; the isomorphism names the identification, so
that statements that mix them typecheck without unfolding `TopCat.Sheaf.pushforward`. Its
equation form is `pushforward_obj_obj_obj`, whose `eqToHom`s merge with others under
`eqToHom_trans` and `eqToHom_trans_assoc`. -/
def pushforwardObjObjIso (f : X ⟶ Y) (F : X.Sheaf C) (U : Opens Y) :
    ((pushforward C f).obj F).obj.obj (op U) ≅ F.obj.obj (op ((Opens.map f).obj U)) :=
  Iso.refl _

/-- The identification `pushforwardObjObjIso` is the identity of the sections of `F` over
`f⁻¹ U`. -/
theorem pushforwardObjObjIso_hom_def (f : X ⟶ Y) (F : X.Sheaf C) (U : Opens Y) :
    (pushforwardObjObjIso f F U).hom = 𝟙 (F.obj.obj (op ((Opens.map f).obj U))) := (rfl)

/-- The inverse of the identification `pushforwardObjObjIso` is the identity of the sections of
`F` over `f⁻¹ U`. -/
theorem pushforwardObjObjIso_inv_def (f : X ⟶ Y) (F : X.Sheaf C) (U : Opens Y) :
    (pushforwardObjObjIso f F U).inv = 𝟙 (F.obj.obj (op ((Opens.map f).obj U))) := (rfl)

/-- The sections of the pushforward `f_* F` of a sheaf over `U` are the sections of `F` over
`f⁻¹ U`: the identification `pushforwardObjObjIso` as an equation. A plain `simp` proves it from
Mathlib's `TopCat.Sheaf.pushforward_obj_val` and `TopCat.Presheaf.pushforward_obj_obj`; stated as
one lemma, it serves as the proof of an `eqToHom` without unfolding `TopCat.Sheaf.pushforward` at
instance transparency. -/
theorem pushforward_obj_obj_obj (f : X ⟶ Y) (F : X.Sheaf C) (U : Opens Y) :
    ((pushforward C f).obj F).obj.obj (op U) = F.obj.obj (op ((Opens.map f).obj U)) :=
  (rfl)

/-- The identification `pushforwardObjObjIso` is the `eqToHom` of its equation form
`pushforward_obj_obj_obj`. In this form, its composites with other `eqToHom`s merge under
`eqToHom_trans`, without unfolding `TopCat.Sheaf.pushforward` to cancel identities. -/
theorem pushforwardObjObjIso_hom_eq_eqToHom (f : X ⟶ Y) (F : X.Sheaf C) (U : Opens Y) :
    (pushforwardObjObjIso f F U).hom = eqToHom (pushforward_obj_obj_obj f F U) :=
  (eqToHom_refl _ _).symm

/-- The inverse of the identification `pushforwardObjObjIso` is the `eqToHom` of the reverse of
its equation form `pushforward_obj_obj_obj`. -/
theorem pushforwardObjObjIso_inv_eq_eqToHom (f : X ⟶ Y) (F : X.Sheaf C) (U : Opens Y) :
    (pushforwardObjObjIso f F U).inv = eqToHom (pushforward_obj_obj_obj f F U).symm :=
  (eqToHom_refl _ _).symm

/-- The `eqToHom` of `pushforward_obj_obj_obj` is an identity: followed by a morphism `g` out of
the sections of `F` over `f⁻¹ U`, it gives `g`, now read as a morphism out of the sections of
`f_* F` over `U`. -/
theorem eqToHom_pushforward_obj_obj_obj_comp (f : X ⟶ Y) (F : X.Sheaf C) (U : Opens Y) {Z : C}
    (g : F.obj.obj (op ((Opens.map f).obj U)) ⟶ Z) :
    eqToHom (pushforward_obj_obj_obj f F U) ≫ g = g :=
  (eq_whisker (eqToHom_refl _ _) g).trans (Category.id_comp g)

/-- The `eqToHom` of `pushforward_obj_obj_obj`, read from the sections of `F` over `f⁻¹ U` to those
of `f_* F` over `U`, is an identity: after a morphism `g` into the sections of `F` over `f⁻¹ U`, it
gives `g`, now read as a morphism into the sections of `f_* F` over `U`. -/
theorem comp_eqToHom_pushforward_obj_obj_obj_symm (f : X ⟶ Y) (F : X.Sheaf C) (U : Opens Y)
    {Z : C} (g : Z ⟶ F.obj.obj (op ((Opens.map f).obj U))) :
    g ≫ eqToHom (pushforward_obj_obj_obj f F U).symm = g :=
  (whisker_eq g (eqToHom_refl _ _)).trans (Category.comp_id g)

/-- In a concrete category, the `eqToHom` of `pushforward_obj_obj_obj` acts as the identity on
sections: it sends a section `s` of `f_* F` over `U` to `s`, now read as a section of `F` over
`f⁻¹ U`. -/
-- Not `@[simp]`: the right side has the type of the left only by unfolding
-- `TopCat.Sheaf.pushforward`, as for `Opens.eqToHom_sheafRestrict_obj_obj_obj'_apply`.
theorem eqToHom_pushforward_obj_obj_obj_apply {A : Type*} [Category* A] {FA : A → A → Type*}
    {CA : A → Type*} [∀ Z Z', FunLike (FA Z Z') (CA Z) (CA Z')] [ConcreteCategory A FA]
    (f : X ⟶ Y) (F : X.Sheaf A) (U : Opens Y)
    (s : ToType (((pushforward A f).obj F).obj.obj (op U))) :
    eqToHom (pushforward_obj_obj_obj f F U) s = s :=
  eqToHom_apply_self _ s

/-- The underlying presheaf of the pushforward `f_* F` of a sheaf is the pushforward of the
underlying presheaf of `F`. The two are equal by definition; the isomorphism names the
identification, so that a morphism into the sheaf `f_* F` can be composed into a morphism of
presheaves into `f_* F.obj` without unfolding `TopCat.Sheaf.pushforward`. -/
def pushforwardObjIso (f : X ⟶ Y) (F : X.Sheaf C) :
    ((pushforward C f).obj F).obj ≅ (Presheaf.pushforward C f).obj F.obj :=
  Iso.refl _

/-- The identification `pushforwardObjIso` is the identity of the presheaf `f_* F.obj`. -/
theorem pushforwardObjIso_hom_def (f : X ⟶ Y) (F : X.Sheaf C) :
    (pushforwardObjIso f F).hom = 𝟙 ((Presheaf.pushforward C f).obj F.obj) := (rfl)

/-- The inverse of the identification `pushforwardObjIso` is the identity of the presheaf
`f_* F.obj`. -/
theorem pushforwardObjIso_inv_def (f : X ⟶ Y) (F : X.Sheaf C) :
    (pushforwardObjIso f F).inv = 𝟙 ((Presheaf.pushforward C f).obj F.obj) := (rfl)

/-- On sections over `U`, the identification `TopCat.Sheaf.pushforwardObjIso` is
`TopCat.Sheaf.pushforwardObjObjIso`. -/
theorem pushforwardObjIso_hom_app (f : X ⟶ Y) (F : X.Sheaf C) (U : Opens Y) :
    (pushforwardObjIso f F).hom.app (op U) = (pushforwardObjObjIso f F U).hom :=
  (rfl)

/-- The identification of the sections of `f_* F` over `U` with those of `F` over `f⁻¹ U` is
natural: it takes the restriction maps of `f_* F` to those of `F`. -/
@[reassoc]
theorem pushforwardObjObjIso_hom_naturality (f : X ⟶ Y) (F : X.Sheaf C) {U V : Opens Y}
    (i : op U ⟶ op V) :
    ((pushforward C f).obj F).obj.map i ≫ (pushforwardObjObjIso f F V).hom =
      (pushforwardObjObjIso f F U).hom ≫ F.obj.map ((Opens.map f).op.map i) := by
  simp [pushforwardObjObjIso_hom_def]

/-- In a concrete category, through the `eqToHom`s of `pushforward_obj_obj_obj`, the restriction
map of `f_* F` along an inclusion `U ⟶ V` acts on sections as the restriction map of `F` along the
inclusion `f⁻¹ U ⟶ f⁻¹ V`. -/
theorem eqToHom_pushforward_obj_obj_obj_pushforward_obj_obj_map_apply {A : Type*} [Category* A]
    {FA : A → A → Type*} {CA : A → Type*} [∀ Z Z', FunLike (FA Z Z') (CA Z) (CA Z')]
    [ConcreteCategory A FA] (f : X ⟶ Y) (F : X.Sheaf A) {U V : Opens Y} (i : U ⟶ V)
    (s : ToType (((pushforward A f).obj F).obj.obj (op V))) :
    eqToHom (pushforward_obj_obj_obj f F U) (((pushforward A f).obj F).obj.map i.op s) =
      F.obj.map ((Opens.map f).map i).op (eqToHom (pushforward_obj_obj_obj f F V) s) := by
  simpa only [ConcreteCategory.comp_apply, pushforwardObjObjIso_hom_eq_eqToHom, Functor.op_map,
    Quiver.Hom.unop_op] using
    ConcreteCategory.congr_hom (pushforwardObjObjIso_hom_naturality f F i.op) s

/-- The inverse form of
`TopCat.Sheaf.eqToHom_pushforward_obj_obj_obj_pushforward_obj_obj_map_apply`: a section `s` of `F`
over `f⁻¹ V`, read as a section of `f_* F` over `V` and restricted along an inclusion `U ⟶ V`, is
the restriction of `s` to `f⁻¹ U`, read as a section of `f_* F` over `U`. -/
theorem pushforward_obj_obj_map_eqToHom_pushforward_obj_obj_obj_symm_apply {A : Type*}
    [Category* A] {FA : A → A → Type*} {CA : A → Type*} [∀ Z Z', FunLike (FA Z Z') (CA Z) (CA Z')]
    [ConcreteCategory A FA] (f : X ⟶ Y) (F : X.Sheaf A) {U V : Opens Y} (i : U ⟶ V)
    (s : ToType (F.obj.obj (op ((Opens.map f).obj V)))) :
    ((pushforward A f).obj F).obj.map i.op (eqToHom (pushforward_obj_obj_obj f F V).symm s) =
      eqToHom (pushforward_obj_obj_obj f F U).symm (F.obj.map ((Opens.map f).map i).op s) := by
  refine (eqToHom_symm_eqToHom_apply (pushforward_obj_obj_obj f F U) _).symm.trans
    (congrArg _ ?_)
  rw [eqToHom_pushforward_obj_obj_obj_pushforward_obj_obj_map_apply, eqToHom_eqToHom_apply,
    eqToHom_apply_self]

/-- Let `t` be a section of `F` over an open `O` of `X` that contains `f⁻¹ V`. Read as a section of
`f_* F` over `V`, the restriction of `t` to `f⁻¹ V` restricts along an inclusion `U ⟶ V` to the
restriction of `t` to `f⁻¹ U`, read as a section of `f_* F` over `U`. For `O = ⊤`, `t` is a global
section of `F`. -/
theorem pushforward_obj_obj_map_eqToHom_pushforward_obj_obj_obj_symm_map_apply {A : Type*}
    [Category* A] {FA : A → A → Type*} {CA : A → Type*} [∀ Z Z', FunLike (FA Z Z') (CA Z) (CA Z')]
    [ConcreteCategory A FA] (f : X ⟶ Y) (F : X.Sheaf A) {U V : Opens Y} (i : U ⟶ V) {O : Opens X}
    (hV : (Opens.map f).obj V ≤ O) (t : ToType (F.obj.obj (op O))) :
    ((pushforward A f).obj F).obj.map i.op
        (eqToHom (pushforward_obj_obj_obj f F V).symm (F.obj.map (homOfLE hV).op t)) =
      eqToHom (pushforward_obj_obj_obj f F U).symm
        (F.obj.map (homOfLE (((Opens.map f).map i).le.trans hV)).op t) := by
  rw [pushforward_obj_obj_map_eqToHom_pushforward_obj_obj_obj_symm_apply, Functor.map_map_apply]

/-- Let `α : P ⟶ f_* F` be a morphism of sheaves, `s` a section of `P` over `V`, and `t` a section
of `F` over an open `O` of `X` that contains `f⁻¹ V`. If `α` sends `s` to the restriction of `t` to
`f⁻¹ V`, read as a section of `f_* F`, then for each inclusion `U ⟶ V`, it sends the restriction
of `s` to `U` to the restriction of `t` to `f⁻¹ U`, read as a section of `f_* F`. -/
theorem hom_app_map_eq_eqToHom_pushforward_obj_obj_obj_symm_map {A : Type*}
    [Category* A] {FA : A → A → Type*} {CA : A → Type*} [∀ Z Z', FunLike (FA Z Z') (CA Z) (CA Z')]
    [ConcreteCategory A FA] (f : X ⟶ Y) {P : Y.Sheaf A} {F : X.Sheaf A}
    (α : P ⟶ (pushforward A f).obj F) {U V : Opens Y} (i : U ⟶ V) {O : Opens X}
    (hV : (Opens.map f).obj V ≤ O) (s : ToType (P.obj.obj (op V))) (t : ToType (F.obj.obj (op O)))
    (hs : α.hom.app (op V) s =
      eqToHom (pushforward_obj_obj_obj f F V).symm (F.obj.map (homOfLE hV).op t)) :
    α.hom.app (op U) (P.obj.map i.op s) =
      eqToHom (pushforward_obj_obj_obj f F U).symm
        (F.obj.map (homOfLE (((Opens.map f).map i).le.trans hV)).op t) := by
  rw [NatTrans.naturality_apply, hs,
    pushforward_obj_obj_map_eqToHom_pushforward_obj_obj_obj_symm_map_apply]

/-- The identification `TopCat.Sheaf.pushforwardObjObjIso` is natural in the sheaf: it takes the
component over `U` of the pushforward of a morphism `α` to the component of `α` over `f⁻¹ U`. -/
@[reassoc]
theorem pushforward_map_hom_app_comp_pushforwardObjObjIso_hom (f : X ⟶ Y) {F F' : X.Sheaf C}
    (α : F ⟶ F') (U : Opens Y) :
    ((pushforward C f).map α).hom.app (op U) ≫ (pushforwardObjObjIso f F' U).hom =
      (pushforwardObjObjIso f F U).hom ≫ α.hom.app (op ((Opens.map f).obj U)) :=
  -- both sides are the component of `α` over `f⁻¹ U`, up to identities that hold only after
  -- unfolding the pushforward
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- The inverse form of `TopCat.Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom`: a
section of `F` over `f⁻¹ U`, read as a section of `f_* F` over `U` and mapped by the pushforward
of `α`, is its image under the component of `α` over `f⁻¹ U`, read in `f_* F'`. -/
@[reassoc]
theorem pushforwardObjObjIso_inv_comp_pushforward_map_hom_app (f : X ⟶ Y) {F F' : X.Sheaf C}
    (α : F ⟶ F') (U : Opens Y) :
    (pushforwardObjObjIso f F U).inv ≫ ((pushforward C f).map α).hom.app (op U) =
      α.hom.app (op ((Opens.map f).obj U)) ≫ (pushforwardObjObjIso f F' U).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← pushforward_map_hom_app_comp_pushforwardObjObjIso_hom,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A morphism of presheaves `α : P ⟶ f_* F` into the presheaf pushforward of a sheaf `F` is a
morphism of sheaves `P ⟶ f_* F` by `ObjectProperty.homMk`; on sections over `U`, read through
`TopCat.Sheaf.pushforwardObjObjIso`, its component is that of `α`. -/
@[reassoc]
theorem homMk_hom_app_comp_pushforwardObjObjIso_hom (f : X ⟶ Y) {P : Y.Sheaf C}
    {F : X.Sheaf C} (α : P.obj ⟶ (Presheaf.pushforward C f).obj F.obj) (U : Opens Y) :
    (ObjectProperty.homMk α : P ⟶ (pushforward C f).obj F).hom.app (op U) ≫
        (pushforwardObjObjIso f F U).hom = α.app (op U) :=
  -- the identification is an identity, and the component of `homMk α` is that of `α`
  Category.comp_id _

/-- A morphism of presheaves `α : P ⟶ f_* F` into the presheaf pushforward of a sheaf `F`,
composed with the inverse of `TopCat.Sheaf.pushforwardObjIso`, is a morphism of sheaves
`P ⟶ f_* F` by `ObjectProperty.homMk`; on sections over `U`, read through
`TopCat.Sheaf.pushforwardObjObjIso`, its component is that of `α`. Unlike
`TopCat.Sheaf.homMk_hom_app_comp_pushforwardObjObjIso_hom`, its statement typechecks without
unfolding `TopCat.Sheaf.pushforward`. -/
@[reassoc]
theorem homMk_comp_pushforwardObjIso_inv_hom_app_comp_pushforwardObjObjIso_hom (f : X ⟶ Y)
    {P : Y.Sheaf C} {F : X.Sheaf C} (α : P.obj ⟶ (Presheaf.pushforward C f).obj F.obj)
    (U : Opens Y) :
    (ObjectProperty.homMk (α ≫ (pushforwardObjIso f F).inv) :
        P ⟶ (pushforward C f).obj F).hom.app (op U) ≫ (pushforwardObjObjIso f F U).hom =
      α.app (op U) := by
  rw [ObjectProperty.homMk_hom, NatTrans.comp_app, Category.assoc, ← pushforwardObjIso_hom_app,
    Iso.inv_hom_id_app, Category.comp_id]

/-- The pushforward of sheaves along a continuous map preserves the limits of every shape that
`C` has, since limits of sheaves are computed on the underlying presheaves. It is Tau Ceti's
`CategoryTheory.Functor.preservesLimitsOfShape_sheafPushforwardContinuous` for
`TopologicalSpace.Opens.map f`, which instance search does not find through the definition of
`TopCat.Sheaf.pushforward`.

The spaces are written `TopCat.of X` and `TopCat.of Y` so that instance search finds this for
any two spaces, as for `TopCat.Sheaf.isEquivalence_pushforward_of_isIso`. At such spaces, the
continuity of `TopologicalSpace.Opens.map f` that Tau Ceti's instance needs is
`TopologicalSpace.Opens.isContinuous_map_of_source_target`. -/
instance preservesLimitsOfShape_pushforward {I : Type*} [Category* I]
    [Limits.HasLimitsOfShape I C] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : TopCat.of X ⟶ TopCat.of Y) :
    Limits.PreservesLimitsOfShape I (pushforward C f) :=
  inferInstanceAs <|
    Limits.PreservesLimitsOfShape I ((Opens.map f).sheafPushforwardContinuous C _ _)

/-- The pushforward of sheaves along a continuous map preserves all limits of size `(w, w')` when
`C` has them, by `TopCat.Sheaf.preservesLimitsOfShape_pushforward`. The spaces are written
`TopCat.of X` and `TopCat.of Y`, as there. -/
instance preservesLimitsOfSize_pushforward [Limits.HasLimitsOfSize.{w, w'} C] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : TopCat.of X ⟶ TopCat.of Y) :
    Limits.PreservesLimitsOfSize.{w, w'} (pushforward C f) where

/-- The pushforward of sheaves along a continuous map preserves finite limits when `C` has them.
It is Tau Ceti's instance on `CategoryTheory.Functor.sheafPushforwardContinuous` in
`TauCeti.CategoryTheory.Sites.Continuous`, for `TopologicalSpace.Opens.map f`. The spaces are
written `TopCat.of X` and `TopCat.of Y`, as in `TopCat.Sheaf.preservesLimitsOfShape_pushforward`.
-/
instance preservesFiniteLimits_pushforward [Limits.HasFiniteLimits C] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : TopCat.of X ⟶ TopCat.of Y) :
    Limits.PreservesFiniteLimits (pushforward C f) :=
  inferInstanceAs <| Limits.PreservesFiniteLimits ((Opens.map f).sheafPushforwardContinuous C _ _)

/-- The pushforward of sheaves along a continuous map is additive when `C` is preadditive. It is
Tau Ceti's instance on `CategoryTheory.Functor.sheafPushforwardContinuous` in
`TauCeti.CategoryTheory.Sites.Continuous`, for `TopologicalSpace.Opens.map f`. The spaces are
written `TopCat.of X` and `TopCat.of Y`, as in `TopCat.Sheaf.preservesLimitsOfShape_pushforward`.
-/
instance additive_pushforward [Preadditive C] {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : TopCat.of X ⟶ TopCat.of Y) : (pushforward C f).Additive :=
  inferInstanceAs ((Opens.map f).sheafPushforwardContinuous C _ _).Additive

variable (C) in
/-- An equality `f = g` of continuous maps identifies the pushforward functors along `f` and `g`,
naturally in the sheaf. It is Mathlib's `CategoryTheory.Functor.sheafPushforwardContinuousIso`
for the isomorphism `TopologicalSpace.Opens.mapIso` of preimage functors; at a sheaf `F`, on
sections over `U`, it is the restriction of `F` along `g⁻¹ U = f⁻¹ U`
(`TopCat.Sheaf.pushforwardEq_hom_app_hom_app_comp_pushforwardObjObjIso_hom`). This is the sheaf
version of Mathlib's `TopCat.Presheaf.pushforwardEq`. -/
def pushforwardEq {f g : X ⟶ Y} (h : f = g) : pushforward C f ≅ pushforward C g :=
  Functor.sheafPushforwardContinuousIso (Opens.mapIso _ _ h) _ _ _

variable (C) in
theorem pushforwardEq_def {f g : X ⟶ Y} (h : f = g) :
    pushforwardEq C h = Functor.sheafPushforwardContinuousIso (Opens.mapIso _ _ h) _ _ _ :=
  (rfl)

/-- On sections over `U`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the identification
`pushforwardEq C h : f_* ≅ g_*` at a sheaf `F` is the restriction of `F` along
`g⁻¹ U = f⁻¹ U`. -/
@[reassoc]
theorem pushforwardEq_hom_app_hom_app_comp_pushforwardObjObjIso_hom {f g : X ⟶ Y} (h : f = g)
    (F : X.Sheaf C) (U : Opens Y) :
    ((pushforwardEq C h).hom.app F).hom.app (op U) ≫ (pushforwardObjObjIso g F U).hom =
      (pushforwardObjObjIso f F U).hom ≫
        F.obj.map (eqToHom (congrArg op (congrArg (fun k ↦ (Opens.map k).obj U) h))) := by
  -- the component is the restriction along `Opens.mapIso`; any two morphisms of opens agree
  have e : ((Opens.mapIso _ _ h).inv.app U).op = eqToHom (by rw [h]) :=
    Subsingleton.elim _ _
  rw [pushforwardEq_def, Functor.sheafPushforwardContinuousIso_hom,
    Functor.sheafPushforwardContinuousNatTrans_app_hom, Functor.whiskerRight_app, NatTrans.op_app,
    e]
  simp [pushforwardObjObjIso_hom_def]

/-- On sections over `U`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the inverse of the
identification `pushforwardEq C h : f_* ≅ g_*` at a sheaf `F` is the restriction of `F` along
`f⁻¹ U = g⁻¹ U`. -/
@[reassoc]
theorem pushforwardEq_inv_app_hom_app_comp_pushforwardObjObjIso_hom {f g : X ⟶ Y} (h : f = g)
    (F : X.Sheaf C) (U : Opens Y) :
    ((pushforwardEq C h).inv.app F).hom.app (op U) ≫ (pushforwardObjObjIso f F U).hom =
      (pushforwardObjObjIso g F U).hom ≫
        F.obj.map (eqToHom (congrArg op (congrArg (fun k ↦ (Opens.map k).obj U) h.symm))) := by
  -- the component is the restriction along `Opens.mapIso`; any two morphisms of opens agree
  have e : ((Opens.mapIso _ _ h).hom.app U).op = eqToHom (by rw [h]) :=
    Subsingleton.elim _ _
  rw [pushforwardEq_def, Functor.sheafPushforwardContinuousIso_inv,
    Functor.sheafPushforwardContinuousNatTrans_app_hom, Functor.whiskerRight_app, NatTrans.op_app,
    e]
  simp [pushforwardObjObjIso_hom_def]

/-- At a sheaf `F`, the identification `pushforwardEq C h : f_* ≅ g_*` is the `eqToHom` of the
equality `f_* F = g_* F` given by `h : f = g`. -/
theorem pushforwardEq_hom_app {f g : X ⟶ Y} (h : f = g) (F : X.Sheaf C) :
    (pushforwardEq C h).hom.app F = eqToHom (congrArg (fun k ↦ (pushforward C k).obj F) h) := by
  ext U : 3
  have := pushforwardEq_hom_app_hom_app_comp_pushforwardObjObjIso_hom h F U.unop
  rw [pushforwardObjObjIso_hom_eq_eqToHom, pushforwardObjObjIso_hom_eq_eqToHom, eqToHom_map,
    eqToHom_trans, comp_eqToHom_iff, eqToHom_trans] at this
  rw [eqToHom_hom_app]
  exact this

/-- At a sheaf `F`, the inverse of the identification `pushforwardEq C h : f_* ≅ g_*` is the
`eqToHom` of the equality `g_* F = f_* F` given by `h : f = g`. -/
theorem pushforwardEq_inv_app {f g : X ⟶ Y} (h : f = g) (F : X.Sheaf C) :
    (pushforwardEq C h).inv.app F =
      eqToHom (congrArg (fun k ↦ (pushforward C k).obj F) h).symm :=
  Iso.inv_ext (f := (pushforwardEq C h).app F)
    (by rw [Iso.app_hom, pushforwardEq_hom_app, eqToHom_trans, eqToHom_refl])

variable (C) in
/-- The pushforward functor along the identity of `X` is the identity functor, naturally in the
sheaf. It is Mathlib's `CategoryTheory.Functor.sheafPushforwardContinuousId'` for the
isomorphism `TopologicalSpace.Opens.mapId` of the preimage functor with the identity; at a sheaf
`F`, on sections over `U`, it is the restriction of `F` along `U = (𝟙 X)⁻¹ U`
(`TopCat.Sheaf.pushforwardId_hom_app_hom_app`). This is the sheaf version of Mathlib's
`TopCat.Presheaf.Pushforward.id`. -/
def pushforwardId : pushforward C (𝟙 X) ≅ 𝟭 (X.Sheaf C) :=
  Functor.sheafPushforwardContinuousId' (Opens.mapId X) _ _

variable (C) in
theorem pushforwardId_def :
    pushforwardId C = Functor.sheafPushforwardContinuousId' (Opens.mapId X) C _ :=
  (rfl)

/-- On sections over `U`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the identification
`pushforwardId C : (𝟙 X)_* ≅ 𝟭` at a sheaf `F` is the restriction of `F` along
`U = (𝟙 X)⁻¹ U`. -/
theorem pushforwardId_hom_app_hom_app (F : X.Sheaf C) (U : Opens X) :
    ((pushforwardId C).hom.app F).hom.app (op U) =
      (pushforwardObjObjIso (𝟙 X) F U).hom ≫
        F.obj.map (eqToHom (congrArg op (Opens.map_id_obj U))) := by
  -- the component is the restriction along `Opens.mapId`; any two morphisms of opens agree
  have e : ((Opens.mapId X).inv.app U).op = eqToHom (congrArg op (Opens.map_id_obj U)) :=
    Subsingleton.elim _ _
  rw [pushforwardId_def, Functor.sheafPushforwardContinuousId'_hom_app_hom_app, e]
  simp [pushforwardObjObjIso_hom_def]

/-- On sections over `U`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the inverse of the
identification `pushforwardId C : (𝟙 X)_* ≅ 𝟭` at a sheaf `F` is the restriction of `F` along
`(𝟙 X)⁻¹ U = U`. -/
@[reassoc]
theorem pushforwardId_inv_app_hom_app_comp_pushforwardObjObjIso_hom (F : X.Sheaf C)
    (U : Opens X) :
    ((pushforwardId C).inv.app F).hom.app (op U) ≫ (pushforwardObjObjIso (𝟙 X) F U).hom =
      F.obj.map (eqToHom (congrArg op (Opens.map_id_obj U).symm)) := by
  -- the component is the restriction along `Opens.mapId`; any two morphisms of opens agree
  have e : ((Opens.mapId X).hom.app U).op = eqToHom (congrArg op (Opens.map_id_obj U).symm) :=
    Subsingleton.elim _ _
  rw [pushforwardId_def, Functor.sheafPushforwardContinuousId'_inv_app_hom_app, e]
  simp [pushforwardObjObjIso_hom_def]

variable {Z : TopCat.{u}}

variable (C) in
/-- The pushforward functor along a composite `f ≫ g` is the pushforward along `f` followed by
the pushforward along `g`, naturally in the sheaf. It is Mathlib's
`CategoryTheory.Functor.sheafPushforwardContinuousComp'` for the isomorphism
`TopologicalSpace.Opens.mapComp` of preimage functors; at a sheaf `F`, on sections over `U`, it is
the restriction of `F` along `f⁻¹ (g⁻¹ U) = (f ≫ g)⁻¹ U`
(`TopCat.Sheaf.pushforwardComp_hom_app_hom_app_comp_pushforwardObjObjIso_hom`). This is the sheaf
version of Mathlib's `TopCat.Presheaf.Pushforward.comp`. -/
def pushforwardComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pushforward C (f ≫ g) ≅ pushforward C f ⋙ pushforward C g :=
  (Functor.sheafPushforwardContinuousComp' (Opens.mapComp f g).symm C _ _ _).symm

variable (C) in
theorem pushforwardComp_def (f : X ⟶ Y) (g : Y ⟶ Z) :
    pushforwardComp C f g =
      (Functor.sheafPushforwardContinuousComp' (Opens.mapComp f g).symm C _ _ _).symm :=
  (rfl)

/-- The identification `pushforwardComp C f g : (f ≫ g)_* ≅ g_* ∘ f_*` is natural in the sheaf,
written with the composite functor unfolded, the form in which `rw` finds it. -/
@[reassoc]
theorem pushforwardComp_hom_naturality (f : X ⟶ Y) (g : Y ⟶ Z) {F F' : X.Sheaf C}
    (φ : F ⟶ F') :
    (pushforward C (f ≫ g)).map φ ≫ (pushforwardComp C f g).hom.app F' =
      (pushforwardComp C f g).hom.app F ≫ (pushforward C g).map ((pushforward C f).map φ) :=
  (pushforwardComp C f g).hom.naturality φ

/-- The inverse form of `TopCat.Sheaf.pushforwardComp_hom_naturality`. -/
@[reassoc]
theorem pushforwardComp_inv_naturality (f : X ⟶ Y) (g : Y ⟶ Z) {F F' : X.Sheaf C}
    (φ : F ⟶ F') :
    (pushforward C g).map ((pushforward C f).map φ) ≫ (pushforwardComp C f g).inv.app F' =
      (pushforwardComp C f g).inv.app F ≫ (pushforward C (f ≫ g)).map φ :=
  (pushforwardComp C f g).inv.naturality φ

/-- On sections over `U`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the identification
`pushforwardComp C f g : (f ≫ g)_* ≅ g_* ∘ f_*` at a sheaf `F` is the restriction of `F` along
`f⁻¹ (g⁻¹ U) = (f ≫ g)⁻¹ U`. -/
@[reassoc]
theorem pushforwardComp_hom_app_hom_app_comp_pushforwardObjObjIso_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : X.Sheaf C) (U : Opens Z) :
    ((pushforwardComp C f g).hom.app F).hom.app (op U) ≫ (pushforwardObjObjIso g _ U).hom ≫
        (pushforwardObjObjIso f F ((Opens.map g).obj U)).hom =
      (pushforwardObjObjIso (f ≫ g) F U).hom ≫
        F.obj.map (eqToHom (congrArg op (Opens.map_comp_obj f g U))) := by
  -- the component is the restriction along `Opens.mapComp`; any two morphisms of opens agree
  have e : ((Opens.mapComp f g).symm.hom.app U).op =
      eqToHom (congrArg op (Opens.map_comp_obj f g U)) :=
    Subsingleton.elim _ _
  rw [pushforwardComp_def, Iso.symm_hom,
    Functor.sheafPushforwardContinuousComp'_inv_app_hom_app, e]
  simp [pushforwardObjObjIso_hom_def]

/-- On sections over `U`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the inverse of the
identification `pushforwardComp C f g : (f ≫ g)_* ≅ g_* ∘ f_*` at a sheaf `F` is the restriction
of `F` along `(f ≫ g)⁻¹ U = f⁻¹ (g⁻¹ U)`. -/
@[reassoc]
theorem pushforwardComp_inv_app_hom_app_comp_pushforwardObjObjIso_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : X.Sheaf C) (U : Opens Z) :
    ((pushforwardComp C f g).inv.app F).hom.app (op U) ≫ (pushforwardObjObjIso (f ≫ g) F U).hom =
      (pushforwardObjObjIso g _ U).hom ≫ (pushforwardObjObjIso f F ((Opens.map g).obj U)).hom ≫
        F.obj.map (eqToHom (congrArg op (Opens.map_comp_obj f g U).symm)) := by
  -- the component is the restriction along `Opens.mapComp`; any two morphisms of opens agree
  have e : ((Opens.mapComp f g).symm.inv.app U).op =
      eqToHom (congrArg op (Opens.map_comp_obj f g U).symm) :=
    Subsingleton.elim _ _
  rw [pushforwardComp_def, Iso.symm_inv,
    Functor.sheafPushforwardContinuousComp'_hom_app_hom_app, e]
  simp [pushforwardObjObjIso_hom_def]

/-- The identification `pushforwardComp C f g : (f ≫ g)_* ≅ g_* ∘ f_*` at a sheaf `F` is the
identity of the underlying presheaves: both have the sections of `F` over `f⁻¹ (g⁻¹ U)`, which is
`(f ≫ g)⁻¹ U` by definition. -/
theorem pushforwardComp_hom_app_hom_eq_id (f : X ⟶ Y) (g : Y ⟶ Z) (F : X.Sheaf C) :
    ((pushforwardComp C f g).hom.app F).hom = 𝟙 _ := by
  ext U
  rw [pushforwardComp_def, Iso.symm_hom,
    Functor.sheafPushforwardContinuousComp'_inv_app_hom_app]
  -- the component is the restriction along an endomorphism of an open set, which is the identity
  exact (congrArg F.obj.map (Subsingleton.elim _ (𝟙 _))).trans (F.obj.map_id _)

/-- The inverse of the identification `pushforwardComp C f g : (f ≫ g)_* ≅ g_* ∘ f_*` at a sheaf
`F` is the identity of the underlying presheaves. -/
theorem pushforwardComp_inv_app_hom_eq_id (f : X ⟶ Y) (g : Y ⟶ Z) (F : X.Sheaf C) :
    ((pushforwardComp C f g).inv.app F).hom = 𝟙 _ := by
  ext U
  rw [pushforwardComp_def, Iso.symm_inv,
    Functor.sheafPushforwardContinuousComp'_hom_app_hom_app]
  -- the component is the restriction along an endomorphism of an open set, which is the identity
  exact (congrArg F.obj.map (Subsingleton.elim _ (𝟙 _))).trans (F.obj.map_id _)

/-- At a sheaf `F`, the identification `pushforwardComp C f g : (f ≫ g)_* ≅ g_* ∘ f_*` is the
`eqToHom` of the equality `(f ≫ g)_* F = g_* f_* F` (Tau Ceti's
`TopCat.Sheaf.pushforward_obj_of_eq_comp`). -/
theorem pushforwardComp_hom_app (f : X ⟶ Y) (g : Y ⟶ Z) (F : X.Sheaf C) :
    (pushforwardComp C f g).hom.app F = eqToHom (pushforward_obj_of_eq_comp rfl F) := by
  ext U : 3
  have := pushforwardComp_hom_app_hom_app_comp_pushforwardObjObjIso_hom f g F U.unop
  rw [pushforwardObjObjIso_hom_eq_eqToHom, pushforwardObjObjIso_hom_eq_eqToHom,
    pushforwardObjObjIso_hom_eq_eqToHom, eqToHom_map, eqToHom_trans, eqToHom_trans,
    comp_eqToHom_iff, eqToHom_trans] at this
  rw [eqToHom_hom_app]
  exact this

/-- At a sheaf `F`, the inverse of the identification
`pushforwardComp C f g : (f ≫ g)_* ≅ g_* ∘ f_*` is the `eqToHom` of the equality
`g_* f_* F = (f ≫ g)_* F` (Tau Ceti's `TopCat.Sheaf.pushforward_obj_of_eq_comp`). -/
theorem pushforwardComp_inv_app (f : X ⟶ Y) (g : Y ⟶ Z) (F : X.Sheaf C) :
    (pushforwardComp C f g).inv.app F = eqToHom (pushforward_obj_of_eq_comp rfl F).symm :=
  Iso.inv_ext (f := (pushforwardComp C f g).app F)
    (by rw [Iso.app_hom, pushforwardComp_hom_app, eqToHom_trans, eqToHom_refl])

/-- On sections over `U`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the pushforward along
`g` of a morphism `α : F ⟶ f_* H`, followed by the inverse of the identification
`pushforwardComp C f g : (f ≫ g)_* ≅ g_* ∘ f_*` at `H`, is the component of `α` over
`g⁻¹ U`. -/
theorem pushforward_map_comp_pushforwardComp_inv_app_hom_app_comp_pushforwardObjObjIso_hom
    (f : X ⟶ Y) (g : Y ⟶ Z) {F : Y.Sheaf C} {H : X.Sheaf C} (α : F ⟶ (pushforward C f).obj H)
    (U : Opens Z) :
    ((pushforward C g).map α ≫ (pushforwardComp C f g).inv.app H).hom.app (op U) ≫
        (pushforwardObjObjIso (f ≫ g) H U).hom =
      (pushforwardObjObjIso g F U).hom ≫ α.hom.app (op ((Opens.map g).obj U)) ≫
        (pushforwardObjObjIso f H ((Opens.map g).obj U)).hom := by
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc,
    pushforwardComp_inv_app_hom_app_comp_pushforwardObjObjIso_hom,
    pushforward_map_hom_app_comp_pushforwardObjObjIso_hom_assoc]
  -- `f⁻¹ (g⁻¹ U) = (f ≫ g)⁻¹ U` holds by definition, so the restriction is an identity
  exact congrArg (_ ≫ _ ≫ ·) ((congrArg (_ ≫ ·) (H.obj.map_id _)).trans (Category.comp_id _))

/-- The lemma
`TopCat.Sheaf.pushforward_map_comp_pushforwardComp_inv_app_hom_app_comp_pushforwardObjObjIso_hom`
followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle objects of the composites are spelled
-- differently as the target of one morphism and the source of the next, so the generated form
-- keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem pushforward_map_comp_pushforwardComp_inv_app_hom_app_comp_pushforwardObjObjIso_hom_assoc
    (f : X ⟶ Y) (g : Y ⟶ Z) {F : Y.Sheaf C} {H : X.Sheaf C} (α : F ⟶ (pushforward C f).obj H)
    (U : Opens Z) {W : C} (h : _ ⟶ W) :
    ((pushforward C g).map α ≫ (pushforwardComp C f g).inv.app H).hom.app (op U) ≫
        (pushforwardObjObjIso (f ≫ g) H U).hom ≫ h =
      (pushforwardObjObjIso g F U).hom ≫ α.hom.app (op ((Opens.map g).obj U)) ≫
        (pushforwardObjObjIso f H ((Opens.map g).obj U)).hom ≫ h :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker
      (pushforward_map_comp_pushforwardComp_inv_app_hom_app_comp_pushforwardObjObjIso_hom f g α U)
      h).trans <|
    (Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))

variable (C) in
/-- For continuous maps with `f ≫ g = k`, pushing a sheaf forward along `f` and then `g` is the
same as pushing it forward along `k`, naturally in the sheaf. It is the inverse of
`TopCat.Sheaf.pushforwardComp` for `f, g` followed by `TopCat.Sheaf.pushforwardEq` for
`f ≫ g = k`; on sections, it is a restriction of the sheaf
(`TopCat.Sheaf.pushforwardCompIsoOfEq_hom_app_hom_app_comp_pushforwardObjObjIso_hom`). -/
def pushforwardCompIsoOfEq {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (h : f ≫ g = k) :
    pushforward C f ⋙ pushforward C g ≅ pushforward C k :=
  (pushforwardComp C f g).symm ≪≫ pushforwardEq C h

variable (C) in
theorem pushforwardCompIsoOfEq_def {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (h : f ≫ g = k) :
    pushforwardCompIsoOfEq C h = (pushforwardComp C f g).symm ≪≫ pushforwardEq C h :=
  (rfl)

variable (C) in
/-- The identification `g_* f_* F ≅ k_* F` of `TopCat.Sheaf.pushforwardCompIsoOfEq`, for
`f ≫ g = k`, is natural in the sheaf `F`, written with the composite functors unfolded, the form
in which `rw` finds it in composites of pushforwards. -/
@[reassoc]
theorem pushforwardCompIsoOfEq_hom_naturality {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (h : f ≫ g = k)
    {F F' : X.Sheaf C} (φ : F ⟶ F') :
    (pushforward C g).map ((pushforward C f).map φ) ≫ (pushforwardCompIsoOfEq C h).hom.app F' =
      (pushforwardCompIsoOfEq C h).hom.app F ≫ (pushforward C k).map φ :=
  (pushforwardCompIsoOfEq C h).hom.naturality φ

variable (C) in
/-- The inverse form of `TopCat.Sheaf.pushforwardCompIsoOfEq_hom_naturality`. -/
@[reassoc]
theorem pushforwardCompIsoOfEq_inv_naturality {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (h : f ≫ g = k)
    {F F' : X.Sheaf C} (φ : F ⟶ F') :
    (pushforward C k).map φ ≫ (pushforwardCompIsoOfEq C h).inv.app F' =
      (pushforwardCompIsoOfEq C h).inv.app F ≫ (pushforward C g).map ((pushforward C f).map φ) :=
  (pushforwardCompIsoOfEq C h).inv.naturality φ

/-- On sections over `W`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the identification
`pushforwardCompIsoOfEq C h : g_* ∘ f_* ≅ k_*` at a sheaf `F` is the restriction of `F` along
`k⁻¹ W = f⁻¹ (g⁻¹ W)`. -/
@[reassoc]
theorem pushforwardCompIsoOfEq_hom_app_hom_app_comp_pushforwardObjObjIso_hom {f : X ⟶ Y}
    {g : Y ⟶ Z} {k : X ⟶ Z} (h : f ≫ g = k) (F : X.Sheaf C) (W : Opens Z) :
    ((pushforwardCompIsoOfEq C h).hom.app F).hom.app (op W) ≫ (pushforwardObjObjIso k F W).hom =
      (pushforwardObjObjIso g _ W).hom ≫ (pushforwardObjObjIso f F _).hom ≫
        F.obj.map (eqToHom (by rw [← Opens.map_comp_obj, h])) := by
  rw [pushforwardCompIsoOfEq_def, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc,
    pushforwardEq_hom_app_hom_app_comp_pushforwardObjObjIso_hom,
    pushforwardComp_inv_app_hom_app_comp_pushforwardObjObjIso_hom_assoc, ← F.obj.map_comp,
    eqToHom_trans]

/-- On sections over `W`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the inverse of the
identification `pushforwardCompIsoOfEq C h : g_* ∘ f_* ≅ k_*` at a sheaf `F` is the restriction
of `F` along `f⁻¹ (g⁻¹ W) = k⁻¹ W`. -/
@[reassoc]
theorem pushforwardCompIsoOfEq_inv_app_hom_app_comp_pushforwardObjObjIso_hom {f : X ⟶ Y}
    {g : Y ⟶ Z} {k : X ⟶ Z} (h : f ≫ g = k) (F : X.Sheaf C) (W : Opens Z) :
    ((pushforwardCompIsoOfEq C h).inv.app F).hom.app (op W) ≫ (pushforwardObjObjIso g _ W).hom ≫
        (pushforwardObjObjIso f F _).hom =
      (pushforwardObjObjIso k F W).hom ≫
        F.obj.map (eqToHom (by rw [← Opens.map_comp_obj, h])) := by
  rw [pushforwardCompIsoOfEq_def, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc,
    pushforwardComp_hom_app_hom_app_comp_pushforwardObjObjIso_hom,
    pushforwardEq_inv_app_hom_app_comp_pushforwardObjObjIso_hom_assoc, ← F.obj.map_comp,
    eqToHom_trans]

/-- At a sheaf `F`, the identification `pushforwardCompIsoOfEq C h : g_* ∘ f_* ≅ k_*` is the
`eqToHom` of the equality `g_* f_* F = k_* F` given by `h : f ≫ g = k` (Tau Ceti's
`TopCat.Sheaf.pushforward_obj_of_eq_comp`). -/
theorem pushforwardCompIsoOfEq_hom_app {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (h : f ≫ g = k)
    (F : X.Sheaf C) :
    (pushforwardCompIsoOfEq C h).hom.app F =
      eqToHom (pushforward_obj_of_eq_comp h.symm F).symm := by
  rw [pushforwardCompIsoOfEq_def, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    pushforwardComp_inv_app, pushforwardEq_hom_app, eqToHom_trans]

/-- At a sheaf `F`, the inverse of the identification
`pushforwardCompIsoOfEq C h : g_* ∘ f_* ≅ k_*` is the `eqToHom` of the equality
`k_* F = g_* f_* F` given by `h : f ≫ g = k` (Tau Ceti's
`TopCat.Sheaf.pushforward_obj_of_eq_comp`). -/
theorem pushforwardCompIsoOfEq_inv_app {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (h : f ≫ g = k)
    (F : X.Sheaf C) :
    (pushforwardCompIsoOfEq C h).inv.app F = eqToHom (pushforward_obj_of_eq_comp h.symm F) :=
  Iso.inv_ext (f := (pushforwardCompIsoOfEq C h).app F)
    (by rw [Iso.app_hom, pushforwardCompIsoOfEq_hom_app, eqToHom_trans, eqToHom_refl])

/-- For equal maps `f = f'` and a map `g`, the identification `(f ≫ g)_* F ≅ g_* f_* F` of
`TopCat.Sheaf.pushforwardComp`, followed by `g_*` of the identification `f_* F ≅ f'_* F` of
`TopCat.Sheaf.pushforwardEq`, is the inverse of the identification `g_* f'_* F ≅ (f ≫ g)_* F` of
`TopCat.Sheaf.pushforwardCompIsoOfEq` for `f' ≫ g = f ≫ g`. -/
theorem pushforwardComp_hom_app_comp_map_pushforwardEq_hom_app {f f' : X ⟶ Y} (e : f = f')
    (g : Y ⟶ Z) (F : X.Sheaf C) :
    (pushforwardComp C f g).hom.app F ≫ (pushforward C g).map ((pushforwardEq C e).hom.app F) =
      (pushforwardCompIsoOfEq C (congrArg (· ≫ g) e.symm)).inv.app F := by
  subst e
  simp [pushforwardEq_hom_app, pushforwardComp_hom_app, pushforwardCompIsoOfEq_inv_app]

variable {Y' : TopCat.{u}}

variable (C) in
/-- For a commutative square `f₁ ≫ g₁ = f₂ ≫ g₂` of continuous maps out of `X` into `Z`, pushing
a sheaf forward along `f₁` and then `g₁` is the same as pushing it forward along `f₂` and then
`g₂`, naturally in the sheaf. It is `TopCat.Sheaf.pushforwardCompIsoOfEq` for
`f₁ ≫ g₁ = f₂ ≫ g₂`, followed by `TopCat.Sheaf.pushforwardComp` for `f₂, g₂`; on sections, it is
a restriction of the sheaf
(`TopCat.Sheaf.pushforwardCompPushforwardIso_hom_app_hom_app_comp_pushforwardObjObjIso_hom`). -/
def pushforwardCompPushforwardIso {f₁ : X ⟶ Y} {g₁ : Y ⟶ Z} {f₂ : X ⟶ Y'} {g₂ : Y' ⟶ Z}
    (h : f₁ ≫ g₁ = f₂ ≫ g₂) :
    pushforward C f₁ ⋙ pushforward C g₁ ≅ pushforward C f₂ ⋙ pushforward C g₂ :=
  pushforwardCompIsoOfEq C h ≪≫ pushforwardComp C f₂ g₂

variable (C) in
theorem pushforwardCompPushforwardIso_def {f₁ : X ⟶ Y} {g₁ : Y ⟶ Z} {f₂ : X ⟶ Y'}
    {g₂ : Y' ⟶ Z} (h : f₁ ≫ g₁ = f₂ ≫ g₂) :
    pushforwardCompPushforwardIso C h =
      pushforwardCompIsoOfEq C h ≪≫ pushforwardComp C f₂ g₂ :=
  (rfl)

/-- The identification `pushforwardCompPushforwardIso C h : g₁_* ∘ f₁_* ≅ g₂_* ∘ f₂_*` is natural
in the sheaf, written with the composite functors unfolded, the form in which `rw` finds it. -/
@[reassoc]
theorem pushforwardCompPushforwardIso_hom_naturality {f₁ : X ⟶ Y} {g₁ : Y ⟶ Z} {f₂ : X ⟶ Y'}
    {g₂ : Y' ⟶ Z} (h : f₁ ≫ g₁ = f₂ ≫ g₂) {F F' : X.Sheaf C} (φ : F ⟶ F') :
    (pushforward C g₁).map ((pushforward C f₁).map φ) ≫
        (pushforwardCompPushforwardIso C h).hom.app F' =
      (pushforwardCompPushforwardIso C h).hom.app F ≫
        (pushforward C g₂).map ((pushforward C f₂).map φ) :=
  (pushforwardCompPushforwardIso C h).hom.naturality φ

/-- The inverse form of `TopCat.Sheaf.pushforwardCompPushforwardIso_hom_naturality`. -/
@[reassoc]
theorem pushforwardCompPushforwardIso_inv_naturality {f₁ : X ⟶ Y} {g₁ : Y ⟶ Z} {f₂ : X ⟶ Y'}
    {g₂ : Y' ⟶ Z} (h : f₁ ≫ g₁ = f₂ ≫ g₂) {F F' : X.Sheaf C} (φ : F ⟶ F') :
    (pushforward C g₂).map ((pushforward C f₂).map φ) ≫
        (pushforwardCompPushforwardIso C h).inv.app F' =
      (pushforwardCompPushforwardIso C h).inv.app F ≫
        (pushforward C g₁).map ((pushforward C f₁).map φ) :=
  (pushforwardCompPushforwardIso C h).inv.naturality φ

/-- On sections over `W`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the identification
`pushforwardCompPushforwardIso C h` at a sheaf `F` is the restriction of `F` along
`f₁⁻¹ (g₁⁻¹ W) = f₂⁻¹ (g₂⁻¹ W)`. -/
@[reassoc]
theorem pushforwardCompPushforwardIso_hom_app_hom_app_comp_pushforwardObjObjIso_hom
    {f₁ : X ⟶ Y} {g₁ : Y ⟶ Z} {f₂ : X ⟶ Y'}
    {g₂ : Y' ⟶ Z} (h : f₁ ≫ g₁ = f₂ ≫ g₂) (F : X.Sheaf C) (W : Opens Z) :
    ((pushforwardCompPushforwardIso C h).hom.app F).hom.app (op W) ≫
        (pushforwardObjObjIso g₂ _ W).hom ≫ (pushforwardObjObjIso f₂ F _).hom =
      (pushforwardObjObjIso g₁ _ W).hom ≫ (pushforwardObjObjIso f₁ F _).hom ≫
        F.obj.map (eqToHom (by rw [← Opens.map_comp_obj, ← Opens.map_comp_obj, h])) := by
  rw [pushforwardCompPushforwardIso_def, Iso.trans_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc,
    pushforwardComp_hom_app_hom_app_comp_pushforwardObjObjIso_hom,
    pushforwardCompIsoOfEq_hom_app_hom_app_comp_pushforwardObjObjIso_hom_assoc, ← F.obj.map_comp,
    eqToHom_trans]

/-- On sections over `W`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the inverse of the
identification `pushforwardCompPushforwardIso C h` at a sheaf `F` is the restriction of `F` along
`f₂⁻¹ (g₂⁻¹ W) = f₁⁻¹ (g₁⁻¹ W)`. -/
@[reassoc]
theorem pushforwardCompPushforwardIso_inv_app_hom_app_comp_pushforwardObjObjIso_hom
    {f₁ : X ⟶ Y} {g₁ : Y ⟶ Z} {f₂ : X ⟶ Y'}
    {g₂ : Y' ⟶ Z} (h : f₁ ≫ g₁ = f₂ ≫ g₂) (F : X.Sheaf C) (W : Opens Z) :
    ((pushforwardCompPushforwardIso C h).inv.app F).hom.app (op W) ≫
        (pushforwardObjObjIso g₁ _ W).hom ≫ (pushforwardObjObjIso f₁ F _).hom =
      (pushforwardObjObjIso g₂ _ W).hom ≫ (pushforwardObjObjIso f₂ F _).hom ≫
        F.obj.map (eqToHom (by rw [← Opens.map_comp_obj, ← Opens.map_comp_obj, h])) := by
  rw [pushforwardCompPushforwardIso_def, Iso.trans_inv, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc,
    pushforwardCompIsoOfEq_inv_app_hom_app_comp_pushforwardObjObjIso_hom,
    pushforwardComp_inv_app_hom_app_comp_pushforwardObjObjIso_hom_assoc, ← F.obj.map_comp,
    eqToHom_trans]

/-- For a map `g : X ⟶ Y`, read as the commutative square `𝟙 X ≫ g = g ≫ 𝟙 Y`, the
identification `pushforwardCompPushforwardIso C h : g_* (𝟙 X)_* ≅ (𝟙 Y)_* g_*` agrees with the
identifications `TopCat.Sheaf.pushforwardId` of the pushforwards along the identities: at a sheaf
`F` on `X`, the inverse of `(𝟙 X)_* ≅ 𝟭` at `F`, pushed forward along `g`, followed by it, is the
inverse of `(𝟙 Y)_* ≅ 𝟭` at `g_* F`. -/
@[reassoc]
theorem pushforward_map_pushforwardId_inv_app_comp_pushforwardCompPushforwardIso_hom_app
    (g : X ⟶ Y) (h : 𝟙 X ≫ g = g ≫ 𝟙 Y) (F : X.Sheaf C) :
    (pushforward C g).map ((pushforwardId C).inv.app F) ≫
        (pushforwardCompPushforwardIso C h).hom.app F =
      (pushforwardId C).inv.app ((pushforward C g).obj F) := by
  ext ⟨U⟩ : 3
  rw [← cancel_mono ((pushforwardObjObjIso (𝟙 Y) ((pushforward C g).obj F) U).hom ≫
    (pushforwardObjObjIso g F ((Opens.map (𝟙 Y)).obj U)).hom)]
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc,
    pushforwardCompPushforwardIso_hom_app_hom_app_comp_pushforwardObjObjIso_hom,
    pushforward_map_hom_app_comp_pushforwardObjObjIso_hom_assoc,
    pushforwardId_inv_app_hom_app_comp_pushforwardObjObjIso_hom_assoc,
    pushforwardId_inv_app_hom_app_comp_pushforwardObjObjIso_hom_assoc,
    pushforwardObjObjIso_hom_naturality, ← F.obj.map_comp]
  -- `(𝟭 _).obj F` is `F`, and two restrictions of `F` between the same opens agree
  exact congrArg (_ ≫ F.obj.map ·) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- At a sheaf `F`, the identification `pushforwardCompPushforwardIso C h` of a commutative square
`f₁ ≫ g₁ = f₂ ≫ g₂` is the `eqToHom` of the equality `g₁_* f₁_* F = g₂_* f₂_* F`, which goes
through the pushforward along `f₁ ≫ g₁ = f₂ ≫ g₂` (Tau Ceti's
`TopCat.Sheaf.pushforward_obj_of_eq_comp`). -/
theorem pushforwardCompPushforwardIso_hom_app {f₁ : X ⟶ Y} {g₁ : Y ⟶ Z} {f₂ : X ⟶ Y'}
    {g₂ : Y' ⟶ Z} (h : f₁ ≫ g₁ = f₂ ≫ g₂) (F : X.Sheaf C) :
    (pushforwardCompPushforwardIso C h).hom.app F =
      eqToHom ((pushforward_obj_of_eq_comp rfl F).symm.trans (pushforward_obj_of_eq_comp h F)) := by
  rw [pushforwardCompPushforwardIso_def, Iso.trans_hom, NatTrans.comp_app,
    pushforwardCompIsoOfEq_hom_app, pushforwardComp_hom_app, eqToHom_trans]

/-- The pushforward of a sheaf along a map out of an empty space is a zero object: the preimage of
every open set is empty, where the sections of a sheaf form a terminal object. -/
theorem isZero_pushforward_obj_of_isEmpty [Limits.HasZeroMorphisms C] [IsEmpty X] (f : X ⟶ Y)
    (F : X.Sheaf C) : Limits.IsZero ((pushforward C f).obj F) :=
  Limits.IsZero.of_full_of_faithful_of_isZero (sheafToPresheaf _ C) _ <| Functor.isZero _
    fun _ ↦ (F.isTerminalOfEqEmpty (Opens.ext (Set.eq_empty_of_isEmpty _))).isZero

section Paste

variable {X₁ X₂ X₃ Y₁ Y₂ Y₃ : TopCat.{u}} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {f₃ : X₃ ⟶ Y₃}
  {i₁ : Y₁ ⟶ Y₂} {i₂ : Y₂ ⟶ Y₃} {i₁' : X₁ ⟶ X₂} {i₂' : X₂ ⟶ X₃} {i : Y₁ ⟶ Y₃} {i' : X₁ ⟶ X₃}

variable (C) in
/-- **Pasting the identifications of pushforwards along two squares.** For commutative squares
`f₁ ≫ i₁ = i₁' ≫ f₂` and `f₂ ≫ i₂ = i₂' ≫ f₃` side by side, with `i = i₁ ≫ i₂` and
`i' = i₁' ≫ i₂'`, the identification `pushforwardCompPushforwardIso` of the outer square
`f₁ ≫ i = i' ≫ f₃`, read through `pushforwardCompIsoOfEq` on both sides, is the identification
of the first square pushed forward along `i₂`, followed by that of the second. -/
theorem pushforwardCompIsoOfEq_inv_app_comp_pushforwardCompPushforwardIso_hom_app
    (hi : i₁ ≫ i₂ = i) (hi' : i₁' ≫ i₂' = i') (h₁ : f₁ ≫ i₁ = i₁' ≫ f₂)
    (h₂ : f₂ ≫ i₂ = i₂' ≫ f₃) (h : f₁ ≫ i = i' ≫ f₃) (P : X₁.Sheaf C) :
    (pushforwardCompIsoOfEq C hi).inv.app ((pushforward C f₁).obj P) ≫
      (pushforward C i₂).map ((pushforwardCompPushforwardIso C h₁).hom.app P) ≫
      (pushforwardCompPushforwardIso C h₂).hom.app ((pushforward C i₁').obj P) =
    (pushforwardCompPushforwardIso C h).hom.app P ≫
      (pushforward C f₃).map ((pushforwardCompIsoOfEq C hi').inv.app P) := by
  ext W : 3
  induction W with | op W => ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  rw [← cancel_mono ((pushforwardObjObjIso f₃ _ W).hom ≫ (pushforwardObjObjIso i₂' _ _).hom ≫
    (pushforwardObjObjIso i₁' P _).hom)]
  simp only [Category.assoc, Functor.comp_obj,
    pushforward_map_hom_app_comp_pushforwardObjObjIso_hom_assoc,
    pushforwardCompPushforwardIso_hom_app_hom_app_comp_pushforwardObjObjIso_hom_assoc,
    pushforwardCompIsoOfEq_inv_app_hom_app_comp_pushforwardObjObjIso_hom_assoc,
    pushforwardCompIsoOfEq_inv_app_hom_app_comp_pushforwardObjObjIso_hom,
    pushforwardObjObjIso_hom_naturality]
  simp only [pushforwardObjObjIso_hom_naturality_assoc, ← Functor.map_comp]
  congr 3

end Paste

end Pushforward

variable {X Y : TopCat.{u}}

/-- The equivalence `X.Sheaf C ≌ Y.Sheaf C` of categories of sheaves given by an isomorphism
`H : X ≅ Y` of topological spaces. Its functor is the pushforward along `H.hom`
(`TopCat.Sheaf.sheafEquivOfIso_functor`). This is the sheaf version of Mathlib's
`TopCat.Presheaf.presheafEquivOfIso`. -/
noncomputable def sheafEquivOfIso (H : X ≅ Y) (C : Type*) [Category* C] :
    X.Sheaf C ≌ Y.Sheaf C :=
  (homeoOfIso H).opensCongr.equivalence.sheafCongr (Opens.grothendieckTopology X)
    (Opens.grothendieckTopology Y) C

/-- The functor of `TopCat.Sheaf.sheafEquivOfIso H C` is the pushforward along `H.hom`. -/
@[simp]
theorem sheafEquivOfIso_functor (H : X ≅ Y) (C : Type*) [Category* C] :
    (sheafEquivOfIso H C).functor = pushforward C H.hom :=
  (rfl)

/-- The inverse of `TopCat.Sheaf.sheafEquivOfIso H C` is the pushforward along `H.inv`. -/
@[simp]
theorem sheafEquivOfIso_inverse (H : X ≅ Y) (C : Type*) [Category* C] :
    (sheafEquivOfIso H C).inverse = pushforward C H.inv :=
  (rfl)

/-- The pushforward of sheaves along an isomorphism of topological spaces is an equivalence.

The spaces are written `TopCat.of X` and `TopCat.of Y` so that instance search finds this for
any two spaces: `TopCat.of X` unifies with every `X : TopCat`, while a space written `TopCat.of Z`
does not match an instance stated for `X Y : TopCat`, whose key records the carrier of a space
as a projection. -/
instance isEquivalence_pushforward_of_isIso {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : TopCat.of X ⟶ TopCat.of Y) [IsIso f] (C : Type*) [Category* C] :
    (pushforward C f).IsEquivalence :=
  sheafEquivOfIso_functor (asIso f) C ▸ (sheafEquivOfIso (asIso f) C).isEquivalence_functor

/-- The pushforward of sheaves along a continuous map is a right adjoint, of the sheaf pullback
`TopCat.Sheaf.pullback A f` (`TopCat.Sheaf.pullbackPushforwardAdjunction`). This is Mathlib's
instance for `TopCat.Sheaf.pushforward`, with the spaces written `TopCat.of X` and `TopCat.of Y`
so that instance search finds it for any two spaces, as for
`TopCat.Sheaf.isEquivalence_pushforward_of_isIso`. -/
instance isRightAdjoint_pushforward (A : Type*) [Category.{w} A] {FA : A → A → Type*}
    {CA : A → Type w} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA]
    [Limits.HasColimits A] [Limits.HasLimits A] [Limits.PreservesLimits (CategoryTheory.forget A)]
    [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
    [(CategoryTheory.forget A).ReflectsIsomorphisms]
    {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (f : TopCat.of X ⟶ TopCat.of Y) :
    (pushforward A f).IsRightAdjoint :=
  (pullbackPushforwardAdjunction A f).isRightAdjoint

end TopCat.Sheaf

end
