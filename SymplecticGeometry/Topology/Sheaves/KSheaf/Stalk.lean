/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.Stalks
public import TauCeti.Topology.Sheaves.KSheaf.Equivalence
public import TauCeti.Topology.Sheaves.KSheaf.OfPresheaf
import SymplecticGeometry.Topology.Sheaves.KSheaf.Equivalence

/-!
# Stalks as germs along a point

The stalk of a presheaf `P` at a point `x` is the colimit of the values of `P` on the open
neighbourhoods of `x`. The value of the K-presheaf `P.toKPresheaf` on the compact set `{x}` is the
colimit of the values of `P` on the open neighbourhoods of `{x}`, which are the same open sets. This
file identifies the two, and through the counit of Tau Ceti's equivalence of sheaves and K-sheaves
`TopCat.sheafEquivKSheaf` reads the stalks of the sheaf attached to a K-sheaf `F` as the values
`F({x})`.

## Main definitions

* Tau Ceti's `TopCat.Presheaf.stalkIsoToKPresheafObj`, the isomorphism
  `P.stalk x ≅ P.toKPresheaf.obj (op {x})`, sends the germ at `x` of a section to its germ along
  `{x}` (`TopCat.Presheaf.germ_stalkIsoToKPresheafObj_hom`).
* `TopCat.KSheaf.stalkIso`: on a locally compact Hausdorff space, for a K-sheaf `F`, the
  isomorphism between the stalk at `x` of `F.obj.toPresheaf`, the presheaf underlying the sheaf
  `(TopCat.sheafEquivKSheaf C X).inverse.obj F`, and `F({x})`, sending the germ at `x` of a section
  over `U` to its component on `{x}` (`TopCat.KSheaf.germ_stalkIso_hom`).
* `TopCat.KSheaf.sheafStalkIso`: the same isomorphism, with its source written as the stalk of the
  presheaf of the sheaf rather than of `F.obj.toPresheaf`, the form in which the stalks of sheaves
  and their maps occur (`TopCat.KSheaf.germ_sheafStalkIso_hom`).

These isomorphisms are natural. `TopCat.Presheaf.stalkIsoToKPresheafObj_hom_naturality` gives the
naturality in the presheaf, so a morphism of presheaves is an isomorphism on the values on `{x}`
exactly when it is one on the stalks at `x`
(`TopCat.Presheaf.isIso_toKPresheafFunctorMapApp_singleton_iff`). In the K-sheaf,
`TopCat.KSheaf.stalkIso_hom_naturality` states it on the stalks of `F.obj.toPresheaf`, and
`TopCat.KSheaf.sheafStalkIso_hom_naturality` on the stalks of the sheaf of `F`. By the latter, the
sheaf of a morphism of K-sheaves `φ` is an isomorphism on the stalks at `x` exactly when `φ` is one
on `{x}` (`TopCat.KSheaf.isIso_stalkFunctor_map_sheafEquivKSheaf_inverse_map_iff`). They also
commute with transport along an equality of points (`TopCat.KSheaf.eqToHom_comp_sheafStalkIso_hom`).
Through them and `TopCat.Presheaf.stalkIsoToKPresheafObj`, the inverse of the unit of
`TopCat.sheafEquivKSheaf` is the identity on stalks
(`TopCat.KSheaf.stalkFunctor_map_sheafEquivKSheaf_unitIso_inv_app_hom`).

## Main results

* `TopCat.KSheaf.isIso_of_forall_isIso_app_singleton`: on a locally compact Hausdorff space, a
  morphism of K-sheaves whose components on all the sets `{x}` are isomorphisms is an isomorphism.
  Through `sheafStalkIso`, this is Mathlib's `TopCat.Presheaf.isIso_of_stalkFunctor_map_iso` for the
  attached sheaves.
* `TopCat.KPresheaf.IsKSheaf.isIso_of_forall_isIso_app_singleton`: the same for a morphism of
  K-presheaves between two K-presheaves that are K-sheaves.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.1, Definition A.1.6 and Lemma A.1.8.
-/

public section

universe w u

open CategoryTheory Limits Opposite TopologicalSpace

namespace TopologicalSpace.OpenNhds

variable {X : TopCat.{w}}

/-- The open neighbourhoods of a point `x` are the open neighbourhoods of the compact set `{x}`. -/
def orderIsoCompactsOpenNhdsSingleton (x : X) : OpenNhds x ≃o ↥(({x} : Compacts X).openNhds) where
  toFun U := ⟨U.val, Set.singleton_subset_iff.2 U.property⟩
  invFun U := ⟨U.val, Set.singleton_subset_iff.1 U.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem orderIsoCompactsOpenNhdsSingleton_apply_coe (x : X) (U : OpenNhds x) :
    (orderIsoCompactsOpenNhdsSingleton x U : Opens X) = U.val :=
  (rfl)

@[simp]
theorem orderIsoCompactsOpenNhdsSingleton_symm_apply_coe (x : X)
    (U : ↥(({x} : Compacts X).openNhds)) :
    ((orderIsoCompactsOpenNhdsSingleton x).symm U).val = U.val :=
  (rfl)

end TopologicalSpace.OpenNhds

namespace TopCat.Presheaf

variable {C : Type u} [Category.{w} C] [HasColimits.{w} C] {X : TopCat.{w}}

/-- The isomorphisms `stalkIsoToKPresheafObj` are natural in the presheaf. -/
@[reassoc]
theorem stalkIsoToKPresheafObj_hom_naturality {P Q : Presheaf C X} (φ : P ⟶ Q) (x : X) :
    (stalkFunctor C x).map φ ≫ (Q.stalkIsoToKPresheafObj x).hom =
      (P.stalkIsoToKPresheafObj x).hom ≫ toKPresheafFunctorMapApp φ {x} := by
  refine P.stalk_hom_ext fun U hx ↦ ?_
  simp

/-- A morphism of presheaves is an isomorphism on the values of the K-presheaves on `{x}` exactly
when it is an isomorphism on the stalks at `x`. -/
theorem isIso_toKPresheafFunctorMapApp_singleton_iff {P Q : Presheaf C X} (φ : P ⟶ Q) (x : X) :
    IsIso (toKPresheafFunctorMapApp φ {x}) ↔ IsIso ((stalkFunctor C x).map φ) :=
  ((MorphismProperty.isomorphisms C).arrow_mk_iso_iff
    (Arrow.isoMk (f := Arrow.mk ((stalkFunctor C x).map φ))
      (g := Arrow.mk (toKPresheafFunctorMapApp φ {x})) (P.stalkIsoToKPresheafObj x)
      (Q.stalkIsoToKPresheafObj x) (stalkIsoToKPresheafObj_hom_naturality φ x).symm)).symm

end TopCat.Presheaf

namespace TopCat.KSheaf

variable {C : Type u} [Category.{w} C] {X : TopCat.{w}} [HasLimitsOfSize.{w, w} C]
  [HasColimitsOfSize.{w, w} C] [T2Space X] [LocallyCompactSpace X]
  {FC : C → C → Type*} {CC : C → Type w} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [instCC : ConcreteCategory C FC] [(forget C).ReflectsIsomorphisms]
  [PreservesLimitsOfSize.{w, w} (forget C)] [PreservesFilteredColimitsOfSize.{w, w} (forget C)]

/-- On a locally compact Hausdorff space, the stalk at `x` of the sheaf attached to a K-sheaf `F`
is the value `F({x})`. The presheaf `F.obj.toPresheaf` is the presheaf underlying
`(TopCat.sheafEquivKSheaf C X).inverse.obj F` (`TopCat.sheafEquivKSheaf_inverse_obj_obj`), and
the second step is the component on `{x}` of the counit of that equivalence. -/
noncomputable def stalkIso (F : KSheaf C X) (x : X) :
    F.obj.toPresheaf.stalk x ≅ F.obj.obj (op {x}) :=
  have := KPresheaf.IsKSheaf.isIso_toPresheafCounit F.property
  F.obj.toPresheaf.stalkIsoToKPresheafObj x ≪≫ asIso (F.obj.toPresheafCounit.app (op {x}))

/-- The forward map of `stalkIso F x`: the germ comparison followed by the counit on `{x}`. -/
theorem stalkIso_hom (F : KSheaf C X) (x : X) :
    (stalkIso F x).hom =
      (F.obj.toPresheaf.stalkIsoToKPresheafObj x).hom ≫ F.obj.toPresheafCounit.app (op {x}) :=
  (rfl)

/-- `stalkIso F x` sends the germ at `x` of a section over `U` to its component on `{x}`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem germ_stalkIso_hom (F : KSheaf C X) (x : X) (U : Opens X) (hx : x ∈ U) :
    F.obj.toPresheaf.germ U x hx ≫ (stalkIso F x).hom =
      F.obj.kRestrict U {x} (Set.singleton_subset_iff.2 hx) := by
  rw [stalkIso_hom, Presheaf.germ_stalkIsoToKPresheafObj_hom_assoc,
    KPresheaf.kGerm_toPresheafCounit_app]

/-- `(stalkIso F x).inv` sends the component on `{x}` of a section over `U` to its germ at `x`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem kRestrict_stalkIso_inv (F : KSheaf C X) (x : X) (U : Opens X)
    (h : (({x} : Compacts X) : Set X) ⊆ U) :
    F.obj.kRestrict U {x} h ≫ (stalkIso F x).inv =
      F.obj.toPresheaf.germ U x (Set.singleton_subset_iff.1 h) := by
  rw [Iso.comp_inv_eq, germ_stalkIso_hom]

/-- The isomorphisms `stalkIso` are natural in the K-sheaf. -/
@[reassoc]
theorem stalkIso_hom_naturality {F G : KSheaf C X} (φ : F ⟶ G) (x : X) :
    (Presheaf.stalkFunctor C x).map (KPresheaf.toPresheafFunctorMap φ.hom) ≫
        (stalkIso G x).hom =
      (stalkIso F x).hom ≫ φ.hom.app (op {x}) := by
  refine Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
  simp [Presheaf.stalkFunctor_map_germ_assoc]

/-- `stalkIso F x` with its source written as the stalk of the presheaf of the sheaf
`(TopCat.sheafEquivKSheaf C X).inverse.obj F`, rather than of `F.obj.toPresheaf`: on a locally
compact Hausdorff space, the stalk at `x` of the sheaf attached to a K-sheaf `F` is `F({x})`.
The stalks of sheaves, and the maps on stalks of morphisms of sheaves, have this source, so
composites of them with this isomorphism can be rewritten and reassociated. -/
noncomputable def sheafStalkIso (F : KSheaf C X) (x : X) :
    ((sheafEquivKSheaf C X).inverse.obj F).presheaf.stalk x ≅ F.obj.obj (op {x}) :=
  -- the presheaf of the sheaf is `F.obj.toPresheaf` by `sheafEquivKSheaf_inverse_obj_obj`, which
  -- holds by definition
  stalkIso F x

/-- `sheafStalkIso F x` is `stalkIso F x`; their sources are the same presheaf's stalk, written in
two ways. -/
theorem sheafStalkIso_eq_stalkIso (F : KSheaf C X) (x : X) : sheafStalkIso F x = stalkIso F x :=
  (rfl)

/-- `sheafStalkIso F x` sends the germ at `x` of a section over `U` to its component on `{x}`. -/
-- Not `@[simp]`: the two sides have the same type only by unfolding the sheaf of `F`, whose
-- sections over `U` are those of `F.obj.toPresheaf`. `simp` rewrites with this lemma but then
-- cannot close the goal it leaves. Its `_assoc` and `_apply` forms are written out below, not
-- generated, so that the goals they leave are typed as `simp` needs.
theorem germ_sheafStalkIso_hom (F : KSheaf C X) (x : X) (U : Opens X) (hx : x ∈ U) :
    ((sheafEquivKSheaf C X).inverse.obj F).presheaf.germ U x hx ≫ (sheafStalkIso F x).hom =
      F.obj.kRestrict U {x} (Set.singleton_subset_iff.2 hx) :=
  germ_stalkIso_hom F x U hx

/-- `germ_sheafStalkIso_hom` followed by a morphism `k` out of `F({x})`. -/
-- Written out, not generated by `@[reassoc]`, with the source of the composite on the right pinned
-- to `F.obj.toPresheafObj U`, the source of `kRestrict`. The generated form has there the
-- sections of the sheaf of `F` over `U`, which are that source only by unfolding the sheaf; then
-- the lemmas about `kRestrict`, such as `TopCat.KPresheaf.kRestrict_map_assoc`, cannot rewrite
-- the goal that `simp` leaves. Inside a longer composite that starts at the sections of the sheaf,
-- such as `(germ ≫ hom ≫ k) ≫ k'`, `Category.assoc` still cannot fire after this lemma with
-- either typing, since `kRestrict` does not have that source at reducible transparency.
@[simp]
theorem germ_sheafStalkIso_hom_assoc (F : KSheaf C X) (x : X) (U : Opens X) (hx : x ∈ U)
    {Z : C} (k : F.obj.obj (op {x}) ⟶ Z) :
    ((sheafEquivKSheaf C X).inverse.obj F).presheaf.germ U x hx ≫ (sheafStalkIso F x).hom ≫ k =
      CategoryStruct.comp (X := F.obj.toPresheafObj U)
        (F.obj.kRestrict U {x} (Set.singleton_subset_iff.2 hx)) k := by
  apply reassoc_of% @germ_sheafStalkIso_hom

/-- `germ_sheafStalkIso_hom` on elements. -/
-- Written out, not generated by `@[elementwise]`, with the source of `kRestrict` on the right
-- pinned to its own, `F.obj.toPresheafObj U`, for the reason given at
-- `germ_sheafStalkIso_hom_assoc`; the generated form leaves `kRestrict s = kRestrict s` open.
@[simp]
theorem germ_sheafStalkIso_hom_apply (F : KSheaf C X) (x : X) (U : Opens X) (hx : x ∈ U)
    (s : ToType (((sheafEquivKSheaf C X).inverse.obj F).presheaf.obj (op U))) :
    (sheafStalkIso F x).hom (((sheafEquivKSheaf C X).inverse.obj F).presheaf.germ U x hx s) =
      ConcreteCategory.hom (X := F.obj.toPresheafObj U)
        (F.obj.kRestrict U {x} (Set.singleton_subset_iff.2 hx)) s :=
  (ConcreteCategory.comp_apply _ _ s).symm.trans
    (ConcreteCategory.congr_hom (germ_sheafStalkIso_hom F x U hx) s)

/-- `(sheafStalkIso F x).inv` sends the component on `{x}` of a section over `U` to its germ at
`x`. -/
-- Not `@[simp]`, for the reason given at `germ_sheafStalkIso_hom`; the `_assoc` and `_apply`
-- forms are written out below.
theorem kRestrict_sheafStalkIso_inv (F : KSheaf C X) (x : X) (U : Opens X)
    (h : (({x} : Compacts X) : Set X) ⊆ U) :
    F.obj.kRestrict U {x} h ≫ (sheafStalkIso F x).inv =
      ((sheafEquivKSheaf C X).inverse.obj F).presheaf.germ U x (Set.singleton_subset_iff.1 h) :=
  kRestrict_stalkIso_inv F x U h

/-- `kRestrict_sheafStalkIso_inv` followed by a morphism `k` out of the stalk of the sheaf. -/
-- Written out, not generated by `@[reassoc]`, with the source of the composite on the right pinned
-- to the sections of the sheaf of `F` over `U`, the source of its germ. The generated form has
-- there `F.obj.toPresheafObj U`, the source of `kRestrict`, which is the germ's source only by
-- unfolding the sheaf; then `simp` cannot rewrite the germ in the goal it leaves, such as by
-- `TopCat.Presheaf.stalkFunctor_map_germ_assoc`.
@[simp]
theorem kRestrict_sheafStalkIso_inv_assoc (F : KSheaf C X) (x : X) (U : Opens X)
    (h : (({x} : Compacts X) : Set X) ⊆ U) {Z : C}
    (k : ((sheafEquivKSheaf C X).inverse.obj F).presheaf.stalk x ⟶ Z) :
    F.obj.kRestrict U {x} h ≫ (sheafStalkIso F x).inv ≫ k =
      CategoryStruct.comp (X := ((sheafEquivKSheaf C X).inverse.obj F).presheaf.obj (op U))
        (((sheafEquivKSheaf C X).inverse.obj F).presheaf.germ U x (Set.singleton_subset_iff.1 h))
        k := by
  apply reassoc_of% @kRestrict_sheafStalkIso_inv

/-- `kRestrict_sheafStalkIso_inv` on elements. -/
-- Written out, not generated by `@[elementwise]`, with the source of the germ on the right pinned
-- to its own, the sections of the sheaf of `F` over `U`; the generated form leaves
-- `germ s = germ s` open. Lemmas about the germ applied to `s` still do not fire after it,
-- since `s` lies in `F.obj.toPresheafObj U`.
@[simp]
theorem kRestrict_sheafStalkIso_inv_apply (F : KSheaf C X) (x : X) (U : Opens X)
    (h : (({x} : Compacts X) : Set X) ⊆ U) (s : ToType (F.obj.toPresheafObj U)) :
    (sheafStalkIso F x).inv (F.obj.kRestrict U {x} h s) =
      ConcreteCategory.hom (X := ((sheafEquivKSheaf C X).inverse.obj F).presheaf.obj (op U))
        (((sheafEquivKSheaf C X).inverse.obj F).presheaf.germ U x (Set.singleton_subset_iff.1 h))
        s :=
  (ConcreteCategory.comp_apply _ _ s).symm.trans
    (ConcreteCategory.congr_hom (kRestrict_sheafStalkIso_inv F x U h) s)

/-- The isomorphisms `sheafStalkIso` are natural in the K-sheaf: the map on stalks at `x` of the
sheaf of a morphism of K-sheaves `φ` is the component of `φ` on `{x}`. -/
@[reassoc]
theorem sheafStalkIso_hom_naturality {F G : KSheaf C X} (φ : F ⟶ G) (x : X) :
    (Presheaf.stalkFunctor C x).map ((sheafEquivKSheaf C X).inverse.map φ).hom ≫
        (sheafStalkIso G x).hom =
      (sheafStalkIso F x).hom ≫ φ.hom.app (op {x}) := by
  refine Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
  rw [Presheaf.stalkFunctor_map_germ_assoc, germ_sheafStalkIso_hom, germ_sheafStalkIso_hom_assoc,
    sheafEquivKSheaf_inverse_map_hom]
  exact KPresheaf.toPresheafFunctorMap_app_kRestrict φ.hom U {x} _

/-- The isomorphisms `sheafStalkIso` commute with transport along an equality of points `a = b`:
the identification of the stalks at `a` and `b` corresponds to the map of `F` along
`{b} = {a}`. -/
@[reassoc]
theorem eqToHom_comp_sheafStalkIso_hom (F : KSheaf C X) {a b : X} (hab : a = b) :
    eqToHom (congrArg ((sheafEquivKSheaf C X).inverse.obj F).presheaf.stalk hab) ≫
        (sheafStalkIso F b).hom =
      (sheafStalkIso F a).hom ≫
        F.obj.map (eqToHom (congrArg (fun x ↦ op ({x} : Compacts X)) hab)) := by
  subst hab
  simp

/-- The inverse of the unit of `TopCat.sheafEquivKSheaf` at a sheaf `F` on stalks: its map on the
stalks at `x` is the identification of the stalk of the sheaf of the K-sheaf of `F` with the value
of that K-sheaf on `{x}` (`sheafStalkIso`), followed by that of this value with the value on `{x}`
of the K-presheaf of `F` (`TopCat.sheafEquivKSheaf_functor_obj_obj`), and by that of the latter
with the stalk of `F` (`TopCat.Presheaf.stalkIsoToKPresheafObj`). -/
theorem stalkFunctor_map_sheafEquivKSheaf_unitIso_inv_app_hom (F : Sheaf C X) (x : X) :
    (Presheaf.stalkFunctor C x).map ((sheafEquivKSheaf C X).unitIso.inv.app F).hom =
      (sheafStalkIso ((sheafEquivKSheaf C X).functor.obj F) x).hom ≫
        eqToHom (Functor.congr_obj (sheafEquivKSheaf_functor_obj_obj C X F) (op {x})) ≫
        (Presheaf.stalkIsoToKPresheafObj F.obj x).inv := by
  -- the two K-presheaves are equal by definition, so the `eqToHom` is an identity
  refine Eq.trans ?_
    (whisker_eq _ ((eq_whisker (eqToHom_refl _ _) _).trans (Category.id_comp _))).symm
  refine (Iso.eq_comp_inv _).2 ?_
  refine Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
  -- for the same reason, the steps are composed as terms, which unify up to that unfolding
  exact (Presheaf.stalkFunctor_map_germ_assoc _ _ _ _ _).trans
    ((whisker_eq _ (Presheaf.germ_stalkIsoToKPresheafObj_hom _ _ _ _)).trans
      ((sheafEquivKSheaf_unitIso_inv_app_hom_app_comp_kGerm F U {x} _).trans
        (germ_sheafStalkIso_hom ((sheafEquivKSheaf C X).functor.obj F) x U hx).symm))

/-- The map on stalks at `x` of the sheaf of a morphism of K-sheaves `φ` is an isomorphism
exactly when the component of `φ` on the compact set `{x}` is an isomorphism. -/
theorem isIso_stalkFunctor_map_sheafEquivKSheaf_inverse_map_iff {F G : KSheaf C X} (φ : F ⟶ G)
    (x : X) :
    IsIso ((Presheaf.stalkFunctor C x).map ((sheafEquivKSheaf C X).inverse.map φ).hom) ↔
      IsIso (φ.hom.app (op {x})) :=
  (MorphismProperty.isomorphisms C).arrow_mk_iso_iff
    (Arrow.isoMk (sheafStalkIso F x) (sheafStalkIso G x)
      (sheafStalkIso_hom_naturality φ x).symm)

include instCC in
/-- On a locally compact Hausdorff space, a morphism of K-sheaves is an isomorphism as soon as its
component on the compact set `{x}` is an isomorphism for every point `x`. -/
theorem isIso_of_forall_isIso_app_singleton {F G : KSheaf C X} (φ : F ⟶ G)
    (h : ∀ x : X, IsIso (φ.hom.app (op {x}))) : IsIso φ := by
  have (x : X) : IsIso ((Presheaf.stalkFunctor C x).map
      ((sheafEquivKSheaf C X).inverse.map φ).hom) :=
    (isIso_stalkFunctor_map_sheafEquivKSheaf_inverse_map_iff φ x).2 (h x)
  have := Presheaf.isIso_of_stalkFunctor_map_iso ((sheafEquivKSheaf C X).inverse.map φ)
  exact isIso_of_reflects_iso φ (sheafEquivKSheaf C X).inverse

end TopCat.KSheaf

namespace TopCat.KPresheaf.IsKSheaf

variable {C : Type u} [Category.{w} C] {X : TopCat.{w}} [HasLimitsOfSize.{w, w} C]
  [HasColimitsOfSize.{w, w} C] [T2Space X] [LocallyCompactSpace X]
  {FC : C → C → Type*} {CC : C → Type w} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [instCC : ConcreteCategory C FC] [(forget C).ReflectsIsomorphisms]
  [PreservesLimitsOfSize.{w, w} (forget C)] [PreservesFilteredColimitsOfSize.{w, w} (forget C)]

include instCC in
/-- On a locally compact Hausdorff space, a morphism between two K-presheaves that are K-sheaves is
an isomorphism as soon as its component on the compact set `{x}` is an isomorphism for every point
`x`. -/
theorem isIso_of_forall_isIso_app_singleton {F G : KPresheaf C X} (hF : F.IsKSheaf)
    (hG : G.IsKSheaf) (φ : F ⟶ G) (h : ∀ x : X, IsIso (φ.app (op {x}))) : IsIso φ := by
  let ψ : (⟨F, hF⟩ : KSheaf C X) ⟶ ⟨G, hG⟩ := ObjectProperty.homMk φ
  have := KSheaf.isIso_of_forall_isIso_app_singleton ψ h
  simpa [ψ] using (ObjectProperty.ι _).map_isIso ψ

end TopCat.KPresheaf.IsKSheaf
