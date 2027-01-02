/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Homeomorph.RestrictAction
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Basic
public import SymplecticGeometry.Topology.Sheaves.Stalks.Basic
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import SymplecticGeometry.Topology.Sheaves.Presheaf

/-!
# Pullback and restriction of an equivariant sheaf

Let a monoid `G` act on a space `Y` through `ρ : G →* (Y ≃ₜ Y)`, and let `e` be a
`G`-equivariant structure on a sheaf `F` on `Y`, as in
`SymplecticGeometry/Topology/Sheaves/Equivariant/Basic.lean`.

For an action `σ` of `G` on a second space `X` and a continuous map `f : X → Y` with
`f ∘ σ(g) = ρ(g) ∘ f` for all `g`, the pullback `f^* F` of a `G`-equivariant sheaf is
`G`-equivariant. Since the sections of `f^* F` are not explicit, the action of `g` is built
through the adjunction `f^* ⊣ f_*`: the morphism `f^* F ⟶ σ(g)_* f^* F` is the transpose of
`F ≅ ρ(g)_* F ⟶ ρ(g)_* f_* f^* F = f_* σ(g)_* f^* F`, the isomorphism of `g` followed by the
pushforward of the unit. Two morphisms out of `f^* F` agree as soon as they agree after the
unit, which reduces the conditions on `1` and on products to the corresponding conditions for
`F`. For a group `G`, the morphism of `g⁻¹` gives the inverse. The case of the inclusion of a
subset `Z` that every `ρ g` maps into itself is the restriction of `F` to `Z`, with the
restricted action.

## Main declarations

* `SymplecticGeometry.EquivariantStructure.pullbackAction`: for a map `f` with
  `f ∘ σ(g) = ρ(g) ∘ f`, the morphism `f^* F ⟶ σ(g)_* f^* F` by which `g` acts on the pullback,
  characterized on the images of sections of `F` under the unit
  (`EquivariantStructure.pullbackPushforwardUnit_app_comp_pullbackAction_app`) and on germs
  (`EquivariantStructure.pullbackAction_hom_app_germ_stalkPullbackIso_inv`): there `g` acts
  through the equivariant structure of `F`.
* `SymplecticGeometry.EquivariantStructure.pullback`: for a group `G`, the equivariant structure
  of `f^* F`, whose isomorphism of `g` has inverse `pullbackAction`, read through
  `TopCat.Sheaf.pushforwardObjIso` (`EquivariantStructure.pullback_iso_inv`), and is the action
  of `g⁻¹` on sections
  (`EquivariantStructure.pullback_iso_hom_app`); on the images of sections of `F` under the unit,
  `g` acts through `e`
  (`EquivariantStructure.pullbackPushforwardUnit_app_comp_pullback_iso_hom_app`), and on germs
  through `e` as well (`EquivariantStructure.pullback_iso_inv_app_germ_stalkPullbackIso_inv`).
* `SymplecticGeometry.EquivariantStructure.restrict`: the restriction of an equivariant sheaf to
  a subset that each `ρ g` maps into itself, for the restricted action `TopCat.restrictAction`
  (`EquivariantStructure.restrict_def`), with its action on stalks
  (`EquivariantStructure.restrict_iso_inv_app_germ_stalkPullbackIso_inv`).
* `SymplecticGeometry.EquivariantStructure.restrictOpen`: the restriction to an open `V` that each
  `ρ g` maps into itself, as the pullback along `V.ofHomVal` for the action
  `TopologicalSpace.Opens.restrictAction` on `TopCat.of V`
  (`EquivariantStructure.restrictOpen_def`), with its action on stalks
  (`EquivariantStructure.restrictOpen_iso_inv_app_germ_stalkPullbackIso_inv`).

## Implementation notes

The sections of a sheaf pushforward `σ(g)_* f^* F` over `V` are those of `f^* F` over
`σ(g)⁻¹ V` only after unfolding `TopCat.Sheaf.pushforward`. So the components of `pullbackAction`
are composed with the identification `TopCat.Sheaf.pushforwardObjObjIso` in the statements about
them, and `pullbackIso` reads `pullbackAction` through `TopCat.Sheaf.pushforwardObjIso`; then
every statement and every goal of the proofs typechecks without unfolding. The morphisms of
sheaves between pushforwards that the proofs compare with `pullbackAction` are composites of
components of `TopCat.Sheaf.pushforwardId`, `TopCat.Sheaf.pushforwardEq` and
`TopCat.Sheaf.pushforwardComp`, whose components are stated through the same identification.
-/

public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace SymplecticGeometry

open TopCat

variable {G : Type*} [Monoid G] {Y : TopCat.{u}} (ρ : G →* (Y ≃ₜ Y))

namespace EquivariantStructure

section Pullback

variable {ρ} {X : TopCat.{u}} {σ : G →* (X ≃ₜ X)}
  {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [Limits.HasColimits A]
  [Limits.HasLimits A] [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {F : Y.Sheaf A} (e : EquivariantStructure ρ F) (f : X ⟶ Y)

/-- The transpose `F ⟶ f_* σ(g)_* f^* F` of the action of `g` on the pullback `f^* F`: the
isomorphism `F ≅ ρ(g)_* F` of `g`, followed by the pushforward along `ρ g` of the unit
`F ⟶ f_* f^* F`, read through `f ∘ σ(g) = ρ(g) ∘ f`. -/
noncomputable def pullbackActionTranspose (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) :
    F.obj ⟶ (Presheaf.pushforward A f).obj
      ((Presheaf.pushforward A (actionHom σ g)).obj ((Sheaf.pullback A f).obj F).obj) :=
  (e.iso g).inv ≫ (Presheaf.pushforward A (actionHom ρ g)).map (Sheaf.pullbackPushforwardUnit f F) ≫
    (Presheaf.Pushforward.comp f (actionHom ρ g) _).inv ≫
      (Presheaf.pushforwardEq (actionHom_comp_eq_comp_actionHom f hf g).symm _).hom ≫
        (Presheaf.Pushforward.comp (actionHom σ g) f _).hom

/-- On sections over `U`, `pullbackActionTranspose` is the inverse of the isomorphism of `g`
followed by the unit over `ρ(g)⁻¹ U`, read over `f⁻¹ (ρ(g)⁻¹ U) = σ(g)⁻¹ (f⁻¹ U)`. -/
theorem pullbackActionTranspose_app (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) (U : Opens Y) :
    (e.pullbackActionTranspose f hf g).app (op U) =
      (e.iso g).inv.app (op U) ≫
        (Sheaf.pullbackPushforwardUnit f F).app (op ((Opens.map (actionHom ρ g)).obj U)) ≫
          ((Sheaf.pullback A f).obj F).obj.map
            (eqToHom (congrArg op (map_map_actionHom_obj f hf g U))) := by
  rw [pullbackActionTranspose, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
    NatTrans.comp_app, Presheaf.pushforwardEq_hom_app]
  -- the comparisons of pushforwards along composites are identities only after unfolding the
  -- pushforwards, so the goals that `Pushforward.comp_hom_app` would produce are ill-typed
  exact whisker_eq _ (whisker_eq _ ((Category.id_comp _).trans (Category.comp_id _)))

/-- The action of `g` on the pullback `f^* F` of a `G`-equivariant sheaf `F` along a map
`f` with `f ∘ σ(g) = ρ(g) ∘ f`, as a morphism `f^* F ⟶ σ(g)_* f^* F`: the morphism that the
adjunction between pullback and pushforward attaches to `pullbackActionTranspose`. -/
noncomputable def pullbackAction (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) :
    (Sheaf.pullback A f).obj F ⟶
      (Sheaf.pushforward A (actionHom σ g)).obj ((Sheaf.pullback A f).obj F) :=
  ((Sheaf.pullbackPushforwardAdjunction A f).homEquiv _ _).symm
    (ObjectProperty.homMk (e.pullbackActionTranspose f hf g))

theorem pullbackAction_def (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) :
    e.pullbackAction f hf g =
      ((Sheaf.pullbackPushforwardAdjunction A f).homEquiv _ _).symm
        (ObjectProperty.homMk (e.pullbackActionTranspose f hf g)) := (rfl)

/-- `pullbackAction` is the transpose of `pullbackActionTranspose`: the unit followed by the
pushforward of `pullbackAction` is `pullbackActionTranspose`. -/
theorem pullbackPushforwardUnit_comp_pullbackAction (hf : ∀ g x, f (σ g x) = ρ g (f x))
    (g : G) : Sheaf.pullbackPushforwardUnit f F ≫
      (Presheaf.pushforward A f).map (e.pullbackAction f hf g).hom =
        e.pullbackActionTranspose f hf g :=
  Sheaf.pullbackPushforwardUnit_comp_homEquiv_symm f _

/-- On the image under the unit `F ⟶ f_* f^* F` of a section of `F` over `U`, `g` acts on the
pullback through `e`: by the inverse of the isomorphism of `g`, followed by the unit over
`ρ(g)⁻¹ U`. The sections of `σ(g)_* f^* F` over `f⁻¹ U` are read through
`TopCat.Sheaf.pushforwardObjObjIso` as those of `f^* F` over `σ(g)⁻¹ (f⁻¹ U)`. -/
@[reassoc]
theorem pullbackPushforwardUnit_app_comp_pullbackAction_app (hf : ∀ g x, f (σ g x) = ρ g (f x))
    (g : G) (U : Opens Y) :
    (Sheaf.pullbackPushforwardUnit f F).app (op U) ≫
      (e.pullbackAction f hf g).hom.app (op ((Opens.map f).obj U)) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ g) _ _).hom =
      (e.iso g).inv.app (op U) ≫
        (Sheaf.pullbackPushforwardUnit f F).app (op ((Opens.map (actionHom ρ g)).obj U)) ≫
          ((Sheaf.pullback A f).obj F).obj.map
            (eqToHom (congrArg op (map_map_actionHom_obj f hf g U))) :=
  -- `pushforwardObjObjIso` is an identity, and the component of the pushforward along `f` of a
  -- morphism is its component on preimages only after unfolding, so this is a term
  (congrArg (_ ≫ _ ≫ ·) (Sheaf.pushforwardObjObjIso_hom_def _ _ _)).trans <|
    (Category.assoc _ _ _).symm.trans <| (Category.comp_id _).trans <|
      (NatTrans.congr_app (e.pullbackPushforwardUnit_comp_pullbackAction f hf g) (op U)).trans
        (e.pullbackActionTranspose_app f hf g U)

/-- The element `1` acts on the pullback by the identity: on sections over `V`, its action,
read through `TopCat.Sheaf.pushforwardObjObjIso`, is the restriction along `σ(1)⁻¹ V = V`. -/
theorem pullbackAction_hom_app_of_eq_one (hf : ∀ g x, f (σ g x) = ρ g (f x)) {g : G}
    (hg : g = 1) (V : Opens X) :
    (e.pullbackAction f hf g).hom.app (op V) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ g) _ V).hom =
      ((Sheaf.pullback A f).obj F).obj.map
        (eqToHom (congrArg op (by rw [hg]; exact (map_actionHom_one_obj σ V).symm))) := by
  subst hg
  -- the restriction along `σ(1)⁻¹ W = W`, as a morphism of sheaves
  have hβ_app (W : Opens X) :
      ((Sheaf.pushforwardId A).inv.app ((Sheaf.pullback A f).obj F) ≫
          (Sheaf.pushforwardEq A (actionHom_one σ).symm).hom.app _).hom.app (op W) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ 1) _ W).hom =
      ((Sheaf.pullback A f).obj F).obj.map
        (eqToHom (congrArg op (map_actionHom_one_obj σ W).symm)) := by
    rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc,
      Sheaf.pushforwardEq_hom_app_hom_app_comp_pushforwardObjObjIso_hom,
      Sheaf.pushforwardId_inv_app_hom_app_comp_pushforwardObjObjIso_hom_assoc, ← Functor.map_comp,
      eqToHom_trans]
  have hβ : e.pullbackAction f hf 1 = (Sheaf.pushforwardId A).inv.app _ ≫
      (Sheaf.pushforwardEq A (actionHom_one σ).symm).hom.app _ := by
    refine Sheaf.pullback_hom_ext' ?_
    refine NatTrans.ext (funext fun ⟨U⟩ ↦ ?_)
    rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app,
      Presheaf.pushforward_map_app,
      ← cancel_mono (Sheaf.pushforwardObjObjIso (actionHom σ 1) _ ((Opens.map f).obj U)).hom,
      Category.assoc, Category.assoc, pullbackPushforwardUnit_app_comp_pullbackAction_app,
      iso_one_inv_app, hβ_app, (Sheaf.pullbackPushforwardUnit f F).naturality_assoc,
      Presheaf.pushforward_obj_map, ← Functor.map_comp]
    exact congrArg (_ ≫ ·) (congrArg _ (Subsingleton.elim _ _))
  rw [hβ]
  exact hβ_app V

/-- The action of `g * h` on the pullback, on sections over `V`, is that of `g` over `V` followed by
that of `h` over `σ(g)⁻¹ V`, each read through `TopCat.Sheaf.pushforwardObjObjIso`, and the
restriction along `σ(h)⁻¹ (σ(g)⁻¹ V) = σ(g h)⁻¹ V`. -/
@[reassoc]
theorem pullbackAction_mul_hom_app (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g h : G)
    (V : Opens X) :
    (e.pullbackAction f hf (g * h)).hom.app (op V) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ (g * h)) _ V).hom =
      (e.pullbackAction f hf g).hom.app (op V) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ g) _ V).hom ≫
        (e.pullbackAction f hf h).hom.app (op ((Opens.map (actionHom σ g)).obj V)) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ h) _ _).hom ≫
          ((Sheaf.pullback A f).obj F).obj.map
            (eqToHom (congrArg op (map_actionHom_mul_obj σ g h V).symm)) := by
  have hcomp : e.pullbackAction f hf (g * h) =
      e.pullbackAction f hf g ≫
        (Sheaf.pushforward A (actionHom σ g)).map (e.pullbackAction f hf h) ≫
          (Sheaf.pushforwardCompIsoOfEq A (actionHom_mul σ g h).symm).hom.app _ := by
    refine Sheaf.pullback_hom_ext' ?_
    refine NatTrans.ext (funext fun ⟨U⟩ ↦ ?_)
    rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app,
      Presheaf.pushforward_map_app, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, NatTrans.comp_app,
      ← cancel_mono
        (Sheaf.pushforwardObjObjIso (actionHom σ (g * h)) _ ((Opens.map f).obj U)).hom]
    simp only [Category.assoc]
    rw [Sheaf.pushforwardCompIsoOfEq_hom_app_hom_app_comp_pushforwardObjObjIso_hom,
      Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom_assoc,
      pullbackPushforwardUnit_app_comp_pullbackAction_app_assoc,
      pullbackPushforwardUnit_app_comp_pullbackAction_app, iso_mul_inv_app_assoc,
      (e.pullbackAction f hf h).hom.naturality_assoc,
      Sheaf.pushforwardObjObjIso_hom_naturality_assoc]
    -- the naturality square names the open `f⁻¹ (ρ(g)⁻¹ U)` as `(Opens.map f).op.obj _`
    simp only [Functor.op_obj, Opposite.unop_op]
    rw [pullbackPushforwardUnit_app_comp_pullbackAction_app_assoc,
      (Sheaf.pullbackPushforwardUnit f F).naturality_assoc, Presheaf.pushforward_obj_map]
    simp only [← Functor.map_comp]
    exact congrArg (_ ≫ _ ≫ _ ≫ ·) (congrArg _ (Subsingleton.elim _ _))
  rw [hcomp, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app, Category.assoc, Category.assoc,
    Sheaf.pushforwardCompIsoOfEq_hom_app_hom_app_comp_pushforwardObjObjIso_hom,
    Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom_assoc]

/-- For `g * h = 1`, the action of `g` followed by that of `h`, each read through
`TopCat.Sheaf.pushforwardObjObjIso`, is the restriction of the sections of the pullback over `V`
to those over `σ(h)⁻¹ (σ(g)⁻¹ V) = V`. -/
@[reassoc]
theorem pullbackAction_hom_app_comp_hom_app_of_mul_eq_one (hf : ∀ g x, f (σ g x) = ρ g (f x))
    {g h : G} (hgh : g * h = 1) (V : Opens X) :
    (e.pullbackAction f hf g).hom.app (op V) ≫
      (Sheaf.pushforwardObjObjIso (actionHom σ g) _ V).hom ≫
      (e.pullbackAction f hf h).hom.app (op ((Opens.map (actionHom σ g)).obj V)) ≫
      (Sheaf.pushforwardObjObjIso (actionHom σ h) _ _).hom =
      ((Sheaf.pullback A f).obj F).obj.map (eqToHom (congrArg op
        ((map_actionHom_obj_of_eq_one σ (by rw [hgh, map_one]) V).symm.trans
          (map_actionHom_mul_obj σ g h V)))) := by
  rw [← cancel_mono (((Sheaf.pullback A f).obj F).obj.map
      (eqToHom (congrArg op (map_actionHom_mul_obj σ g h V).symm))),
    Category.assoc, Category.assoc, Category.assoc, ← e.pullbackAction_mul_hom_app f hf g h V,
    e.pullbackAction_hom_app_of_eq_one f hf hgh, ← Functor.map_comp]
  exact congrArg _ (Subsingleton.elim _ _)

/-- On germs, `g` acts on the pullback through `e`: for a section `s` of `F` over `U` and a point
`x` with `σ g x ∈ f⁻¹ U`, the germ at `x` of the image under `pullbackAction` of the pullback of
`s`, read as a section over `σ(g)⁻¹ (f⁻¹ U)` through `TopCat.Sheaf.pushforwardObjObjIso` and in
the stalk of `F` at `f x` through `TopCat.Sheaf.stalkPullbackIso`, is the germ at `f x` of the
image of `s` under the inverse of the isomorphism of `g` of `e`. -/
theorem pullbackAction_hom_app_germ_stalkPullbackIso_inv (hf : ∀ g x, f (σ g x) = ρ g (f x))
    (g : G) (U : Opens Y) (x : X)
    (hx : x ∈ (Opens.map (actionHom σ g)).obj ((Opens.map f).obj U)) :
    (Sheaf.pullbackPushforwardUnit f F).app (op U) ≫
      (e.pullbackAction f hf g).hom.app (op ((Opens.map f).obj U)) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ g) _ _).hom ≫
        ((Sheaf.pullback A f).obj F).presheaf.germ _ x hx ≫ (Sheaf.stalkPullbackIso _ f F x).inv =
      (e.iso g).inv.app (op U) ≫ F.presheaf.germ ((Opens.map (actionHom ρ g)).obj U) (f x)
        (by simpa [← hf] using hx) := by
  rw [pullbackPushforwardUnit_app_comp_pullbackAction_app_assoc]
  -- the restriction followed by the germ is a germ, and its image in the stalk of `F` is a germ
  refine whisker_eq _ (Eq.trans ?_ (Sheaf.germ_stalkPullbackIso_inv f F x _
    (by rwa [map_map_actionHom_obj f hf])))
  exact whisker_eq _ (Presheaf.germ_res'_assoc _ _ _ _ _)

end Pullback

end EquivariantStructure

end SymplecticGeometry

namespace SymplecticGeometry

open TopCat

section Group

variable {G : Type*} [Group G] {X Y : TopCat.{u}}

namespace EquivariantStructure

variable {σ : G →* (X ≃ₜ X)} {ρ : G →* (Y ≃ₜ Y)}
  {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [Limits.HasColimits A]
  [Limits.HasLimits A] [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {F : Y.Sheaf A} (e : EquivariantStructure ρ F) (f : X ⟶ Y)

/-- The isomorphism `σ(g)_* f^* F ≅ f^* F` of the equivariant structure on the pullback: its
inverse is `pullbackAction` of `g`, read through `TopCat.Sheaf.pushforwardObjIso`, and on sections
over `V` its forward map is `pullbackAction` of `g⁻¹` over `σ(g)⁻¹ V`, followed by the restriction
along `σ(g⁻¹)⁻¹ (σ(g)⁻¹ V) = V`. -/
noncomputable def pullbackIso (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) :
    (Presheaf.pushforward A (actionHom σ g)).obj ((Sheaf.pullback A f).obj F).obj ≅
      ((Sheaf.pullback A f).obj F).obj where
  hom :=
    { app V := (e.pullbackAction f hf g⁻¹).hom.app (op ((Opens.map (actionHom σ g)).obj V.unop)) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ g⁻¹) _ _).hom ≫
        ((Sheaf.pullback A f).obj F).obj.map
          (eqToHom (congrArg op (map_actionHom_inv_map_actionHom_obj σ g V.unop)))
      naturality V W i := by
        rw [Presheaf.pushforward_obj_map, (e.pullbackAction f hf g⁻¹).hom.naturality_assoc,
          Sheaf.pushforwardObjObjIso_hom_naturality_assoc]
        simp only [Category.assoc, ← Functor.map_comp]
        exact congrArg (_ ≫ _ ≫ ·) (congrArg _ (Subsingleton.elim _ _)) }
  inv := (e.pullbackAction f hf g).hom ≫ (Sheaf.pushforwardObjIso (actionHom σ g) _).hom
  hom_inv_id := by
    refine NatTrans.ext (funext fun ⟨V⟩ ↦ ?_)
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.id_app, Sheaf.pushforwardObjIso_hom_app]
    simp only [Category.assoc]
    rw [(e.pullbackAction f hf g).hom.naturality_assoc,
      Sheaf.pushforwardObjObjIso_hom_naturality,
      pullbackAction_hom_app_comp_hom_app_of_mul_eq_one_assoc e f hf (inv_mul_cancel g)]
    exact Presheaf.map_comp_map_eq_id _ _ _
  inv_hom_id := by
    refine NatTrans.ext (funext fun ⟨V⟩ ↦ ?_)
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.id_app, Sheaf.pushforwardObjIso_hom_app]
    simp only [Category.assoc]
    rw [pullbackAction_hom_app_comp_hom_app_of_mul_eq_one_assoc e f hf (mul_inv_cancel g)]
    exact Presheaf.map_comp_map_eq_id _ _ _

theorem pullbackIso_inv (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) :
    (e.pullbackIso f hf g).inv =
      (e.pullbackAction f hf g).hom ≫ (Sheaf.pushforwardObjIso (actionHom σ g) _).hom := (rfl)

/-- On sections over `V`, the inverse of `pullbackIso` of `g` is the action of `g` over `V`,
read through `TopCat.Sheaf.pushforwardObjObjIso`. -/
@[reassoc]
theorem pullbackIso_inv_app (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) (V : Opens X) :
    (e.pullbackIso f hf g).inv.app (op V) =
      (e.pullbackAction f hf g).hom.app (op V) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ g) _ V).hom := by
  rw [pullbackIso_inv, NatTrans.comp_app, Sheaf.pushforwardObjIso_hom_app]

/-- On sections over `V`, the forward map of `pullbackIso` of `g` is the action of `g⁻¹` over
`σ(g)⁻¹ V`, read through `TopCat.Sheaf.pushforwardObjObjIso`, followed by the restriction along
`σ(g⁻¹)⁻¹ (σ(g)⁻¹ V) = V`. -/
theorem pullbackIso_hom_app (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) (V : Opens X) :
    (e.pullbackIso f hf g).hom.app (op V) =
      (e.pullbackAction f hf g⁻¹).hom.app (op ((Opens.map (actionHom σ g)).obj V)) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ g⁻¹) _ _).hom ≫
        ((Sheaf.pullback A f).obj F).obj.map
          (eqToHom (congrArg op (map_actionHom_inv_map_actionHom_obj σ g V))) := (rfl)

/-- The pullback `f^* F` of a `G`-equivariant sheaf `F` along a `G`-equivariant map `f` is
`G`-equivariant: the isomorphism `σ(g)_* f^* F ≅ f^* F` of `g` is `pullbackIso`, whose inverse
`pullbackAction` is characterized on the images of sections of `F` by
`pullbackPushforwardUnit_app_comp_pullbackAction_app`: there `g` acts through `e`. -/
noncomputable def pullback (hf : ∀ g x, f (σ g x) = ρ g (f x)) :
    EquivariantStructure σ ((Sheaf.pullback A f).obj F) :=
  mk' σ (e.pullbackIso f hf)
    (fun V ↦ by
      rw [← cancel_epi ((e.pullbackIso f hf 1).inv.app (op V)), Iso.inv_hom_id_app,
        pullbackIso_inv_app, e.pullbackAction_hom_app_of_eq_one f hf rfl]
      exact (Presheaf.map_comp_map_eq_id _ _ _).symm)
    (fun g h V ↦ by
      rw [← cancel_epi ((e.pullbackIso f hf (g * h)).inv.app (op V)), Iso.inv_hom_id_app,
        pullbackIso_inv_app, Category.assoc, e.pullbackAction_mul_hom_app_assoc f hf g h V]
      simp only [Presheaf.map_comp_map_eq_id_assoc]
      rw [← pullbackIso_inv_app_assoc e f hf g, ← pullbackIso_inv_app_assoc e f hf h,
        Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app])

@[simp]
theorem pullback_iso (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) :
    (e.pullback f hf).iso g = e.pullbackIso f hf g :=
  mk'_iso _ _ _ g

theorem pullback_iso_inv (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) :
    ((e.pullback f hf).iso g).inv =
      (e.pullbackAction f hf g).hom ≫ (Sheaf.pushforwardObjIso (actionHom σ g) _).hom := by
  rw [pullback_iso, pullbackIso_inv]

/-- On germs, `g` acts on the pullback through `e`: for a section `s` of `F` over `U` and a point
`x` with `σ g x ∈ f⁻¹ U`, the germ at `x` of the image of the pullback of `s` under the inverse
of the isomorphism of `g` of `pullback`, read in the stalk of `F` at `f x` through
`TopCat.Sheaf.stalkPullbackIso`, is the germ at `f x` of the image of `s` under the inverse of
the isomorphism of `g` of `e`. -/
theorem pullback_iso_inv_app_germ_stalkPullbackIso_inv (hf : ∀ g x, f (σ g x) = ρ g (f x))
    (g : G) (U : Opens Y) (x : X)
    (hx : x ∈ (Opens.map (actionHom σ g)).obj ((Opens.map f).obj U)) :
    (Sheaf.pullbackPushforwardUnit f F).app (op U) ≫
      ((e.pullback f hf).iso g).inv.app (op ((Opens.map f).obj U)) ≫
        ((Sheaf.pullback A f).obj F).presheaf.germ _ x hx ≫ (Sheaf.stalkPullbackIso _ f F x).inv =
      (e.iso g).inv.app (op U) ≫ F.presheaf.germ ((Opens.map (actionHom ρ g)).obj U) (f x)
        (by simpa [← hf] using hx) := by
  rw [pullback_iso_inv, NatTrans.comp_app, Sheaf.pushforwardObjIso_hom_app, Category.assoc]
  exact e.pullbackAction_hom_app_germ_stalkPullbackIso_inv f hf g U x hx

/-- On the image under the unit `F ⟶ f_* f^* F` of a section of `F` over `U`, the inverse of the
isomorphism of `g` of `pullback` is the inverse of the isomorphism of `g` of `e`, followed by the
unit over `ρ(g)⁻¹ U` and the restriction along `f⁻¹ (ρ(g)⁻¹ U) = σ(g)⁻¹ (f⁻¹ U)`. -/
@[reassoc]
theorem pullbackPushforwardUnit_app_comp_pullback_iso_inv_app
    (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) (U : Opens Y) :
    (Sheaf.pullbackPushforwardUnit f F).app (op U) ≫
        ((e.pullback f hf).iso g).inv.app (op ((Opens.map f).obj U)) =
      (e.iso g).inv.app (op U) ≫
        (Sheaf.pullbackPushforwardUnit f F).app (op ((Opens.map (actionHom ρ g)).obj U)) ≫
          ((Sheaf.pullback A f).obj F).obj.map
            (eqToHom (congrArg op (map_map_actionHom_obj f hf g U))) := by
  rw [pullback_iso_inv, NatTrans.comp_app, Sheaf.pushforwardObjIso_hom_app]
  exact e.pullbackPushforwardUnit_app_comp_pullbackAction_app f hf g U

/-- On the image under the unit `F ⟶ f_* f^* F` of a section of `F` over `ρ(g)⁻¹ U`, restricted
along `f⁻¹ (ρ(g)⁻¹ U) = σ(g)⁻¹ (f⁻¹ U)`, the isomorphism of `g` of `pullback` is the isomorphism
of `g` of `e`, followed by the unit over `U`. -/
@[reassoc]
theorem pullbackPushforwardUnit_app_comp_pullback_iso_hom_app
    (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) (U : Opens Y) :
    (Sheaf.pullbackPushforwardUnit f F).app (op ((Opens.map (actionHom ρ g)).obj U)) ≫
        ((Sheaf.pullback A f).obj F).obj.map
          (eqToHom (congrArg op (map_map_actionHom_obj f hf g U))) ≫
        ((e.pullback f hf).iso g).hom.app (op ((Opens.map f).obj U)) =
      (e.iso g).hom.app (op U) ≫ (Sheaf.pullbackPushforwardUnit f F).app (op U) := by
  rw [← cancel_epi ((e.iso g).inv.app (op U)), Iso.inv_hom_id_app_assoc,
    ← pullbackPushforwardUnit_app_comp_pullback_iso_inv_app_assoc e f hf, Iso.inv_hom_id_app]
  -- the identity is that of the sections of `f^* F` over `f⁻¹ U`, the target of the unit only
  -- after unfolding the pushforward along `f`
  exact Category.comp_id _

/-- On sections over `V`, the isomorphism of `g` of `pullback` is the action of `g⁻¹` over
`σ(g)⁻¹ V`, read through `TopCat.Sheaf.pushforwardObjObjIso`, followed by the restriction along
`σ(g⁻¹)⁻¹ (σ(g)⁻¹ V) = V`. -/
theorem pullback_iso_hom_app (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) (V : Opens X) :
    ((e.pullback f hf).iso g).hom.app (op V) =
      (e.pullbackAction f hf g⁻¹).hom.app (op ((Opens.map (actionHom σ g)).obj V)) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ g⁻¹) _ _).hom ≫
        ((Sheaf.pullback A f).obj F).obj.map
          (eqToHom (congrArg op (map_actionHom_inv_map_actionHom_obj σ g V))) := by
  rw [pullback_iso, pullbackIso_hom_app]

/-- The restriction of a `G`-equivariant sheaf `F` on `Y` to a subset `Z` that each `ρ g` maps
into itself: the pullback of `F` along the inclusion `Z → Y`, with the equivariant structure
`EquivariantStructure.pullback` for the restricted action `TopCat.restrictAction ρ Z hZ`. -/
noncomputable def restrict (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) :
    EquivariantStructure (restrictAction ρ Z hZ)
      ((Sheaf.pullback A (ofHom (ContinuousMap.subtypeVal Z))).obj F) :=
  e.pullback _ (ofHom_subtypeVal_restrictAction ρ Z hZ)

theorem restrict_def (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) :
    e.restrict Z hZ =
      e.pullback (ofHom (ContinuousMap.subtypeVal Z)) (ofHom_subtypeVal_restrictAction ρ Z hZ) :=
  (rfl)

theorem restrict_iso_inv (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) (g : G) :
    ((e.restrict Z hZ).iso g).inv =
      (e.pullbackAction _ (ofHom_subtypeVal_restrictAction ρ Z hZ) g).hom ≫
        (Sheaf.pushforwardObjIso (actionHom (restrictAction ρ Z hZ) g) _).hom := by
  rw [restrict_def, pullback_iso_inv]

/-- On stalks, `g` acts on the restriction of `F` to `Z` through `e`: for a section `s` of `F`
over `U` and a point `z` of `Z` with `ρ g z ∈ U`, the germ at `z` of the image of the
restriction of `s` under the inverse of the isomorphism of `g`, read in the stalk of `F` at `z`
through `TopCat.Sheaf.stalkPullbackIso`, is the germ at `z` of the image of `s` under the
inverse of the isomorphism of `g` of `e`. -/
theorem restrict_iso_inv_app_germ_stalkPullbackIso_inv (Z : Set Y)
    (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) (g : G) (U : Opens Y) (z : TopCat.of Z)
    (hz : z ∈ (Opens.map (actionHom (restrictAction ρ Z hZ) g)).obj
      ((Opens.map (ofHom (ContinuousMap.subtypeVal Z))).obj U)) :
    (Sheaf.pullbackPushforwardUnit (ofHom (ContinuousMap.subtypeVal Z)) F).app (op U) ≫
      ((e.restrict Z hZ).iso g).inv.app
          (op ((Opens.map (ofHom (ContinuousMap.subtypeVal Z))).obj U)) ≫
        ((Sheaf.pullback A (ofHom (ContinuousMap.subtypeVal Z))).obj F).presheaf.germ _ z hz ≫
          (Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal Z)) F z).inv =
      (e.iso g).inv.app (op U) ≫ F.presheaf.germ ((Opens.map (actionHom ρ g)).obj U)
        (ofHom (ContinuousMap.subtypeVal Z) z)
        (by rw [← map_map_actionHom_obj _ (ofHom_subtypeVal_restrictAction ρ Z hZ)] at hz
            exact hz) :=
  e.pullback_iso_inv_app_germ_stalkPullbackIso_inv _ _ g U z hz

/-- The restriction of a `G`-equivariant sheaf `F` on `Y` to an open `V` that each `ρ g` maps into
itself: the pullback of `F` along the inclusion `V.ofHomVal`, with the equivariant structure
`EquivariantStructure.pullback` for the restricted action `V.restrictAction ρ hV` on `TopCat.of V`.
Unlike `EquivariantStructure.restrict`, which lives on `TopCat.of ↥(V : Set Y)`, it lives on the
source of `V.ofHomVal`. -/
noncomputable def restrictOpen (V : Opens Y) (hV : ∀ g, Set.MapsTo (ρ g) V V) :
    EquivariantStructure (V.restrictAction ρ hV) ((Sheaf.pullback A V.ofHomVal).obj F) :=
  e.pullback _ (Opens.ofHomVal_restrictAction ρ V hV)

theorem restrictOpen_def (V : Opens Y) (hV : ∀ g, Set.MapsTo (ρ g) V V) :
    e.restrictOpen V hV = e.pullback V.ofHomVal (Opens.ofHomVal_restrictAction ρ V hV) :=
  (rfl)

theorem restrictOpen_iso_inv (V : Opens Y) (hV : ∀ g, Set.MapsTo (ρ g) V V) (g : G) :
    ((e.restrictOpen V hV).iso g).inv =
      (e.pullbackAction _ (Opens.ofHomVal_restrictAction ρ V hV) g).hom ≫
        (Sheaf.pushforwardObjIso (actionHom (V.restrictAction ρ hV) g) _).hom := by
  rw [restrictOpen_def, pullback_iso_inv]

/-- On stalks, `g` acts on the restriction of `F` to the open `V` through `e`: for a section `s`
of `F` over `U` and a point `z` of `V` with `ρ g z ∈ U`, the germ at `z` of the image of the
restriction of `s` under the inverse of the isomorphism of `g`, read in the stalk of `F` at `z`
through `TopCat.Sheaf.stalkPullbackIso`, is the germ at `z` of the image of `s` under the
inverse of the isomorphism of `g` of `e`. -/
theorem restrictOpen_iso_inv_app_germ_stalkPullbackIso_inv (V : Opens Y)
    (hV : ∀ g, Set.MapsTo (ρ g) V V) (g : G) (U : Opens Y) (z : TopCat.of V)
    (hz : z ∈ (Opens.map (actionHom (V.restrictAction ρ hV) g)).obj
      ((Opens.map V.ofHomVal).obj U)) :
    (Sheaf.pullbackPushforwardUnit V.ofHomVal F).app (op U) ≫
      ((e.restrictOpen V hV).iso g).inv.app (op ((Opens.map V.ofHomVal).obj U)) ≫
        ((Sheaf.pullback A V.ofHomVal).obj F).presheaf.germ _ z hz ≫
          (Sheaf.stalkPullbackIso _ V.ofHomVal F z).inv =
      (e.iso g).inv.app (op U) ≫ F.presheaf.germ ((Opens.map (actionHom ρ g)).obj U)
        (V.ofHomVal z)
        (by rw [← map_map_actionHom_obj _ (Opens.ofHomVal_restrictAction ρ V hV)] at hz
            exact hz) :=
  e.pullback_iso_inv_app_germ_stalkPullbackIso_inv _ _ g U z hz

end EquivariantStructure

/-- The germ description of the restriction, for a sheaf of modules restricted to an open subset
`W` that the action maps into itself. -/
example {k : Type u} [CommRing k] {G : Type*} [Group G] {Y : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)}
    {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) (W : Opens Y)
    (hW : ∀ g, Set.MapsTo (ρ g) W W) (g : G) (U : Opens Y) (z : TopCat.of (W : Set Y))
    (hz : z ∈ (Opens.map (actionHom (restrictAction ρ W hW) g)).obj
      ((Opens.map (ofHom (ContinuousMap.subtypeVal (W : Set Y)))).obj U))
    (hz' : (z : Y) ∈ (Opens.map (actionHom ρ g)).obj U) :
    (Sheaf.pullbackPushforwardUnit (ofHom (ContinuousMap.subtypeVal (W : Set Y))) F).app (op U) ≫
      ((e.restrict W hW).iso g).inv.app
          (op ((Opens.map (ofHom (ContinuousMap.subtypeVal (W : Set Y)))).obj U)) ≫
        ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (W : Set Y)))).obj F).presheaf.germ
            _ z hz ≫
          (Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal (W : Set Y))) F z).inv =
      (e.iso g).inv.app (op U) ≫ F.presheaf.germ ((Opens.map (actionHom ρ g)).obj U) (z : Y) hz' :=
  e.restrict_iso_inv_app_germ_stalkPullbackIso_inv W hW g U z hz

end Group

end SymplecticGeometry

end
