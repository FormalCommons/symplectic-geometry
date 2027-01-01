/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.KSheaf.Equivalence
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Stalk
public import SymplecticGeometry.Topology.Sheaves.Stalks.Basic
public import TauCeti.Topology.Sheaves.KSheaf.Pullback

/-!
# Pulling back the sheaf of a K-sheaf along an injective map

Let `f : X ⟶ Y` be a continuous map and `F` a K-presheaf on `Y`. A section over an open `U ⊆ Y`
of the presheaf `F.toPresheaf` is a compatible family of values of `F` on the compact subsets of
`U`; reading it on the images `f(L)` of the compact subsets `L ⊆ f⁻¹(U)` gives a section over
`f⁻¹(U)` of the presheaf of Tau Ceti's pullback `f^* F`, whose value on `L` is `F(f(L))`. This is
a morphism of presheaves `F.toPresheaf ⟶ f_* (f^* F).toPresheaf`
(`TopCat.KPresheaf.toPresheafPushforwardPullback`), natural in `F`. Its components are Tau Ceti's
`TopCat.KPresheaf.toPresheafPullbackMap` for the inclusion `f(f⁻¹(U)) ⊆ U`.

For a K-sheaf `G` on `Y`, with `X` and `Y` Hausdorff and locally compact and `f` injective, the
adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction` turns this morphism into a morphism from
Mathlib's sheaf pullback of the sheaf of `G` to the sheaf of the K-sheaf `f^* G`. At a point `x`,
the stalk of the first is the stalk of the sheaf of `G` at `f x`
(`TopCat.Sheaf.stalkPullbackIso`), which is `G({f x})` (`TopCat.KSheaf.sheafStalkIso`), and the
stalk of the second is `(f^* G)({x}) = G(f({x}))`; the morphism is the identity of `G({f x})`
between them. So it is an isomorphism on stalks, hence an isomorphism of sheaves, natural in `G`
(`TopCat.Sheaf.sheafEquivKSheafInversePullbackIso`): the sheaf pullback of the sheaf of a K-sheaf
is the sheaf of the K-sheaf pullback. In particular this holds for the inclusion of a closed
subset.

This is the analogue, for injective maps, of the comparison for open embeddings
`TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso` (`KSheaf/Restrict.lean`).

## Main definitions

* `TopCat.KPresheaf.toPresheafPushforwardPullback`: the morphism
  `F.toPresheaf ⟶ f_* (f^* F).toPresheaf` reading a section on the images of compact sets.
* `TopCat.Sheaf.sheafEquivKSheafInversePullbackIso`: for an injective continuous map `f` of
  locally compact Hausdorff spaces, the sheaf pullback along `f` of the sheaf of a K-sheaf `G` on
  `Y` is, naturally in `G`, the sheaf of `f^* G`.
* `TopCat.Sheaf.pullbackKSheafIso`: the same, read on K-sheaves: the K-sheaf of the sheaf pullback
  along `f` of the sheaf of `G` is `f^* G`.
* `TopCat.Sheaf.pullbackObjIsoOfKSheafPullbackIso`: an isomorphism `f^* G ≅ g^* H` of
  pulled-back K-sheaves gives one between the sheaf pullbacks of the sheaves of `G` and `H`.

## Main results

* `TopCat.KPresheaf.toPresheafPushforwardPullback_naturality`: the morphism
  `F.toPresheaf ⟶ f_* (f^* F).toPresheaf` is natural in `F`.
* `TopCat.Sheaf.sheafEquivKSheafInversePullbackIso_hom_app_kRestrict`: the component of the
  isomorphism at `G` sends the image under the unit `P ⟶ f_* f^* P` of a section `s` over `U`
  of the sheaf `P` of `G` to the section of the sheaf of `f^* G` whose component on a compact
  `L ⊆ f⁻¹(U)` is the component of `s` on `f(L)`.
* `TopCat.Sheaf.sheafEquivKSheafInversePullbackIso_hom_app_comp_map_app_kRestrict`: the same,
  followed by the morphism of sheaves that a morphism of K-sheaves `f^* G ⟶ H` gives, as
  `TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso_hom_app_comp_map_app_kRestrict` does for
  open embeddings.
* `TopCat.Sheaf.pullbackPushforwardUnit_app_kGerm_comp`: the isomorphism `pullbackKSheafIso` on
  the germs of the pullbacks of sections.
* `TopCat.Sheaf.stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_sheafStalkIso_hom`:
  on stalks at `x`, read through `TopCat.Sheaf.stalkPullbackIso` and `TopCat.KSheaf.sheafStalkIso`,
  with `(f^* G)({x})` read as `G({f x})` (`TopCat.KSheaf.pullback_obj_obj_obj_singleton`), the
  component of the isomorphism at `G` is the identity.
* `stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_map_comp_inv_app`: for a
  morphism `α : f^* G ⟶ g^* H` of pulled-back K-sheaves, the morphism of sheaf pullbacks that it
  gives, on stalks at `x`, read in the same way, is the component of `α` on `{x}`.
* `TopCat.Sheaf.stalkFunctor_map_pullbackObjIsoOfKSheafPullbackIso_hom_comp_sheafStalkIso_hom`:
  the same for the isomorphism `pullbackObjIsoOfKSheafPullbackIso hf hg e` and the component of
  `e` on `{x}`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.1, Lemma A.1.8, and Appendix A.3,
  Definition A.3.6.
-/

public section

universe w v u

open CategoryTheory Limits Opposite TopologicalSpace

namespace TopCat

namespace KPresheaf

variable {C : Type u} [Category.{v} C] [HasLimitsOfSize.{w, w} C] {X Y : TopCat.{w}}
  (f : X ⟶ Y) (F : KPresheaf C Y)

/-- For a continuous map `f : X ⟶ Y` and a K-presheaf `F` on `Y`, the morphism of presheaves on
`Y` from `F.toPresheaf` to the pushforward along `f` of the presheaf of the pullback `f^* F`:
it sends a section over `U` to the section over `f⁻¹(U)` whose component on a compact
`L ⊆ f⁻¹(U)` is the component of the given section on `f(L)`
(`TopCat.KPresheaf.toPresheafPushforwardPullback_app_kRestrict`). -/
noncomputable def toPresheafPushforwardPullback :
    F.toPresheaf ⟶ (Presheaf.pushforward C f).obj ((pullback f).obj F).toPresheaf where
  app U := F.toPresheafPullbackMap f (Set.image_preimage_subset f U.unop)
  naturality _ _ i := F.toPresheaf_map_toPresheafPullbackMap f i.unop
    ((Opens.map f).map i.unop) _ _

/-- `toPresheafPushforwardPullback f F` sends a section over `U` to the section over `f⁻¹(U)`
whose component on a compact `L ⊆ f⁻¹(U)` is the component of the given section on `f(L)`. -/
-- Stated in the type of the right side, which is that of the left side only up to unfolding
-- `pullback` and the pushforward, so that `simp only` with this lemma proves its statement. The
-- objects of the composite are pinned to those of the left side, so that the `_assoc` form is
-- unchanged.
@[reassoc (attr := simp)]
theorem toPresheafPushforwardPullback_app_kRestrict (U : Opens Y) (L : Compacts X)
    (hL : (L : Set X) ⊆ (Opens.map f).obj U) :
    Eq (α := F.toPresheafObj U ⟶ F.obj (op (Compacts.map f f.hom.continuous L)))
      (CategoryStruct.comp (X := F.toPresheaf.obj (op U))
        (Y := ((Presheaf.pushforward C f).obj ((pullback f).obj F).toPresheaf).obj (op U))
        (Z := ((pullback f).obj F).obj (op L))
        ((toPresheafPushforwardPullback f F).app (op U))
        (((pullback f).obj F).kRestrict ((Opens.map f).obj U) L hL))
      (F.kRestrict U (Compacts.map f f.hom.continuous L)
        (by rw [Compacts.coe_map]; exact Set.image_subset_iff.2 hL)) :=
  F.toPresheafPullbackMap_kRestrict f _ L hL

variable {F} in
/-- `toPresheafPushforwardPullback` is natural in the K-presheaf: for a morphism `φ : F ⟶ F'`,
the map of presheaves that `φ` gives, followed by the comparison for `F'`, is the comparison for
`F` followed by the pushforward of the map of presheaves that `f^* φ` gives. -/
@[reassoc]
theorem toPresheafPushforwardPullback_naturality {F' : KPresheaf C Y} (φ : F ⟶ F') :
    toPresheafFunctorMap φ ≫ toPresheafPushforwardPullback f F' =
      toPresheafPushforwardPullback f F ≫
        (Presheaf.pushforward C f).map (toPresheafFunctorMap ((pullback f).map φ)) :=
  NatTrans.ext <| funext fun ⟨U⟩ ↦ ((pullback f).obj F').toPresheaf_hom_ext fun L hL ↦ by
    -- both sides are the component of a section of `F` on `f(L)`, followed by `φ` there
    refine (Category.assoc _ _ _).trans <| (whisker_eq _
      (toPresheafPushforwardPullback_app_kRestrict f F' U L hL)).trans <|
        (toPresheafFunctorMap_app_kRestrict φ U _ _).trans ?_
    exact ((Category.assoc _ _ _).trans <| (whisker_eq _
      (toPresheafFunctorMap_app_kRestrict ((pullback f).map φ) _ L hL)).trans
        (toPresheafPushforwardPullback_app_kRestrict_assoc f F U L hL _)).symm

end KPresheaf

namespace KSheaf

variable {C : Type u} [Category.{w} C] {X Y : TopCat.{w}} [T2Space X] [LocallyCompactSpace X]
  [T2Space Y] {f : X ⟶ Y} (hf : Function.Injective f) (G : KSheaf C Y)

/-- The value of the pulled-back K-sheaf `f^* G` on a compact `L ⊆ X` is the value of `G` on
`f(L)`. The two are equal by definition; through `eqToHom` of this equation, a component of a
section of `G` on `f(L)` composes with a morphism out of `(f^* G)(L)` without unfolding
`TopCat.KSheaf.pullback`. -/
theorem pullback_obj_obj_obj (L : Compacts X) :
    ((pullback f hf).obj G).obj.obj (op L) = G.obj.obj (op (L.map f f.hom.continuous)) :=
  (rfl)

/-- The `eqToHom` of `pullback_obj_obj_obj`, read from `G(f(L))` to `(f^* G)(L)`, is an identity:
followed by a morphism `g` out of `(f^* G)(L)`, it gives `g`. -/
theorem eqToHom_pullback_obj_obj_obj_symm_comp (L : Compacts X) {Z : C}
    (g : ((pullback f hf).obj G).obj.obj (op L) ⟶ Z) :
    eqToHom (pullback_obj_obj_obj hf G L).symm ≫ g = g :=
  (eq_whisker (eqToHom_refl _ _) g).trans (Category.id_comp g)

/-- The value of the pulled-back K-sheaf `f^* G` on a point `{x}` is the value of `G` on the
point `{f x}`. Through `eqToHom` of this equality, composites that pass from the values of `f^* G`
to those of `G` have the same middle objects on both sides, so that `rw` can reassociate them. -/
theorem pullback_obj_obj_obj_singleton (x : X) :
    ((pullback f hf).obj G).obj.obj (op {x}) = G.obj.obj (op {f x}) := by
  rw [pullback_obj_obj, KPresheaf.pullback_obj_obj, unop_op, Compacts.map_singleton]

/-- `eqToHom` of `pullback_obj_obj_obj_singleton` is the map of `G` along `f({x}) = {f x}`. -/
theorem eqToHom_pullback_obj_obj_obj_singleton (x : X) :
    eqToHom (pullback_obj_obj_obj_singleton hf G x) =
      G.obj.map (eqToHom (congrArg op (Compacts.map_singleton f.hom.continuous x))) := by
  -- the two sides are `eqToHom`s of equal objects, written in two ways
  exact (eqToHom_map _ _).symm

end KSheaf

namespace Sheaf

variable {C : Type u} [Category.{w} C] {FC : C → C → Type*} {CC : C → Type w}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{w} C FC] [HasColimits C]
  [HasLimits C] [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms] {X Y : TopCat.{w}}
  [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
  {f : X ⟶ Y} (hf : Function.Injective f) (G : KSheaf C Y)

/-- `TopCat.KPresheaf.toPresheafPushforwardPullback` as a morphism from the sheaf of a K-sheaf `G`
to the pushforward of the sheaf of `f^* G`. -/
private noncomputable abbrev toPushforwardPullback :
    (sheafEquivKSheaf C Y).inverse.obj G ⟶
      (pushforward C f).obj ((sheafEquivKSheaf C X).inverse.obj ((KSheaf.pullback f hf).obj G)) :=
  ObjectProperty.homMk (KPresheaf.toPresheafPushforwardPullback f G.obj)

private lemma toPushforwardPullback_naturality {G G' : KSheaf C Y} (φ : G ⟶ G') :
    (sheafEquivKSheaf C Y).inverse.map φ ≫ toPushforwardPullback hf G' =
      toPushforwardPullback hf G ≫ (pushforward C f).map
        ((sheafEquivKSheaf C X).inverse.map ((KSheaf.pullback f hf).map φ)) :=
  ObjectProperty.hom_ext _ (KPresheaf.toPresheafPushforwardPullback_naturality f φ.hom)

/-- The comparison morphism from the sheaf pullback of the sheaf of `G` to the sheaf of `f^* G`,
transposed from `toPushforwardPullback` by the adjunction. -/
private noncomputable abbrev pullbackToSheafPullback :
    (pullback C f).obj ((sheafEquivKSheaf C Y).inverse.obj G) ⟶
      (sheafEquivKSheaf C X).inverse.obj ((KSheaf.pullback f hf).obj G) :=
  ((pullbackPushforwardAdjunction C f).homEquiv _ _).symm (toPushforwardPullback hf G)

private lemma pullbackToSheafPullback_naturality {G G' : KSheaf C Y} (φ : G ⟶ G') :
    (pullback C f).map ((sheafEquivKSheaf C Y).inverse.map φ) ≫ pullbackToSheafPullback hf G' =
      pullbackToSheafPullback hf G ≫
        (sheafEquivKSheaf C X).inverse.map ((KSheaf.pullback f hf).map φ) := by
  rw [pullbackToSheafPullback, pullbackToSheafPullback,
    ← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm,
    toPushforwardPullback_naturality]

private lemma stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackToSheafPullback (x : X) :
    (stalkPullbackIso _ f ((sheafEquivKSheaf C Y).inverse.obj G) x).hom ≫
      (Presheaf.stalkFunctor C x).map (pullbackToSheafPullback hf G).hom ≫
        (KSheaf.sheafStalkIso ((KSheaf.pullback f hf).obj G) x).hom ≫
          eqToHom (KSheaf.pullback_obj_obj_obj_singleton hf G x) =
      (KSheaf.sheafStalkIso G (f x)).hom := by
  refine Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
  rw [germ_stalkPullbackIso_hom_assoc, Presheaf.stalkFunctor_map_germ_assoc,
    KSheaf.germ_sheafStalkIso_hom_assoc, KSheaf.germ_sheafStalkIso_hom,
    KSheaf.eqToHom_pullback_obj_obj_obj_singleton]
  -- the source of the component of the comparison is a value of the pushforward, and the target
  -- of the component of `G` on `f({x})` is the source of the map of `G` along `f({x}) = {f x}`,
  -- written as the value of `f^* G` on `{x}`: these agree only by unfolding, so the steps are
  -- composed as terms
  exact (pullbackPushforwardUnit_app_comp_homEquiv_symm_app_assoc f (toPushforwardPullback hf G) U
    _).trans ((KPresheaf.toPresheafPushforwardPullback_app_kRestrict_assoc f G.obj U {x} _
      _).trans (G.obj.kRestrict_map _ _ _))

private lemma isIso_stalkFunctor_map_pullbackToSheafPullback (x : X) :
    IsIso ((Presheaf.stalkFunctor C x).map (pullbackToSheafPullback hf G).hom) := by
  have : IsIso ((stalkPullbackIso _ f ((sheafEquivKSheaf C Y).inverse.obj G) x).hom ≫
      (Presheaf.stalkFunctor C x).map (pullbackToSheafPullback hf G).hom ≫
        (KSheaf.sheafStalkIso ((KSheaf.pullback f hf).obj G) x).hom ≫
          eqToHom (KSheaf.pullback_obj_obj_obj_singleton hf G x)) := by
    rw [stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackToSheafPullback]
    exact Iso.isIso_hom _
  have := IsIso.of_isIso_comp_left
    (stalkPullbackIso _ f ((sheafEquivKSheaf C Y).inverse.obj G) x).hom
    ((Presheaf.stalkFunctor C x).map (pullbackToSheafPullback hf G).hom ≫
      (KSheaf.sheafStalkIso ((KSheaf.pullback f hf).obj G) x).hom ≫
        eqToHom (KSheaf.pullback_obj_obj_obj_singleton hf G x))
  exact IsIso.of_isIso_comp_right _
    ((KSheaf.sheafStalkIso ((KSheaf.pullback f hf).obj G) x).hom ≫
      eqToHom (KSheaf.pullback_obj_obj_obj_singleton hf G x))

private lemma isIso_pullbackToSheafPullback : IsIso (pullbackToSheafPullback hf G) := by
  have := isIso_stalkFunctor_map_pullbackToSheafPullback hf G
  exact Presheaf.isIso_of_stalkFunctor_map_iso _

/-- **The sheaf of a pulled-back K-sheaf is the sheaf pullback.** Let `f : X ⟶ Y` be an injective
continuous map of locally compact Hausdorff spaces, such as a closed embedding. The sheaf
pullback along `f` of the sheaf of a K-sheaf `G` on `Y` is, naturally in `G`, the sheaf of the
K-sheaf `f^* G`, whose value on a compact `L ⊆ X` is `G(f(L))`.

Its components are described on sections by
`TopCat.Sheaf.sheafEquivKSheafInversePullbackIso_hom_app_kRestrict`. -/
noncomputable def sheafEquivKSheafInversePullbackIso :
    (sheafEquivKSheaf C Y).inverse ⋙ pullback C f ≅
      KSheaf.pullback f hf ⋙ (sheafEquivKSheaf C X).inverse :=
  NatIso.ofComponents
    (fun G ↦ haveI := isIso_pullbackToSheafPullback hf G; asIso (pullbackToSheafPullback hf G))
    fun φ ↦ pullbackToSheafPullback_naturality hf φ

/-- `sheafEquivKSheafInversePullbackIso` on sections. Let `P` be the sheaf of `G`. For a section
`s` of `P` over an open `U ⊆ Y`, the component at `G` sends the image of `s` in `f^* P` over
`f⁻¹(U)`, under the unit `P ⟶ f_* f^* P` of the adjunction, to the section of the sheaf of
`f^* G` whose component on a compact `L ⊆ f⁻¹(U)` is the component of `s` on `f(L)`. The
section of the sheaf of `f^* G` is read as a section of its presheaf by
`TopCat.sheafEquivKSheaf_inverse_obj_obj_obj`, and so is the section `s` of `P`; the component of
`s` on `f(L)` is read as a value of `f^* G` on `L` by `TopCat.KSheaf.pullback_obj_obj_obj`. -/
@[reassoc]
theorem sheafEquivKSheafInversePullbackIso_hom_app_kRestrict (U : Opens Y) (L : Compacts X)
    (hL : (L : Set X) ⊆ (Opens.map f).obj U) :
    (pullbackPushforwardUnit f ((sheafEquivKSheaf C Y).inverse.obj G)).app (op U) ≫
        ((sheafEquivKSheafInversePullbackIso hf).hom.app G).hom.app (op ((Opens.map f).obj U)) ≫
        eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj C X ((KSheaf.pullback f hf).obj G)
          ((Opens.map f).obj U)) ≫
        ((KSheaf.pullback f hf).obj G).obj.kRestrict ((Opens.map f).obj U) L hL =
      eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj C Y G U) ≫
        G.obj.kRestrict U (Compacts.map f f.hom.continuous L)
          (by rw [Compacts.coe_map]; exact Set.image_subset_iff.2 hL) ≫
        eqToHom (KSheaf.pullback_obj_obj_obj hf G L).symm := by
  rw [eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp,
    eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp]
  -- the last `eqToHom` is an identity
  refine Eq.trans ?_
    ((whisker_eq _ (eqToHom_refl _ _)).trans (Category.comp_id _)).symm
  -- the underlying morphism of `toPushforwardPullback hf G` is
  -- `KPresheaf.toPresheafPushforwardPullback f G.obj` by `ObjectProperty.homMk`
  exact (pullbackPushforwardUnit_app_comp_homEquiv_symm_app_assoc f (toPushforwardPullback hf G)
    U _).trans (KPresheaf.toPresheafPushforwardPullback_app_kRestrict f G.obj U L hL)

/-- `sheafEquivKSheafInversePullbackIso` on stalks. At a point `x`, read the stalk of the sheaf
pullback as the stalk of the sheaf of `G` at `f x` (`TopCat.Sheaf.stalkPullbackIso`), the stalks
of the sheaves of `G` and `f^* G` as the values `G({f x})` and `(f^* G)({x})`
(`TopCat.KSheaf.sheafStalkIso`), and `(f^* G)({x})` as `G({f x})`
(`TopCat.KSheaf.pullback_obj_obj_obj_singleton`): the component at `G` is then the identity.
Both sides end in `G({f x})`, and their middle objects agree, so that the `_assoc` form rewrites
with `rw`. Through `TopCat.KSheaf.eqToHom_pullback_obj_obj_obj_singleton`, the last map on the
left is the map of `G` along `f({x}) = {f x}`. -/
@[reassoc]
theorem stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_sheafStalkIso_hom
    (x : X) :
    (Presheaf.stalkFunctor C x).map ((sheafEquivKSheafInversePullbackIso hf).hom.app G).hom ≫
        (KSheaf.sheafStalkIso ((KSheaf.pullback f hf).obj G) x).hom ≫
          eqToHom (KSheaf.pullback_obj_obj_obj_singleton hf G x) =
      (stalkPullbackIso _ f ((sheafEquivKSheaf C Y).inverse.obj G) x).inv ≫
        (KSheaf.sheafStalkIso G (f x)).hom :=
  (Iso.eq_inv_comp _).2
    (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackToSheafPullback hf G x)

/-- Let `φ : f^* G ⟶ H` be a morphism of K-sheaves on `X`. For a section `s` of the sheaf of `G`
over an open `U ⊆ Y`, the image of `s` in the sheaf pullback over `f⁻¹(U)`, carried by
`sheafEquivKSheafInversePullbackIso` and then by the morphism of sheaves that `φ` gives, has as
component on a compact `L ⊆ f⁻¹(U)` the component of `s` on `f(L)` followed by `φ` on `L`. The
section of the sheaf of `H` is read as a section of its presheaf by
`TopCat.sheafEquivKSheaf_inverse_obj_obj_obj`, and so is `s`; the component of `s` on `f(L)` is
read as a value of `f^* G` on `L` by `TopCat.KSheaf.pullback_obj_obj_obj`. -/
@[reassoc]
theorem sheafEquivKSheafInversePullbackIso_hom_app_comp_map_app_kRestrict
    {H : KSheaf C X} (φ : (KSheaf.pullback f hf).obj G ⟶ H) (U : Opens Y) (L : Compacts X)
    (hL : (L : Set X) ⊆ (Opens.map f).obj U) :
    (pullbackPushforwardUnit f ((sheafEquivKSheaf C Y).inverse.obj G)).app (op U) ≫
        ((sheafEquivKSheafInversePullbackIso hf).hom.app G ≫
          (sheafEquivKSheaf C X).inverse.map φ).hom.app (op ((Opens.map f).obj U)) ≫
        eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj C X H ((Opens.map f).obj U)) ≫
        H.obj.kRestrict ((Opens.map f).obj U) L hL =
      eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj C Y G U) ≫
        G.obj.kRestrict U (Compacts.map f f.hom.continuous L)
          (by rw [Compacts.coe_map]; exact Set.image_subset_iff.2 hL) ≫
        eqToHom (KSheaf.pullback_obj_obj_obj hf G L).symm ≫ φ.hom.app (op L) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc]
  -- the composite passes through the sheaf `(KSheaf.pullback f hf ⋙ _).obj G`, the target of the
  -- isomorphism, which `rw` does not match with the source of the sheaf map of `φ` until
  -- `Functor.comp_obj` is unfolded in the implicit objects of the composite
  dsimp only [Functor.comp_obj]
  rw [sheafEquivKSheaf_inverse_map_hom_app_comp_kRestrict]
  exact sheafEquivKSheafInversePullbackIso_hom_app_kRestrict_assoc hf G U L hL _

/-- **The K-sheaf of the sheaf pullback of the sheaf of a K-sheaf.** The isomorphism of K-sheaves
on `X` from the K-sheaf (`TopCat.sheafEquivKSheaf`) of the sheaf pullback `f^* P`, `P` the sheaf
of `G`, to the K-sheaf pullback `f^* G`, whose value on a compact `L ⊆ X` is `G(f(L))`: the
K-sheaf of `sheafEquivKSheafInversePullbackIso`, followed by the counit of
`TopCat.sheafEquivKSheaf`. On germs it is described by `pullbackPushforwardUnit_app_kGerm_comp`. -/
noncomputable def pullbackKSheafIso :
    (sheafEquivKSheaf C X).functor.obj
        ((pullback C f).obj ((sheafEquivKSheaf C Y).inverse.obj G)) ≅
      (KSheaf.pullback f hf).obj G :=
  (sheafEquivKSheaf C X).functor.mapIso ((sheafEquivKSheafInversePullbackIso hf).app G) ≪≫
    (sheafEquivKSheaf C X).counitIso.app _

lemma pullbackKSheafIso_def :
    pullbackKSheafIso hf G =
      (sheafEquivKSheaf C X).functor.mapIso ((sheafEquivKSheafInversePullbackIso hf).app G) ≪≫
        (sheafEquivKSheaf C X).counitIso.app _ :=
  (rfl)

lemma pullbackKSheafIso_hom :
    (pullbackKSheafIso hf G).hom =
      (sheafEquivKSheaf C X).functor.map ((sheafEquivKSheafInversePullbackIso hf).hom.app G) ≫
        (sheafEquivKSheaf C X).counitIso.hom.app _ := by
  rw [pullbackKSheafIso_def, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_hom]

/-- **`pullbackKSheafIso` on germs.** Let `P` be the sheaf of `G`. For a section `s` of `P` over
an open `V ⊆ Y`, the germ along a compact `L ⊆ f⁻¹(V)` of the image of `s` in `f^* P` under the
unit `P ⟶ f_* f^* P`, carried to `(f^* G)(L) = G(f(L))` by `pullbackKSheafIso`, is the component
of `s` on `f(L)`. -/
theorem pullbackPushforwardUnit_app_kGerm_comp (V : Opens Y) (L : Compacts X)
    (hL : (L : Set X) ⊆ (Opens.map f).obj V) :
    (pullbackPushforwardUnit f ((sheafEquivKSheaf C Y).inverse.obj G)).app (op V) ≫
        Presheaf.kGerm _ L _ hL ≫ (pullbackKSheafIso hf G).hom.hom.app (op L) ≫
        eqToHom (KSheaf.pullback_obj_obj_obj hf G L) =
      eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj C Y G V) ≫
        G.obj.kRestrict V (Compacts.map f f.hom.continuous L)
          (by rw [Compacts.coe_map]; exact Set.image_subset_iff.2 hL) := by
  rw [pullbackKSheafIso_hom]
  -- `refine`, not `rw`: the germ is taken in the sheaf pullback, the source of the K-sheaf of
  -- the isomorphism only after unfolding `Functor.comp_obj`
  refine (whisker_eq _ (kGerm_sheafEquivKSheaf_functor_map_comp_counitIso_hom_app_assoc
    (F := ((sheafEquivKSheaf C Y).inverse ⋙ pullback C f).obj G)
    ((sheafEquivKSheafInversePullbackIso hf).hom.app G) L _ hL _)).trans ?_
  rw [sheafEquivKSheafInversePullbackIso_hom_app_kRestrict_assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

include hf in
/-- Morphisms out of the germs along a compact `L ⊆ X` of the sheaf pullback `f^* P` of the
sheaf `P` of `G` are equal as soon as they agree on the germs of the images under the unit
`P ⟶ f_* f^* P` of the sections of `P` over the opens `V ⊆ Y` with `L ⊆ f⁻¹(V)`. These germs are
those of `G(f(L))` (`pullbackPushforwardUnit_app_kGerm_comp`), and the components of the sections
of `P` on `f(L)` give every element of `G(f(L))`, since the counit of `G` is an isomorphism. -/
theorem pullback_toKPresheaf_hom_ext (L : Compacts X) {Z : C}
    {f₁ f₂ : (Presheaf.toKPresheaf
      ((pullback C f).obj ((sheafEquivKSheaf C Y).inverse.obj G)).obj).obj (op L) ⟶ Z}
    (h : ∀ (V : Opens Y) (hV : (L : Set X) ⊆ (Opens.map f).obj V),
      (pullbackPushforwardUnit f ((sheafEquivKSheaf C Y).inverse.obj G)).app (op V) ≫
          Presheaf.kGerm _ L _ hV ≫ f₁ =
        (pullbackPushforwardUnit f ((sheafEquivKSheaf C Y).inverse.obj G)).app (op V) ≫
          Presheaf.kGerm _ L _ hV ≫ f₂) :
    f₁ = f₂ := by
  let β := (ObjectProperty.ι _).mapIso (pullbackKSheafIso hf G)
  let βL := β.app (op L) ≪≫ eqToIso (KSheaf.pullback_obj_obj_obj hf G L)
  rw [← βL.hom_inv_id_assoc f₁, ← βL.hom_inv_id_assoc f₂]
  congr 1
  have := G.property.isIso_toPresheafCounit
  rw [← cancel_epi (G.obj.toPresheafCounit.app (op (Compacts.map f f.hom.continuous L)))]
  refine Presheaf.toKPresheaf_hom_ext _ fun V hV ↦ ?_
  have hV' : (L : Set X) ⊆ (Opens.map f).obj V := Set.image_subset_iff.1 (by
    rw [← Compacts.coe_map]; exact hV)
  rw [KPresheaf.kGerm_toPresheafCounit_app_assoc, KPresheaf.kGerm_toPresheafCounit_app_assoc]
  have key := pullbackPushforwardUnit_app_kGerm_comp hf G V L hV'
  rw [eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp] at key
  rw [← key]
  -- `βL.hom` is the composite at the end of `key`, by definition
  have e1 := fun φ ↦ (Category.assoc _ _ _).trans (whisker_eq
    ((pullbackPushforwardUnit f ((sheafEquivKSheaf C Y).inverse.obj G)).app (op V))
    ((Category.assoc _ _ _).trans (whisker_eq (Presheaf.kGerm _ L _ hV')
      (βL.hom_inv_id_assoc (Z := Z) φ))))
  exact (e1 f₁).trans ((h V hV').trans (e1 f₂).symm)

variable {Z : TopCat.{w}} [T2Space Z] [LocallyCompactSpace Z] {g : X ⟶ Z}
  (hg : Function.Injective g) {G} {H : KSheaf C Z}

/-- Let `f : X ⟶ Y` and `g : X ⟶ Z` be injective continuous maps of locally compact Hausdorff
spaces. An isomorphism `f^* G ≅ g^* H` between the pullbacks of K-sheaves `G` on `Y` and `H` on
`Z` gives an isomorphism between the sheaf pullbacks along `f` and `g` of the sheaves of `G` and
`H`, since these are the sheaves of `f^* G` and `g^* H` (`sheafEquivKSheafInversePullbackIso`). -/
noncomputable def pullbackObjIsoOfKSheafPullbackIso
    (e : (KSheaf.pullback f hf).obj G ≅ (KSheaf.pullback g hg).obj H) :
    (pullback C f).obj ((sheafEquivKSheaf C Y).inverse.obj G) ≅
      (pullback C g).obj ((sheafEquivKSheaf C Z).inverse.obj H) :=
  (sheafEquivKSheafInversePullbackIso hf).app G ≪≫ (sheafEquivKSheaf C X).inverse.mapIso e ≪≫
    ((sheafEquivKSheafInversePullbackIso hg).app H).symm

lemma pullbackObjIsoOfKSheafPullbackIso_def
    (e : (KSheaf.pullback f hf).obj G ≅ (KSheaf.pullback g hg).obj H) :
    pullbackObjIsoOfKSheafPullbackIso hf hg e =
      (sheafEquivKSheafInversePullbackIso hf).app G ≪≫ (sheafEquivKSheaf C X).inverse.mapIso e ≪≫
        ((sheafEquivKSheafInversePullbackIso hg).app H).symm :=
  (rfl)

/-- Let `f : X ⟶ Y` and `g : X ⟶ Z` be injective continuous maps of locally compact Hausdorff
spaces, and `α : f^* G ⟶ g^* H` a morphism between the pullbacks of K-sheaves `G` on `Y` and `H`
on `Z`. The morphism of sheaf pullbacks that `α` gives through `sheafEquivKSheafInversePullbackIso`
acts on stalks at a point `x` as the component of `α` on `{x}`: read its source through
`TopCat.Sheaf.stalkPullbackIso` and `TopCat.KSheaf.sheafStalkIso` as `G({f x})`, and its target
in the same way as `H({g x})`, it is the map of `G` along `f({x}) = {f x}`, then `α` on `{x}`,
then the map of `H` along `g({x}) = {g x}`. -/
theorem stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_map_comp_inv_app
    (α : (KSheaf.pullback f hf).obj G ⟶ (KSheaf.pullback g hg).obj H) (x : X) :
    (Presheaf.stalkFunctor C x).map ((sheafEquivKSheafInversePullbackIso hf).hom.app G ≫
        (sheafEquivKSheaf C X).inverse.map α ≫
        (sheafEquivKSheafInversePullbackIso hg).inv.app H).hom ≫
      (stalkPullbackIso _ g ((sheafEquivKSheaf C Z).inverse.obj H) x).inv ≫
      (KSheaf.sheafStalkIso H (g x)).hom =
    (stalkPullbackIso _ f ((sheafEquivKSheaf C Y).inverse.obj G) x).inv ≫
      (KSheaf.sheafStalkIso G (f x)).hom ≫
      G.obj.map (eqToHom (congrArg op (Compacts.map_singleton f.hom.continuous x).symm)) ≫
      α.hom.app (op {x}) ≫
      H.obj.map (eqToHom (congrArg op (Compacts.map_singleton g.hom.continuous x))) := by
  -- the stalk lemma for `g`, its last `eqToHom` read as the map of `H`
  have Pg := stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_sheafStalkIso_hom
    hg H x
  rw [KSheaf.eqToHom_pullback_obj_obj_obj_singleton] at Pg
  -- the stalk map of the inverse of the isomorphism for `g`, read in the same way
  have Cj := (Iso.inv_comp_eq ((Presheaf.stalkFunctor C x).mapIso ((sheafToPresheaf _ _).mapIso
      ((sheafEquivKSheafInversePullbackIso hg).app H)))).2 Pg.symm
  -- the stalk lemma for `f`, with the map of `G` moved to the right side
  have Pf := stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_sheafStalkIso_hom
    hf G x
  rw [KSheaf.eqToHom_pullback_obj_obj_obj_singleton] at Pf
  replace Pf := (Iso.comp_inv_eq (G.obj.mapIso (eqToIso (congrArg op
    (Compacts.map_singleton f.hom.continuous x).symm)))).1 ((Category.assoc _ _ _).trans Pf)
  rw [Functor.mapIso_hom, eqToIso.hom] at Pf
  refine ((((Functor.map_comp _ _ _).trans
    (whisker_eq _ (Functor.map_comp _ _ _))) =≫ _).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine (whisker_eq _ ((Category.assoc _ _ _).trans (whisker_eq _ Cj))).trans ?_
  refine (whisker_eq _ (KSheaf.sheafStalkIso_hom_naturality_assoc _ _ _)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (Pf =≫ _)).trans ?_
  exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

/-- `TopCat.Sheaf.stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_map_comp_inv_app`
followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle objects of the composites are spelled
-- differently as the target of one morphism and the source of the next, so the generated form
-- keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_map_comp_inv_app_assoc
    (α : (KSheaf.pullback f hf).obj G ⟶ (KSheaf.pullback g hg).obj H) (x : X) {W : C}
    (h : H.obj.obj (op {g x}) ⟶ W) :
    (Presheaf.stalkFunctor C x).map ((sheafEquivKSheafInversePullbackIso hf).hom.app G ≫
        (sheafEquivKSheaf C X).inverse.map α ≫
        (sheafEquivKSheafInversePullbackIso hg).inv.app H).hom ≫
      (stalkPullbackIso _ g ((sheafEquivKSheaf C Z).inverse.obj H) x).inv ≫
      (KSheaf.sheafStalkIso H (g x)).hom ≫ h =
    (stalkPullbackIso _ f ((sheafEquivKSheaf C Y).inverse.obj G) x).inv ≫
      (KSheaf.sheafStalkIso G (f x)).hom ≫
      G.obj.map (eqToHom (congrArg op (Compacts.map_singleton f.hom.continuous x).symm)) ≫
      α.hom.app (op {x}) ≫
      H.obj.map (eqToHom (congrArg op (Compacts.map_singleton g.hom.continuous x))) ≫ h :=
  (whisker_eq _ (Category.assoc _ _ _).symm).trans <| (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_map_comp_inv_app
      hf hg α x) h).trans <|
    (Category.assoc _ _ _).trans <| whisker_eq _ <| (Category.assoc _ _ _).trans <|
      whisker_eq _ <| (Category.assoc _ _ _).trans <| whisker_eq _ (Category.assoc _ _ _)

/-- Let `f : X ⟶ Y` and `g : X ⟶ Z` be injective continuous maps of locally compact Hausdorff
spaces, and `e : f^* G ≅ g^* H` an isomorphism between the pullbacks of K-sheaves `G` on `Y` and
`H` on `Z`. On stalks at a point `x`, read through `TopCat.Sheaf.stalkPullbackIso` and
`TopCat.KSheaf.sheafStalkIso` as a map `G({f x}) ⟶ H({g x})`,
`pullbackObjIsoOfKSheafPullbackIso hf hg e` is the map of `G` along `f({x}) = {f x}`, then the
component of `e` on `{x}`, then the map of `H` along `g({x}) = {g x}`. -/
theorem stalkFunctor_map_pullbackObjIsoOfKSheafPullbackIso_hom_comp_sheafStalkIso_hom
    (e : (KSheaf.pullback f hf).obj G ≅ (KSheaf.pullback g hg).obj H) (x : X) :
    (Presheaf.stalkFunctor C x).map (pullbackObjIsoOfKSheafPullbackIso hf hg e).hom.hom ≫
      (stalkPullbackIso _ g ((sheafEquivKSheaf C Z).inverse.obj H) x).inv ≫
      (KSheaf.sheafStalkIso H (g x)).hom =
    (stalkPullbackIso _ f ((sheafEquivKSheaf C Y).inverse.obj G) x).inv ≫
      (KSheaf.sheafStalkIso G (f x)).hom ≫
      G.obj.map (eqToHom (congrArg op (Compacts.map_singleton f.hom.continuous x).symm)) ≫
      e.hom.hom.app (op {x}) ≫
      H.obj.map (eqToHom (congrArg op (Compacts.map_singleton g.hom.continuous x))) := by
  rw [pullbackObjIsoOfKSheafPullbackIso_def, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv, Functor.mapIso_hom]
  exact stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_map_comp_inv_app
    hf hg e.hom x

/-- `TopCat.Sheaf.stalkFunctor_map_pullbackObjIsoOfKSheafPullbackIso_hom_comp_sheafStalkIso_hom`
followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle objects of the composites are spelled
-- differently as the target of one morphism and the source of the next, so the generated form
-- keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem stalkFunctor_map_pullbackObjIsoOfKSheafPullbackIso_hom_comp_sheafStalkIso_hom_assoc
    (e : (KSheaf.pullback f hf).obj G ≅ (KSheaf.pullback g hg).obj H) (x : X) {W : C}
    (h : H.obj.obj (op {g x}) ⟶ W) :
    (Presheaf.stalkFunctor C x).map (pullbackObjIsoOfKSheafPullbackIso hf hg e).hom.hom ≫
      (stalkPullbackIso _ g ((sheafEquivKSheaf C Z).inverse.obj H) x).inv ≫
      (KSheaf.sheafStalkIso H (g x)).hom ≫ h =
    (stalkPullbackIso _ f ((sheafEquivKSheaf C Y).inverse.obj G) x).inv ≫
      (KSheaf.sheafStalkIso G (f x)).hom ≫
      G.obj.map (eqToHom (congrArg op (Compacts.map_singleton f.hom.continuous x).symm)) ≫
      e.hom.hom.app (op {x}) ≫
      H.obj.map (eqToHom (congrArg op (Compacts.map_singleton g.hom.continuous x))) ≫ h := by
  rw [pullbackObjIsoOfKSheafPullbackIso_def, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv, Functor.mapIso_hom]
  exact stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_map_comp_inv_app_assoc
    hf hg e.hom x h

end Sheaf

end TopCat
