/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import TauCeti.Topology.Category.TopCat.Opens
public import TauCeti.Topology.Sets.Opens
public import TauCeti.Topology.Sheaves.KSheaf.Equivalence
public import TauCeti.Topology.Sheaves.KSheaf.Pullback

/-!
# Restricting the sheaf of a K-sheaf to an open subset

Let `U` be an open subset of a topological space `X`, with inclusion `j : U → X`. A compact
subset of `U` is the same as a compact subset of `X` contained in `U`: `j` takes the first to the
second (`TopologicalSpace.Compacts.map`), and an inducing map takes compact sets inside its range
back to compact sets (`Topology.IsInducing.preimageCompacts`). So for a K-presheaf `F` on `X`
and an open `V ⊆ U`, the sections over `j(V)` of the presheaf `F.toPresheaf`, a limit of the
values of `F` on the compact subsets of `j(V)`, are the sections over `V` of the presheaf of the
pullback `j^* F`, a limit of the values `F(j(L))` on the compact subsets `L` of `V`
(`TopCat.KPresheaf.toPresheafPullbackIso`). This is natural in `F`
(`TopCat.KPresheaf.pullbackToPresheafFunctorIso`) and holds with no separation hypothesis.

On a locally compact Hausdorff space this says that restricting sheaves to `U` and pulling back
K-sheaves along `j` correspond under Tau Ceti's equivalence of sheaves and K-sheaves
`TopCat.sheafEquivKSheaf` (Pardon, Lemma A.1.8):
`TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso` identifies the restriction to `U` of the
sheaf of a K-sheaf `F` with the sheaf of `j^* F`, naturally in `F`.

The results are arranged as Tau Ceti arranges `TopCat.Presheaf.pushforwardToKPresheafFunctorIso`
and `TopCat.Sheaf.pushforwardSheafEquivKSheafFunctorIso`
(`TauCeti/Topology/Sheaves/KSheaf/Pushforward.lean`), which compare pushforward of sheaves with
pushforward of K-sheaves: an isomorphism of presheaves, natural in the K-presheaf, that then gives
the isomorphism of functors on sheaves. The comparison here is on the side of the inverse
equivalence, and its components are built from the universal property of the limits that define
`TopCat.KPresheaf.toPresheaf`.

## Main definitions

* `TopCat.KPresheaf.toPresheafPullbackIso`: for a K-presheaf `F` on `X`, the restriction of
  `F.toPresheaf` to `U` is the presheaf of the pullback of `F` along the inclusion of `U`.
* `TopCat.KPresheaf.pullbackToPresheafFunctorIso`: the same, naturally in `F`.
* `TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso`: restricting to `U` the sheaf of a
  K-sheaf is, naturally, taking the sheaf of its pullback to `U`.
* `TopologicalSpace.Opens.locallyCompactSpace_toTopCat_obj`: an open subset of a locally compact
  space is locally compact as an object of `TopCat`, which the pullback of K-sheaves needs.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.1, Lemma A.1.8, and Appendix A.3,
  Definition A.3.6.
-/

public section

universe w v u

open CategoryTheory Limits Opposite TopologicalSpace Topology

namespace TopologicalSpace.Opens

/-- An open subset of a locally compact space is locally compact, as an object of `TopCat`. -/
instance locallyCompactSpace_toTopCat_obj {X : TopCat} [LocallyCompactSpace X] (U : Opens X) :
    LocallyCompactSpace ((Opens.toTopCat X).obj U) :=
  inferInstanceAs (LocallyCompactSpace U)

end TopologicalSpace.Opens

namespace TopCat

namespace KPresheaf

variable {C : Type u} [Category.{v} C] [HasLimitsOfSize.{w, w} C] {X : TopCat.{w}} (U : Opens X)

/-- A compact subset of `X` inside the image of an open `V` of the subspace `U` lies in the range
of the inclusion of `U`. -/
private lemma subset_range_of_subset_functor_obj {V : Opens ((Opens.toTopCat X).obj U)}
    {K : Compacts X} (hK : (K : Set X) ⊆ U.isOpenEmbedding.isOpenMap.functor.obj V) :
    (K : Set X) ⊆ Set.range (Opens.inclusion' U) :=
  hK.trans (Set.image_subset_range _ _)

/-- The compact subset of `U` that a compact subset `K` of `X` inside the image of `V` is. -/
private noncomputable abbrev compactsPreimage {V : Opens ((Opens.toTopCat X).obj U)}
    (K : Compacts X) (hK : (K : Set X) ⊆ U.isOpenEmbedding.isOpenMap.functor.obj V) :
    Compacts ((Opens.toTopCat X).obj U) :=
  U.isOpenEmbedding.isInducing.preimageCompacts K.isCompact
    (subset_range_of_subset_functor_obj U hK)

private lemma compactsPreimage_subset {V : Opens ((Opens.toTopCat X).obj U)} (K : Compacts X)
    (hK : (K : Set X) ⊆ U.isOpenEmbedding.isOpenMap.functor.obj V) :
    (compactsPreimage U K hK : Set ((Opens.toTopCat X).obj U)) ⊆ V := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hK hx
  exact Subtype.val_injective hyx ▸ hy

private lemma le_map_compactsPreimage {V : Opens ((Opens.toTopCat X).obj U)} (K : Compacts X)
    (hK : (K : Set X) ⊆ U.isOpenEmbedding.isOpenMap.functor.obj V) :
    K ≤ Compacts.map (Opens.inclusion' U) (Opens.inclusion' U).hom.continuous
      (compactsPreimage U K hK) :=
  U.isOpenEmbedding.isInducing.subset_map_preimageCompacts K.isCompact
    (subset_range_of_subset_functor_obj U hK)

/-- The image of a compact subset of an open `V` of `U` is a compact subset of the image of `V`. -/
private lemma map_subset_functor_obj {V : Opens ((Opens.toTopCat X).obj U)}
    {L : Compacts ((Opens.toTopCat X).obj U)} (hL : (L : Set ((Opens.toTopCat X).obj U)) ⊆ V) :
    (Compacts.map _ (Opens.inclusion' U).hom.continuous L : Set X) ⊆
      U.isOpenEmbedding.isOpenMap.functor.obj V :=
  Set.image_mono hL

variable (F : KPresheaf C X)

/-- The component on an open `V` of `U` of `toPresheafPullbackIso`: a section of `F.toPresheaf`
over the image of `V` goes to the section of the pullback whose component on a compact `L ⊆ V` is
its component on the image of `L`. -/
private noncomputable def toPresheafPullbackHomApp (V : Opens ((Opens.toTopCat X).obj U)) :
    F.toPresheaf.obj (op (U.isOpenEmbedding.isOpenMap.functor.obj V)) ⟶
      ((pullback (Opens.inclusion' U)).obj F).toPresheaf.obj (op V) :=
  (((pullback (Opens.inclusion' U)).obj F).isLimitKRestrictCone V).lift
    { pt := _
      π :=
        { app L := F.kRestrict _ (Compacts.map _ (Opens.inclusion' U).hom.continuous L.unop.val)
            (map_subset_functor_obj U L.unop.property)
          naturality _ _ _ := (Category.id_comp _).trans (F.kRestrict_map _ _ _).symm } }

private lemma toPresheafPullbackHomApp_kRestrict (V : Opens ((Opens.toTopCat X).obj U))
    (L : Compacts ((Opens.toTopCat X).obj U)) (hL : (L : Set ((Opens.toTopCat X).obj U)) ⊆ V) :
    toPresheafPullbackHomApp U F V ≫ ((pullback (Opens.inclusion' U)).obj F).kRestrict V L hL =
      F.kRestrict (U.isOpenEmbedding.isOpenMap.functor.obj V)
        (Compacts.map _ (Opens.inclusion' U).hom.continuous L)
        (map_subset_functor_obj U hL) :=
  (((pullback (Opens.inclusion' U)).obj F).isLimitKRestrictCone V).fac _ (op ⟨L, hL⟩)

/-- The component on a compact `K` inside the image of `V` of a section of the pullback over
`V`: the restriction to `K` of its component on the compact subset `K` of `U`. -/
private noncomputable def toPresheafPullbackInvLeg {V : Opens ((Opens.toTopCat X).obj U)}
    (K : Compacts X) (hK : (K : Set X) ⊆ U.isOpenEmbedding.isOpenMap.functor.obj V) :
    ((pullback (Opens.inclusion' U)).obj F).toPresheaf.obj (op V) ⟶ F.obj (op K) :=
  ((pullback (Opens.inclusion' U)).obj F).kRestrict V (compactsPreimage U K hK)
      (compactsPreimage_subset U K hK) ≫
    F.map (opHomOfLE (le_map_compactsPreimage U K hK))

private lemma toPresheafPullbackInvLeg_map {V : Opens ((Opens.toTopCat X).obj U)}
    {K₁ K₂ : Compacts X} (h : K₂ ≤ K₁)
    (h₁ : (K₁ : Set X) ⊆ U.isOpenEmbedding.isOpenMap.functor.obj V)
    (h₂ : (K₂ : Set X) ⊆ U.isOpenEmbedding.isOpenMap.functor.obj V) :
    toPresheafPullbackInvLeg U F K₁ h₁ ≫ F.map (opHomOfLE h) =
      toPresheafPullbackInvLeg U F K₂ h₂ := by
  have h' : compactsPreimage U K₂ h₂ ≤ compactsPreimage U K₁ h₁ := Set.preimage_mono h
  -- restrict first from the compact subset `K₁` of `U` to the compact subset `K₂` of `U`
  have e := ((pullback (Opens.inclusion' U)).obj F).kRestrict_map V (opHomOfLE h')
    (compactsPreimage_subset U K₁ h₁)
  rw [toPresheafPullbackInvLeg, toPresheafPullbackInvLeg]
  -- the values and restriction maps of the pullback are, by definition of `pullback`, those of
  -- `F`, which `rw` does not see through
  erw [← e, Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp]
  -- both sides restrict along an inequality of compact sets, and these maps are unique
  rfl

/-- The component on an open `V` of `U` of the inverse of `toPresheafPullbackIso`: a section of
the pullback over `V` goes to the section of `F.toPresheaf` over the image of `V` whose component
on a compact `K` is the restriction of its component on the compact subset `K` of `U`. -/
private noncomputable def toPresheafPullbackInvApp (V : Opens ((Opens.toTopCat X).obj U)) :
    ((pullback (Opens.inclusion' U)).obj F).toPresheaf.obj (op V) ⟶
      F.toPresheaf.obj (op (U.isOpenEmbedding.isOpenMap.functor.obj V)) :=
  (F.isLimitKRestrictCone _).lift
    { pt := _
      π :=
        { app K := toPresheafPullbackInvLeg U F K.unop.val K.unop.property
          naturality _ _ i := (Category.id_comp _).trans
            (toPresheafPullbackInvLeg_map U F i.unop.le _ _).symm } }

private lemma toPresheafPullbackInvApp_kRestrict (V : Opens ((Opens.toTopCat X).obj U))
    (K : Compacts X) (hK : (K : Set X) ⊆ U.isOpenEmbedding.isOpenMap.functor.obj V) :
    toPresheafPullbackInvApp U F V ≫ F.kRestrict (U.isOpenEmbedding.isOpenMap.functor.obj V) K hK =
      toPresheafPullbackInvLeg U F K hK :=
  (F.isLimitKRestrictCone _).fac _ (op ⟨K, hK⟩)

private lemma toPresheafPullbackHomApp_invApp (V : Opens ((Opens.toTopCat X).obj U)) :
    toPresheafPullbackHomApp U F V ≫ toPresheafPullbackInvApp U F V = 𝟙 _ := by
  refine F.toPresheaf_hom_ext fun K hK ↦ ?_
  rw [Category.assoc, toPresheafPullbackInvApp_kRestrict, toPresheafPullbackInvLeg]
  -- the values of the pullback are, by definition of `pullback`, values of `F`, which `rw` does
  -- not see through
  erw [← Category.assoc, toPresheafPullbackHomApp_kRestrict]
  exact (F.kRestrict_map _ _ _).trans (Category.id_comp _).symm

private lemma toPresheafPullbackInvApp_homApp (V : Opens ((Opens.toTopCat X).obj U)) :
    toPresheafPullbackInvApp U F V ≫ toPresheafPullbackHomApp U F V = 𝟙 _ := by
  refine ((pullback (Opens.inclusion' U)).obj F).toPresheaf_hom_ext fun L hL ↦ ?_
  rw [Category.assoc, toPresheafPullbackHomApp_kRestrict, Category.id_comp]
  -- the values of the pullback are, by definition of `pullback`, values of `F`
  erw [toPresheafPullbackInvApp_kRestrict]
  rw [toPresheafPullbackInvLeg]
  have h : L ≤ compactsPreimage U (Compacts.map _ (Opens.inclusion' U).hom.continuous L)
      (map_subset_functor_obj U hL) := fun x hx ↦ ⟨x, hx, rfl⟩
  -- restrict from the compact subset `j⁻¹(j(L))` of `U` to `L`
  rw [← ((pullback (Opens.inclusion' U)).obj F).kRestrict_map V (opHomOfLE h)
    (compactsPreimage_subset U _ _), pullback_obj_map]
  · -- the two sides differ only in the proofs of the inclusions of compact sets
    rfl
  · exact Set.image_mono hL

/-- **Restriction of the presheaf of a K-presheaf to an open subset.** For a K-presheaf `F` on `X`
and an open `U ⊆ X`, the restriction to `U` of the presheaf `F.toPresheaf` is the presheaf of the
pullback of `F` along the inclusion `j` of `U`: on an open `V ⊆ U`, both are limits of the values of
`F` on the compact subsets of `X` inside `V`. -/
noncomputable def toPresheafPullbackIso :
    U.isOpenEmbedding.isOpenMap.functor.op ⋙ F.toPresheaf ≅
      ((pullback (Opens.inclusion' U)).obj F).toPresheaf :=
  NatIso.ofComponents
    (fun V ↦
      { hom := toPresheafPullbackHomApp U F V.unop
        inv := toPresheafPullbackInvApp U F V.unop
        hom_inv_id := toPresheafPullbackHomApp_invApp U F V.unop
        inv_hom_id := toPresheafPullbackInvApp_homApp U F V.unop })
    fun _ ↦ ((pullback (Opens.inclusion' U)).obj F).toPresheaf_hom_ext fun L hL ↦ by
      simp only [Functor.comp_map, Functor.op_map, toPresheaf_map, Quiver.Hom.unop_op,
        Category.assoc, toPresheaf_map_kRestrict, toPresheafPullbackHomApp_kRestrict]
      exact F.toPresheaf_map_kRestrict _ _ _

/-- `toPresheafPullbackIso` sends a section over the image of `V` to the section of the pullback
whose component on a compact `L ⊆ V` is its component on the image of `L`. -/
@[reassoc (attr := simp)]
theorem toPresheafPullbackIso_hom_app_kRestrict (V : Opens ((Opens.toTopCat X).obj U))
    (L : Compacts ((Opens.toTopCat X).obj U)) (hL : (L : Set ((Opens.toTopCat X).obj U)) ⊆ V) :
    (toPresheafPullbackIso U F).hom.app (op V) ≫
        ((pullback (Opens.inclusion' U)).obj F).kRestrict V L hL =
      F.kRestrict (U.isOpenEmbedding.isOpenMap.functor.obj V)
        (Compacts.map _ (Opens.inclusion' U).hom.continuous L) (Set.image_mono hL) :=
  toPresheafPullbackHomApp_kRestrict U F V L hL

/-- The inverse of `toPresheafPullbackIso` sends a section of the pullback over `V` to the section
over the image of `V` whose component on the image of a compact `L ⊆ V` is the component of the
given section on `L`. -/
@[reassoc]
theorem toPresheafPullbackIso_inv_app_kRestrict (V : Opens ((Opens.toTopCat X).obj U))
    (L : Compacts ((Opens.toTopCat X).obj U)) (hL : (L : Set ((Opens.toTopCat X).obj U)) ⊆ V) :
    (toPresheafPullbackIso U F).inv.app (op V) ≫
        F.kRestrict (U.isOpenEmbedding.isOpenMap.functor.obj V)
        (Compacts.map _ (Opens.inclusion' U).hom.continuous L) (Set.image_mono hL) =
      ((pullback (Opens.inclusion' U)).obj F).kRestrict V L hL := by
  rw [← toPresheafPullbackIso_hom_app_kRestrict U F V L hL]
  exact Iso.inv_hom_id_app_assoc _ _ _

variable (C) in
/-- **Restriction to an open subset commutes with taking presheaves of K-presheaves.** For an open
`U ⊆ X` with inclusion `j`, restricting to `U` the presheaf of a K-presheaf `F` on `X` is,
naturally in `F`, taking the presheaf of the pullback `j^* F`. -/
noncomputable def pullbackToPresheafFunctorIso :
    toPresheafFunctor ⋙ (Functor.whiskeringLeft _ _ C).obj U.isOpenEmbedding.isOpenMap.functor.op ≅
      pullback (Opens.inclusion' U) ⋙ toPresheafFunctor :=
  NatIso.ofComponents (fun F ↦ toPresheafPullbackIso U F) fun {F G} φ ↦
    NatTrans.ext <| funext fun ⟨V⟩ ↦
      ((pullback (Opens.inclusion' U)).obj G).toPresheaf_hom_ext fun L hL ↦ by
        simp only [Functor.comp_map, Functor.whiskeringLeft_obj_map, toPresheafFunctor_map,
          NatTrans.comp_app, Functor.whiskerLeft_app, Functor.op_obj, toPresheafFunctorMap_app,
          Category.assoc, toPresheafPullbackIso_hom_app_kRestrict, pullback_map_app,
          toPresheafFunctorMap_app_kRestrict]
        exact (toPresheafFunctorMap_app_kRestrict _ _ _ _).trans
          (toPresheafPullbackIso_hom_app_kRestrict_assoc U F V L hL _).symm

@[simp]
theorem pullbackToPresheafFunctorIso_hom_app :
    (pullbackToPresheafFunctorIso C U).hom.app F = (toPresheafPullbackIso U F).hom :=
  (rfl)

@[simp]
theorem pullbackToPresheafFunctorIso_inv_app :
    (pullbackToPresheafFunctorIso C U).inv.app F = (toPresheafPullbackIso U F).inv :=
  (rfl)

end KPresheaf

namespace Sheaf

variable {C : Type u} [Category.{v} C] [HasLimitsOfSize.{w, w} C] [HasColimitsOfSize.{w, w} C]
  {FC : C → C → Type*} {CC : C → Type w} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory C FC] [(CategoryTheory.forget C).ReflectsIsomorphisms]
  [PreservesLimitsOfSize.{w, w} (CategoryTheory.forget C)]
  [PreservesFilteredColimitsOfSize.{w, w} (CategoryTheory.forget C)] {X : TopCat.{w}}
  [T2Space X] [LocallyCompactSpace X] (U : Opens X)

/-- **Restricting the sheaf of a K-sheaf to an open subset.** Let `X` be Hausdorff and locally
compact, and let `j` be the inclusion of an open `U ⊆ X`. Restricting to `U` the sheaf of a
K-sheaf `F` on `X` gives, naturally in `F`, the sheaf of the K-sheaf `j^* F` on `U`. -/
noncomputable def sheafEquivKSheafInverseSheafRestrictIso :
    (sheafEquivKSheaf C X).inverse ⋙ U.sheafRestrict ≅
      KSheaf.pullback (Opens.inclusion' U) Subtype.val_injective ⋙
        (sheafEquivKSheaf C (TopCat.of U)).inverse :=
  NatIso.ofComponents
    (fun F ↦ ObjectProperty.isoMk _ (KPresheaf.toPresheafPullbackIso U F.obj))
    fun φ ↦ ObjectProperty.hom_ext _
      ((KPresheaf.pullbackToPresheafFunctorIso C U).hom.naturality φ.hom)

@[simp]
theorem sheafEquivKSheafInverseSheafRestrictIso_hom_app_hom (F : KSheaf C X) :
    ((sheafEquivKSheafInverseSheafRestrictIso U).hom.app F).hom =
      (KPresheaf.toPresheafPullbackIso U F.obj).hom :=
  (rfl)

@[simp]
theorem sheafEquivKSheafInverseSheafRestrictIso_inv_app_hom (F : KSheaf C X) :
    ((sheafEquivKSheafInverseSheafRestrictIso U).inv.app F).hom =
      (KPresheaf.toPresheafPullbackIso U F.obj).inv :=
  (rfl)

end Sheaf

end TopCat
