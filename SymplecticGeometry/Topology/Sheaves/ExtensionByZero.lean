/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Sheaves.ExtensionByZero
public import Mathlib.Topology.Sheaves.KPresheaf
public import Mathlib.Topology.Sheaves.Functors
import SymplecticGeometry.Topology.Sheaves.KSheaf.OfPresheaf
import SymplecticGeometry.Topology.Sheaves.Restrict
import SymplecticGeometry.Topology.Sheaves.Stalks

/-!
# Extension by zero along open subsets and open embeddings

Let `U` be an open subset of a topological space `X`, with inclusion `j`. Tau Ceti's extension by
zero `j_!` (`TopologicalSpace.Opens.extendByZero`) is left adjoint to restriction `j^*`
(`TopologicalSpace.Opens.extendByZeroAdjunction`). This file shows that a sheaf `F` on `X`, with
values in a concrete category such as modules over a ring, whose stalks vanish at the points
outside `U` is the extension by zero of its restriction: the counit `j_! j^* F → F` is an
isomorphism (`TopologicalSpace.Opens.isIso_extendByZeroAdjunction_counit_app`).

The proof checks this on stalks. At a point of `U`, the triangle identity of the adjunction, with
the invertibility of its unit (`TopologicalSpace.Opens.isIso_extendByZeroAdjunction_unit`), shows
that the counit restricts to an isomorphism on `U`, hence on stalks at points of `U`
(`TopologicalSpace.Opens.isIso_stalkFunctor_map_of_isIso_sheafRestrict_map`). At a point outside
`U`, both stalks are zero (`TopologicalSpace.Opens.isZero_stalk_extendByZero_obj`).

The file also compares the sheaves `j_{V!} j_V^* F` for nested open subsets. For `V ≤ W`, the
restriction to `V` of the counit `j_{W!} j_W^* F → F` is an isomorphism
(`TopologicalSpace.Opens.isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app`), so is
the counit on the sections over `V`
(`TopologicalSpace.Opens.isIso_extendByZeroAdjunction_counit_app_hom_app`) and, on the K-presheaves,
on the compact subsets of `W`
(`TopologicalSpace.Opens.isIso_toKPresheafFunctorMapApp_extendByZeroAdjunction_counit_app`). The
adjunction for `V` gives a morphism `j_{V!} j_V^* F → j_{W!} j_W^* F`
(`TopologicalSpace.Opens.extendByZeroRestrictMap`), the only one whose composite with the counit
of `W` is the counit of `V` (`TopologicalSpace.Opens.extendByZeroRestrictMap_comp_counit`,
`TopologicalSpace.Opens.extendByZero_obj_sheafRestrict_hom_ext`). These morphisms form a functor
on the open subsets of `X` (`TopCat.Sheaf.extendByZeroRestrictFunctor`). At a point of `V` the
counit identifies the stalk of `j_{V!} j_V^* F` with that of `F`
(`TopologicalSpace.Opens.extendByZeroRestrictStalkIso`), compatibly with these morphisms, which
are therefore isomorphisms on the stalks at the points of `V`
(`TopologicalSpace.Opens.isIso_stalkFunctor_map_extendByZeroRestrictMap`).

Finally, the file extends this to an open embedding `f : X ⟶ Y`. Its image `f(X)` is an open
subset, Mathlib's `hf.isOpenMap.functor.obj ⊤`, and `f` is a homeomorphism onto it
(`Topology.IsOpenEmbedding.isoFunctorObjTop`). Extension by zero along `f`
(`Topology.IsOpenEmbedding.extendByZero`) pushes a sheaf forward along this homeomorphism and then
extends it by zero from the range. For the inclusion of an open subset `U` this is Tau Ceti's
extension by zero from `U` (`TopologicalSpace.Opens.isOpenEmbeddingExtendByZeroIso`). Its stalk
at `f x` is the stalk at `x` (`Topology.IsOpenEmbedding.extendByZeroStalkIso`), and its stalks
outside the range of `f` vanish (`Topology.IsOpenEmbedding.isZero_stalk_extendByZero_obj`). The
pullback of sheaves along `f`, followed by the pushforward to the range, is restriction to the
range (Mathlib's `Topology.IsOpenEmbedding.sheafPullbackIso` and
`Topology.IsOpenEmbedding.sheafPullbackCompPushforwardIso`). The counit of extension by zero from
the range then gives a morphism `f_! f^* G ⟶ G`, natural in `G`
(`Topology.IsOpenEmbedding.pullbackCompExtendByZeroCounit`), which is an isomorphism when the
stalks of `G` vanish off the range of `f`
(`Topology.IsOpenEmbedding.extendByZeroObjPullbackObjIso`).

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise II.1.19.
-/

public section

open CategoryTheory Limits TopologicalSpace Topology Opposite

universe u v

namespace TopologicalSpace.Opens

variable {D : Type*} [Category* D] [HasZeroObject D] [HasZeroMorphisms D] {X : TopCat.{u}}
  [HasSheafify (Opens.grothendieckTopology X) D]

/-- For open subsets `V ≤ W`, the restriction to `V` of the counit `j_! j^* F → F` of extension by
zero along `W` is an isomorphism. -/
theorem isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app {V W : Opens X} (h : V ≤ W)
    (F : X.Sheaf D) :
    IsIso (V.sheafRestrict.map ((W.extendByZeroAdjunction D).counit.app F)) := by
  -- the unit is invertible, so the triangle identity makes the counit invertible on `W`
  have := isIso_of_hom_comp_eq_id _ ((W.extendByZeroAdjunction D).right_triangle_components F)
  exact (NatIso.isIso_map_iff (sheafRestrictionCompositionIso h) _).1
    (inferInstanceAs (IsIso ((restrictAlongInclusion h).map (W.sheafRestrict.map _))))

/-- For open subsets `V ≤ W`, the counit `j_! j^* F → F` of extension by zero along `W` is an
isomorphism on the sections over `V`. -/
theorem isIso_extendByZeroAdjunction_counit_app_hom_app {V W : Opens X} (h : V ≤ W)
    (F : X.Sheaf D) :
    IsIso (((W.extendByZeroAdjunction D).counit.app F).hom.app (Opposite.op V)) := by
  have := isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app h F
  -- the sections over `V` are naturally those of the restriction to `V` over its top open subset
  exact (NatIso.isIso_map_iff (sheafRestrictSectionsTopIso (A := D) V)
    ((W.extendByZeroAdjunction D).counit.app F)).2
    (Functor.map_isIso ((sheafSections _ D).obj (Opposite.op ⊤))
      (V.sheafRestrict.map ((W.extendByZeroAdjunction D).counit.app F)))

/-- For open subsets `V ≤ W`, the morphism `j_{V!} j_V^* F → j_{W!} j_W^* F` between the extensions
by zero of the restrictions of a sheaf `F`: the unique one whose composite with the counit of `W`
is the counit of `V` (`TopologicalSpace.Opens.extendByZeroRestrictMap_comp_counit`). -/
noncomputable def extendByZeroRestrictMap {V W : Opens X} (h : V ≤ W) (F : X.Sheaf D) :
    (V.extendByZero D).obj (V.sheafRestrict.obj F) ⟶
      (W.extendByZero D).obj (W.sheafRestrict.obj F) :=
  have := isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app h F
  ((V.extendByZeroAdjunction D).homEquiv _ _).symm
    (inv (V.sheafRestrict.map ((W.extendByZeroAdjunction D).counit.app F)))

/-- Two morphisms `j_{V!} j_V^* F → j_{W!} j_W^* F`, for `V ≤ W`, agree if their composites with
the counit `j_{W!} j_W^* F → F` agree. -/
theorem extendByZero_obj_sheafRestrict_hom_ext {V W : Opens X} (h : V ≤ W) {F : X.Sheaf D}
    {f g : (V.extendByZero D).obj (V.sheafRestrict.obj F) ⟶
      (W.extendByZero D).obj (W.sheafRestrict.obj F)}
    (hfg : f ≫ (W.extendByZeroAdjunction D).counit.app F =
      g ≫ (W.extendByZeroAdjunction D).counit.app F) : f = g := by
  have := isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app h F
  apply ((V.extendByZeroAdjunction D).homEquiv _ _).injective
  rw [← cancel_mono (V.sheafRestrict.map ((W.extendByZeroAdjunction D).counit.app F)),
    ← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_right, hfg]

/-- The morphism `j_{V!} j_V^* F → j_{W!} j_W^* F`, followed by the counit of `W`, is the counit
of `V`. -/
@[reassoc (attr := simp)]
theorem extendByZeroRestrictMap_comp_counit {V W : Opens X} (h : V ≤ W) (F : X.Sheaf D) :
    extendByZeroRestrictMap h F ≫ (W.extendByZeroAdjunction D).counit.app F =
      (V.extendByZeroAdjunction D).counit.app F := by
  have := isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app h F
  apply ((V.extendByZeroAdjunction D).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, extendByZeroRestrictMap, Equiv.apply_symm_apply,
    IsIso.inv_hom_id, Adjunction.homEquiv_apply, Adjunction.right_triangle_components]

/-- For an open subset `V`, the morphism `j_{V!} j_V^* F → j_{V!} j_V^* F` is the identity. -/
@[simp]
theorem extendByZeroRestrictMap_refl (V : Opens X) (F : X.Sheaf D) :
    extendByZeroRestrictMap le_rfl F = 𝟙 ((V.extendByZero D).obj (V.sheafRestrict.obj F)) :=
  extendByZero_obj_sheafRestrict_hom_ext le_rfl (by simp)

/-- For open subsets `V ≤ W ≤ W'`, the morphisms `j_{V!} j_V^* F → j_{W!} j_W^* F` and
`j_{W!} j_W^* F → j_{W'!} j_{W'}^* F` compose to `j_{V!} j_V^* F → j_{W'!} j_{W'}^* F`. -/
@[reassoc (attr := simp)]
theorem extendByZeroRestrictMap_comp {V W W' : Opens X} (h : V ≤ W) (h' : W ≤ W')
    (F : X.Sheaf D) :
    extendByZeroRestrictMap h F ≫ extendByZeroRestrictMap h' F =
      extendByZeroRestrictMap (h.trans h') F :=
  extendByZero_obj_sheafRestrict_hom_ext (h.trans h') (by simp)

end TopologicalSpace.Opens

namespace TopologicalSpace.Opens

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C] [HasColimits C]
  {X : TopCat.{v}} [HasSheafify (Opens.grothendieckTopology X) C] (U : Opens X)

/-- At a point of `U`, the counit `j_! j^* F → F` of extension by zero along `U` is an isomorphism
on stalks. -/
theorem isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app (F : X.Sheaf C) {x : X}
    (hx : x ∈ U) :
    IsIso ((TopCat.Presheaf.stalkFunctor C x).map
      ((U.extendByZeroAdjunction C).counit.app F).hom) :=
  have := isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app (le_refl U) F
  U.isIso_stalkFunctor_map_of_isIso_sheafRestrict_map _ hx

/-- On a compact subset `K` of `U`, the counit `j_! j^* F → F` of extension by zero along `U` is an
isomorphism of the values of the K-presheaves on `K`. -/
theorem isIso_toKPresheafFunctorMapApp_extendByZeroAdjunction_counit_app (F : X.Sheaf C)
    {K : Compacts X} (hK : (K : Set X) ⊆ U) :
    IsIso (TopCat.Presheaf.toKPresheafFunctorMapApp
      ((U.extendByZeroAdjunction C).counit.app F).hom K) :=
  TopCat.Presheaf.isIso_toKPresheafFunctorMapApp_of_le _
    (fun _ hW ↦ isIso_extendByZeroAdjunction_counit_app_hom_app hW F) hK

/-- At a point `x` of `U`, the stalk at `x` of `j_! j^* F`, the extension by zero of the
restriction of `F` to `U`, is the stalk of `F`, by the counit of extension by zero along `U`. -/
noncomputable def extendByZeroRestrictStalkIso (F : X.Sheaf C) {x : X} (hx : x ∈ U) :
    ((U.extendByZero C).obj (U.sheafRestrict.obj F)).presheaf.stalk x ≅ F.presheaf.stalk x :=
  have := U.isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app F hx
  asIso ((TopCat.Presheaf.stalkFunctor C x).map ((U.extendByZeroAdjunction C).counit.app F).hom)

theorem extendByZeroRestrictStalkIso_hom (F : X.Sheaf C) {x : X} (hx : x ∈ U) :
    (U.extendByZeroRestrictStalkIso F hx).hom =
      (TopCat.Presheaf.stalkFunctor C x).map ((U.extendByZeroAdjunction C).counit.app F).hom :=
  (rfl)

/-- For open subsets `V ≤ W` and a point `x` of `V`, the morphism
`TopologicalSpace.Opens.extendByZeroRestrictMap` on the stalks at `x`, followed by the
identification of the stalk of `j_{W!} j_W^* F` with that of `F`, is the identification of the
stalk of `j_{V!} j_V^* F` with that of `F`. -/
@[reassoc (attr := simp)]
theorem stalkFunctor_map_extendByZeroRestrictMap_comp_extendByZeroRestrictStalkIso_hom
    {V W : Opens X} (h : V ≤ W) (F : X.Sheaf C) {x : X} (hx : x ∈ V) :
    (TopCat.Presheaf.stalkFunctor C x).map (extendByZeroRestrictMap h F).hom ≫
        (W.extendByZeroRestrictStalkIso F (h hx)).hom =
      (V.extendByZeroRestrictStalkIso F hx).hom := by
  rw [extendByZeroRestrictStalkIso_hom, extendByZeroRestrictStalkIso_hom, ← Functor.map_comp,
    ← ObjectProperty.FullSubcategory.comp_hom, extendByZeroRestrictMap_comp_counit]

/-- For open subsets `V ≤ W`, the morphism `j_{V!} j_V^* F → j_{W!} j_W^* F` is an isomorphism on
the stalks at the points of `V`. -/
theorem isIso_stalkFunctor_map_extendByZeroRestrictMap {V W : Opens X} (h : V ≤ W)
    (F : X.Sheaf C) {x : X} (hx : x ∈ V) :
    IsIso ((TopCat.Presheaf.stalkFunctor C x).map (extendByZeroRestrictMap h F).hom) := by
  have : IsIso ((TopCat.Presheaf.stalkFunctor C x).map (extendByZeroRestrictMap h F).hom ≫
      (W.extendByZeroRestrictStalkIso F (h hx)).hom) := by
    rw [stalkFunctor_map_extendByZeroRestrictMap_comp_extendByZeroRestrictStalkIso_hom h F hx]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (W.extendByZeroRestrictStalkIso F (h hx)).hom

/-- **A sheaf supported on an open subset is the extension by zero of its restriction.** For a
sheaf `F` on `X`, with values in a concrete category whose forgetful functor preserves limits and
filtered colimits and reflects isomorphisms, if the stalks of `F` vanish at every point outside an
open subset `U`, then the counit `j_! j^* F → F` of the adjunction between extension by zero and
restriction along the inclusion `j` of `U` is an isomorphism. -/
theorem isIso_extendByZeroAdjunction_counit_app {FC : C → C → Type*} {CC : C → Type v}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{v} C FC] [HasLimits C]
    [PreservesLimits (CategoryTheory.forget C)]
    [PreservesFilteredColimits (CategoryTheory.forget C)]
    [(CategoryTheory.forget C).ReflectsIsomorphisms] {F : X.Sheaf C}
    (hF : ∀ x ∉ U, IsZero (F.presheaf.stalk x)) :
    IsIso ((U.extendByZeroAdjunction C).counit.app F) := by
  refine (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).2 fun x ↦ ?_
  by_cases hx : x ∈ U
  · exact U.isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app F hx
  · exact ⟨0, (U.isZero_stalk_extendByZero_obj _ hx).eq_of_src _ _, (hF x hx).eq_of_src _ _⟩

end TopologicalSpace.Opens

namespace TopCat.Sheaf

open TopologicalSpace.Opens

variable {D : Type*} [Category* D] [HasZeroObject D] [HasZeroMorphisms D] {X : TopCat.{u}}
  [HasSheafify (Opens.grothendieckTopology X) D]

/-- The functor `V ↦ j_{V!} j_V^* F` on the open subsets of `X`, sending `V` to the extension by
zero of the restriction of the sheaf `F` to `V`, and an inclusion `V ≤ W` to the morphism
`TopologicalSpace.Opens.extendByZeroRestrictMap`. -/
noncomputable abbrev extendByZeroRestrictFunctor (F : X.Sheaf D) : Opens X ⥤ X.Sheaf D where
  obj V := (V.extendByZero D).obj (V.sheafRestrict.obj F)
  map f := extendByZeroRestrictMap (leOfHom f) F
  map_id V := extendByZeroRestrictMap_refl V F
  map_comp _ _ := (extendByZeroRestrictMap_comp _ _ F).symm

@[simp]
theorem extendByZeroRestrictFunctor_obj (F : X.Sheaf D) (V : Opens X) :
    (extendByZeroRestrictFunctor F).obj V = (V.extendByZero D).obj (V.sheafRestrict.obj F) :=
  (rfl)

theorem extendByZeroRestrictFunctor_map (F : X.Sheaf D) {V W : Opens X} (f : V ⟶ W) :
    (extendByZeroRestrictFunctor F).map f = extendByZeroRestrictMap (leOfHom f) F :=
  (rfl)

/-- The map of `TopCat.Sheaf.extendByZeroRestrictFunctor` for `V ≤ W`, followed by the counit of
`W`, is the counit of `V`. -/
@[reassoc]
theorem extendByZeroRestrictFunctor_map_comp_counit (F : X.Sheaf D) {V W : Opens X}
    (f : V ⟶ W) :
    (extendByZeroRestrictFunctor F).map f ≫ (W.extendByZeroAdjunction D).counit.app F =
      (V.extendByZeroAdjunction D).counit.app F :=
  extendByZeroRestrictMap_comp_counit (leOfHom f) F

/-- Two morphisms between values of `TopCat.Sheaf.extendByZeroRestrictFunctor`, at `V ≤ W`, agree
if their composites with the counit of `W` agree. -/
theorem extendByZeroRestrictFunctor_hom_ext (F : X.Sheaf D) {V W : Opens X} (h : V ≤ W)
    {f g : (extendByZeroRestrictFunctor F).obj V ⟶ (extendByZeroRestrictFunctor F).obj W}
    (hfg : f ≫ (W.extendByZeroAdjunction D).counit.app F =
      g ≫ (W.extendByZeroAdjunction D).counit.app F) : f = g :=
  extendByZero_obj_sheafRestrict_hom_ext h hfg

end TopCat.Sheaf

namespace Topology.IsOpenEmbedding

variable {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : IsOpenEmbedding f)

/-- An open embedding `f : X ⟶ Y` is a homeomorphism of `X` onto its image `f(X)`, the open subset
`hf.isOpenMap.functor.obj ⊤` of `Y`. -/
noncomputable def isoFunctorObjTop : X ≅ TopCat.of (hf.isOpenMap.functor.obj ⊤) :=
  TopCat.isoOfHomeo ((Homeomorph.Set.univ X).symm.trans (hf.isEmbedding.homeomorphImage _))

@[simp]
theorem coe_isoFunctorObjTop_hom_apply (x : X) : (hf.isoFunctorObjTop.hom x : Y) = f x :=
  (rfl)

/-- The open embedding `f` is the homeomorphism onto its image followed by the inclusion of the
image. -/
theorem isoFunctorObjTop_hom_comp_inclusion' :
    hf.isoFunctorObjTop.hom ≫ (hf.isOpenMap.functor.obj ⊤).inclusion' = f :=
  (rfl)

/-- For an open subset `V` of the image `f(X)`, the image under `f` of the preimage of `V` under
the homeomorphism `X ≅ f(X)` is `V`, seen as an open subset of `Y`. -/
theorem functor_obj_map_isoFunctorObjTop_hom (V : Opens (hf.isOpenMap.functor.obj ⊤)) :
    hf.isOpenMap.functor.obj ((Opens.map hf.isoFunctorObjTop.hom).obj V) =
      (hf.isOpenMap.functor.obj ⊤).isOpenEmbedding.isOpenMap.functor.obj V := by
  ext y
  simp only [IsOpenMap.coe_functor_obj, Opens.map_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, -, hx⟩ := z.property
    obtain rfl : hf.isoFunctorObjTop.hom x = z := Subtype.ext hx
    exact ⟨x, hz, rfl⟩

variable (C : Type*) [Category.{u} C]

/-- For an open embedding `f`, the naive pullback `IsOpenEmbedding.sheafPullback` along `f`,
followed by the pushforward along the homeomorphism `X ≅ f(X)`, is the restriction of sheaves to
the open subset `f(X)`. On the sections over an open subset `V` of `f(X)`, both sides are the
sections over the image of `V` in `Y`. -/
noncomputable def sheafPullbackCompPushforwardIso :
    hf.sheafPullback C ⋙ TopCat.Sheaf.pushforward C hf.isoFunctorObjTop.hom ≅
      (hf.isOpenMap.functor.obj ⊤).sheafRestrict :=
  NatIso.ofComponents (fun G ↦ (fullyFaithfulSheafToPresheaf _ C).preimageIso
    (NatIso.ofComponents (fun V ↦ G.presheaf.mapIso (eqToIso
      (congrArg op (hf.functor_obj_map_isoFunctorObjTop_hom V.unop)))) fun _ ↦
      -- both sides are `G` applied to a composite of morphisms between the same two open subsets
      -- of `Y`; the category of open subsets is thin
      (G.presheaf.map_comp _ _).symm.trans ((G.presheaf.map_comp
        (eqToHom (congrArg op (hf.functor_obj_map_isoFunctorObjTop_hom _))) _).trans rfl)))
    fun α ↦ by
      ext V
      exact (α.hom.naturality _).symm

variable [HasZeroObject C] [HasZeroMorphisms C] [HasSheafify (Opens.grothendieckTopology Y) C]

/-- **Extension by zero along an open embedding** `f : X ⟶ Y`: the pushforward of sheaves along
the homeomorphism `X ≅ f(X)` of `X` with the range of `f`, followed by Tau Ceti's extension by
zero `TopologicalSpace.Opens.extendByZero` from the open subset `f(X)` to `Y`. -/
noncomputable def extendByZero : X.Sheaf C ⥤ Y.Sheaf C :=
  TopCat.Sheaf.pushforward C hf.isoFunctorObjTop.hom ⋙
    (hf.isOpenMap.functor.obj ⊤).extendByZero C

theorem extendByZero_def : hf.extendByZero C =
    TopCat.Sheaf.pushforward C hf.isoFunctorObjTop.hom ⋙
      (hf.isOpenMap.functor.obj ⊤).extendByZero C :=
  (rfl)

end Topology.IsOpenEmbedding

namespace TopologicalSpace.Opens

variable {Y : TopCat.{u}} (C : Type*) [Category.{u} C] [HasZeroObject C] [HasZeroMorphisms C]
  [HasSheafify (Opens.grothendieckTopology Y) C]

/-- For equal open subsets `U = V` and a continuous map `g : U ⟶ V` over the identity of `Y`, the
pushforward along `g` followed by extension by zero from `V` is extension by zero from `U`. -/
noncomputable def pushforwardCompExtendByZeroIsoOfEq {U V : Opens Y} (h : U = V)
    (g : TopCat.of U ⟶ TopCat.of V) (hg : ∀ x, (g x : Y) = x) :
    TopCat.Sheaf.pushforward C g ⋙ V.extendByZero C ≅ U.extendByZero C := by
  subst h
  obtain rfl : g = 𝟙 _ := by
    ext x
    exact hg x
  -- the pushforward along the identity of `U` is the identity functor, by definition
  exact Iso.refl _

/-- For an open subset `U`, extension by zero along the open embedding of `U` in `Y`
(`Topology.IsOpenEmbedding.extendByZero`) is Tau Ceti's extension by zero from `U`. -/
noncomputable def isOpenEmbeddingExtendByZeroIso (U : Opens Y) :
    U.isOpenEmbedding.extendByZero C ≅ U.extendByZero C :=
  pushforwardCompExtendByZeroIsoOfEq C (isOpenEmbedding_obj_top U).symm _ fun _ ↦ rfl

end TopologicalSpace.Opens

namespace Topology.IsOpenEmbedding

section Stalks

variable {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : IsOpenEmbedding f) {C : Type*} [Category.{u} C]
  [HasZeroObject C] [HasZeroMorphisms C] [HasColimits C]
  [HasSheafify (Opens.grothendieckTopology Y) C]

/-- For an open embedding `f` and a point `x` of `X`, the stalk at `f x` of the extension by zero
of a sheaf `F` along `f` is the stalk of `F` at `x`. -/
noncomputable def extendByZeroStalkIso (F : X.Sheaf C) (x : X) :
    ((hf.extendByZero C).obj F).presheaf.stalk (f x) ≅ F.presheaf.stalk x :=
  ((hf.isOpenMap.functor.obj ⊤).extendByZeroCompStalkFunctorIso (hf.isoFunctorObjTop.hom x)).app
      ((TopCat.Sheaf.pushforward C hf.isoFunctorObjTop.hom).obj F) ≪≫
    TopCat.Presheaf.stalkPushforwardIso
      (TopCat.homeoOfIso hf.isoFunctorObjTop).isInducing F.presheaf x

/-- The stalk of the extension by zero of a sheaf along an open embedding `f` vanishes at the
points outside the range of `f`. -/
theorem isZero_stalk_extendByZero_obj (F : X.Sheaf C) {y : Y} (hy : y ∉ Set.range f) :
    IsZero (((hf.extendByZero C).obj F).presheaf.stalk y) :=
  (hf.isOpenMap.functor.obj ⊤).isZero_stalk_extendByZero_obj _ fun ⟨x, _, hx⟩ ↦ hy ⟨x, hx⟩

end Stalks

section Pullback

variable {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : IsOpenEmbedding f) {C : Type*} [Category.{u} C]
  {FC : C → C → Type*} {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory.{u} C FC] [HasLimits C] [HasColimits C] [HasZeroObject C] [HasZeroMorphisms C]
  [PreservesLimits (CategoryTheory.forget C)] [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]

variable (C) in
/-- For an open embedding `f`, the natural morphism `f_! f^* G ⟶ G` from the extension by zero
along `f` of the sheaf pullback `TopCat.Sheaf.pullback` of `G`. It identifies `f^* G` with the
restriction of `G` to the range `f(X)`, through Mathlib's `IsOpenEmbedding.sheafPullbackIso` and
`Topology.IsOpenEmbedding.sheafPullbackCompPushforwardIso`, and then applies the counit of the
adjunction `TopologicalSpace.Opens.extendByZeroAdjunction` for `f(X)`. -/
noncomputable def pullbackCompExtendByZeroCounit :
    TopCat.Sheaf.pullback C f ⋙ hf.extendByZero C ⟶ 𝟭 _ :=
  Functor.whiskerRight (sheafPullbackIso C hf).hom _ ≫
    Functor.whiskerRight (hf.sheafPullbackCompPushforwardIso C).hom
      ((hf.isOpenMap.functor.obj ⊤).extendByZero C) ≫
      ((hf.isOpenMap.functor.obj ⊤).extendByZeroAdjunction C).counit

/-- For an open embedding `f`, the morphism `f_! f^* G ⟶ G` is an isomorphism when the stalks of
`G` vanish at the points outside the range of `f`. -/
theorem isIso_pullbackCompExtendByZeroCounit_app {G : Y.Sheaf C}
    (hG : ∀ y ∉ Set.range f, IsZero (G.presheaf.stalk y)) :
    IsIso ((hf.pullbackCompExtendByZeroCounit C).app G) :=
  have := (hf.isOpenMap.functor.obj ⊤).isIso_extendByZeroAdjunction_counit_app
    fun y hy ↦ hG y fun ⟨x, hx⟩ ↦ hy ⟨x, trivial, hx⟩
  IsIso.comp_isIso' (inferInstance : IsIso ((hf.extendByZero C).map
      ((sheafPullbackIso C hf).hom.app G)))
    (IsIso.comp_isIso' (inferInstance : IsIso (((hf.isOpenMap.functor.obj ⊤).extendByZero C).map
      ((hf.sheafPullbackCompPushforwardIso C).hom.app G))) this)

/-- **A sheaf supported on the range of an open embedding is the extension by zero of its
pullback.** For an open embedding `f : X ⟶ Y` and a sheaf `G` on `Y` whose stalks vanish at the
points outside the range of `f`, the extension by zero `f_! f^* G` of its sheaf pullback is
isomorphic to `G`, by `Topology.IsOpenEmbedding.pullbackCompExtendByZeroCounit`. -/
noncomputable def extendByZeroObjPullbackObjIso {G : Y.Sheaf C}
    (hG : ∀ y ∉ Set.range f, IsZero (G.presheaf.stalk y)) :
    (hf.extendByZero C).obj ((TopCat.Sheaf.pullback C f).obj G) ≅ G :=
  have := hf.isIso_pullbackCompExtendByZeroCounit_app hG
  asIso ((hf.pullbackCompExtendByZeroCounit C).app G)

theorem extendByZeroObjPullbackObjIso_hom {G : Y.Sheaf C}
    (hG : ∀ y ∉ Set.range f, IsZero (G.presheaf.stalk y)) :
    (hf.extendByZeroObjPullbackObjIso hG).hom = (hf.pullbackCompExtendByZeroCounit C).app G :=
  (rfl)

end Pullback

end Topology.IsOpenEmbedding
