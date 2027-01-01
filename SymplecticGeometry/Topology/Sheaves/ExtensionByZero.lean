/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Sheaves.ExtensionByZero
public import Mathlib.Topology.Sheaves.KPresheaf
public import Mathlib.Topology.Sheaves.Functors
public import SymplecticGeometry.Topology.Category.TopCat.OnePoint
public import SymplecticGeometry.Topology.Category.TopCat.Opens
public import SymplecticGeometry.Topology.Sheaves.Restrict.Stalks
import SymplecticGeometry.Topology.Sheaves.Compose.Basic
import SymplecticGeometry.Topology.Sheaves.Pushforward
import SymplecticGeometry.Topology.Sheaves.KSheaf.OfPresheaf
import SymplecticGeometry.Topology.Sheaves.Stalks.Basic
import TauCeti.CategoryTheory.Adjunction.Naturality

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

For every sheaf `F`, the counit is a monomorphism, since it is an isomorphism on the stalks at the
points of `U` and its source has zero stalks elsewhere
(`TopologicalSpace.Opens.mono_extendByZeroAdjunction_counit_app`). The proof adapts Tau Ceti's
`AlgebraicGeometry.Scheme.Modules.mono_extendByZeroAdjunction_counit_app`, which proves this for
sheaves of modules on a scheme. For a homeomorphism `f` of `X` that maps `U` into `U`, the
pushforward along `f` of an extension by zero from `U` still has zero stalks outside `U`
(`TopologicalSpace.Opens.isZero_stalk_pushforward_extendByZero_obj`).

For an `F` whose stalks vanish outside `U` and an isomorphism `e : j^* F ≅ G` with a sheaf `G`
on `U`, the inverse of the counit followed by `j_! e` is an isomorphism `F ≅ j_! G`
(`TopologicalSpace.Opens.isoExtendByZeroObj`). Followed by `j_! ψ` and the counit at `F'`, for a
morphism `ψ : G → j^* F'`, it restricts on `U` to `e` followed by `ψ`
(`TopologicalSpace.Opens.sheafRestrict_map_isoExtendByZeroObj_hom_comp`); conversely, a morphism
`φ : F → F'` that restricts on `U` to `e` followed by `ψ` is, after the inverse of the isomorphism,
`j_! ψ` followed by the counit (`TopologicalSpace.Opens.isoExtendByZeroObj_inv_comp`).

The file also compares the sheaves `j_{V!} j_V^* F` for nested open subsets. For `V ≤ W`, the
restriction to `V` of the counit `j_{W!} j_W^* F → F` is an isomorphism
(`TopologicalSpace.Opens.isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app`; for `V = W`
it is the instance
`TopologicalSpace.Opens.isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app_self`), so is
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
(`TopologicalSpace.Opens.isIso_stalkFunctor_map_extendByZeroRestrictMap`). Through the
identification `TopologicalSpace.Opens.extendByZeroRestrictStalkIso` for `U`, at a point of `U`
the isomorphism `F ≅ j_! j^* F'` given by an isomorphism `e : j^* F ≅ j^* F'` is the map on
stalks induced by `e`
(`stalkFunctor_map_isoExtendByZeroObj_hom_comp_extendByZeroRestrictStalkIso_hom`, in the
namespace `TopologicalSpace.Opens`).

Composing sheaves with a functor `G` (Mathlib's `CategoryTheory.sheafCompose`) commutes with
`j_! j^*` when `G` preserves zero morphisms and the colimits that compute stalks: the stalks of
`G(j_! j^* F)` are `G` of those of `j_! j^* F` (`TopCat.Presheaf.stalkCompIso`), so they vanish
off `U` (`TopologicalSpace.Opens.isZero_stalk_sheafCompose_extendByZero_obj`), and on `U` the
morphism `G(j_! j^* F) → G(F)` obtained from the counit is an isomorphism
(`TopologicalSpace.Opens.isIso_sheafRestrict_map_sheafCompose_map_counit`). Then
`TopologicalSpace.Opens.isoExtendByZeroObj` gives an isomorphism `G(j_! j^* F) ≅ j_! j^* G(F)`
(`TopologicalSpace.Opens.sheafComposeExtendByZeroRestrictIso`). Followed by the counit of `G(F)`
it is `G` of the counit of `F`
(`TopologicalSpace.Opens.sheafComposeExtendByZeroRestrictIso_hom_comp_counit`), which determines
it since that counit is a monomorphism, and for `V ≤ W` it commutes with
`TopologicalSpace.Opens.extendByZeroRestrictMap`
(`sheafCompose_map_extendByZeroRestrictMap_comp_sheafComposeExtendByZeroRestrictIso_hom`).
The main example is the twist `Hom(M, -)` of sheaves of `k`-modules,
`G = ihom (ModuleCat.of k M)`, by a finitely presented `k`-module `M`, such as a finite free one:
such a twist preserves filtered colimits by the library's instance
`ModuleCat.preservesFilteredColimits_ihom`. A finite projective module is finitely presented by
Mathlib's lemma `Module.finitePresentation_of_projective`, which is not an instance, so a use for
such a module supplies it by `haveI`.

Finally, the file extends this to an open embedding `f : X ⟶ Y`. Its image `f(X)` is an open
subset, Mathlib's `hf.isOpenMap.functor.obj ⊤`, and `f` is a homeomorphism onto it
(`Topology.IsOpenEmbedding.isoFunctorObjTop`, from
`SymplecticGeometry/Topology/Category/TopCat/Opens.lean`). Extension by zero along `f`
(`Topology.IsOpenEmbedding.extendByZero`) pushes a sheaf forward along this homeomorphism and then
extends it by zero from the range. For the inclusion of an open subset `U` this is Tau Ceti's
extension by zero from `U` (`TopologicalSpace.Opens.isOpenEmbeddingExtendByZeroIso`). Its stalk
at `f x` is the stalk at `x` (`Topology.IsOpenEmbedding.extendByZeroStalkIso`), and its stalks
outside the range of `f` vanish (`Topology.IsOpenEmbedding.isZero_stalk_extendByZero_obj`). Like
extension by zero from an open subset (Tau Ceti's
`TopologicalSpace.Opens.preservesFiniteLimits_extendByZero`), it preserves finite limits
(`Topology.IsOpenEmbedding.preservesFiniteLimits_extendByZero`), since the pushforward along a
homeomorphism is an equivalence.

Extension by zero along `f` is left adjoint to Mathlib's naive pullback of sheaves
`IsOpenEmbedding.sheafPullback` (`Topology.IsOpenEmbedding.extendByZeroAdjunction`); stated with
the naive pullback, the adjunction needs no concreteness assumption on the category of values. It
is transported from Tau Ceti's adjunction for the range `f(X)`: extension by zero along `f` is the
pushforward to the range followed by extension by zero from it
(`Topology.IsOpenEmbedding.extendByZeroIsoPushforwardCompExtendByZero`), the naive pullback
followed by the pushforward to the range is restriction to the range
(`Topology.IsOpenEmbedding.sheafPullbackCompPushforwardIso` from
`Topology/Sheaves/Restrict/Basic.lean`), and the pushforward along the homeomorphism
`X ≅ f(X)` is an equivalence (the instance `TopCat.Sheaf.isEquivalence_pushforward_of_isIso`),
so Mathlib's `CategoryTheory.Adjunction.restrictFullyFaithful` applies. The counit is that
of the range after these identifications (`Topology.IsOpenEmbedding.extendByZeroAdjunction_counit`).
Extension by zero along `f` is fully faithful
(`Topology.IsOpenEmbedding.fullyFaithfulExtendByZero`), so the unit is an isomorphism and
`f^* f_! F ≅ F` (`Topology.IsOpenEmbedding.extendByZeroCompSheafPullbackIso`); these follow Tau
Ceti's `TopologicalSpace.Opens.isIso_extendByZeroAdjunction_unit` and
`TopologicalSpace.Opens.extendByZeroCompSheafRestrictIso` for open subsets. Through
`Topology.IsOpenEmbedding.sheafPullbackIso`, the counit gives a morphism
`f_! f^* G ⟶ G` for the sheaf pullback `f^*`
(`Topology.IsOpenEmbedding.pullbackCompExtendByZeroCounit`). When the
stalks of `G` vanish off the range of `f`, `TopologicalSpace.Opens.isoExtendByZeroObj` for the
range, applied to the identification of `f^* G` with the restriction of `G`, gives an isomorphism
`f_! f^* G ≅ G` (`Topology.IsOpenEmbedding.extendByZeroObjPullbackObjIso`) whose morphism is this
one. For the inclusion `OnePoint.coeHom Y` of a space in its one-point compactification, whose
range misses only the point at infinity, it is enough that the stalk at `∞` vanishes
(`OnePoint.extendByZeroObjPullbackObjIso`). For a subset `X` of a space `M`, with inclusion
`i : X → M`, the file also names the functor `F ↦ f_! i^* F` from sheaves on `M` to sheaves on
`OnePoint X`, for `f = OnePoint.coeHom X` (`OnePoint.extendByZeroPullbackSubtype`).

## References

* [R. Hartshorne, *Algebraic Geometry*, Exercise II.1.19][Hartshorne1977]
-/

public section

open CategoryTheory Limits TopologicalSpace Topology Opposite

universe u v

namespace TopologicalSpace.Opens

variable {D : Type*} [Category* D] [HasZeroObject D] {X : TopCat.{u}}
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

/-- The restriction to an open subset `U` of the counit `j_! j^* F → F` of extension by zero along
`U` is an isomorphism.

The space is written `TopCat.of Y` so that instance search finds this for any space: `TopCat.of Y`
unifies with every `X : TopCat`, while a statement for `X : TopCat` is keyed on the carrier of `X`
as a projection, which instance search reduces away for a space written `TopCat.of Z`. -/
instance isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app_self {Y : Type u}
    [TopologicalSpace Y] [HasSheafify (Opens.grothendieckTopology (TopCat.of Y)) D]
    (U : Opens (TopCat.of Y)) (F : (TopCat.of Y).Sheaf D) :
    IsIso (U.sheafRestrict.map ((U.extendByZeroAdjunction D).counit.app F)) :=
  isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app le_rfl F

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
  rw [← cancel_mono (V.sheafRestrict.map ((W.extendByZeroAdjunction D).counit.app F))]
  exact ((V.extendByZeroAdjunction D).homEquiv_comp_map_eq_iff f g _).2 hfg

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

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasColimits C]
  {X : TopCat.{v}} [HasSheafify (Opens.grothendieckTopology X) C] (U : Opens X)

/-- At a point of `U`, the counit `j_! j^* F → F` of extension by zero along `U` is an isomorphism
on stalks. -/
theorem isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app (F : X.Sheaf C) {x : X}
    (hx : x ∈ U) :
    IsIso ((TopCat.Presheaf.stalkFunctor C x).map
      ((U.extendByZeroAdjunction C).counit.app F).hom) :=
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
-- Not `@[simp]`: the left side contains `hx` only inside the proof `h hx`, so matching it does not
-- determine `hx`, and `simp` would have to prove `x ∈ V` as a side goal, which its default
-- discharger does not do from the local context. Use it with `rw`, or as a term.
@[reassoc]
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
  · exact ⟨(hF x hx).to_ _, (U.isZero_stalk_extendByZero_obj _ hx).eq_of_src _ _,
      (hF x hx).eq_of_src _ _⟩

/-- For a sheaf `F` on a space `TopCat.of Y`, with values in a concrete category whose forgetful
functor preserves limits and filtered colimits and reflects isomorphisms, the counit
`j_! j^* F → F` of the adjunction between extension by zero and restriction along the inclusion
`j` of an open subset `U` is a monomorphism: it is an isomorphism on the stalks at the points of
`U`, and the stalks of `j_! j^* F` vanish at the other points.

The space is written `TopCat.of Y`, as in
`isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app_self`, so that instance search finds
this for any space, whether written `TopCat.of Z` or not. -/
instance mono_extendByZeroAdjunction_counit_app {FC : C → C → Type*} {CC : C → Type v}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{v} C FC] [HasLimits C]
    [PreservesLimits (CategoryTheory.forget C)]
    [PreservesFilteredColimits (CategoryTheory.forget C)]
    [(CategoryTheory.forget C).ReflectsIsomorphisms] {Y : Type v} [TopologicalSpace Y]
    [HasSheafify (Opens.grothendieckTopology (TopCat.of Y)) C] (U : Opens (TopCat.of Y))
    (F : (TopCat.of Y).Sheaf C) :
    Mono ((U.extendByZeroAdjunction C).counit.app F) := by
  refine (TopCat.Presheaf.mono_iff_stalk_mono _).2 fun x ↦ ?_
  by_cases hx : x ∈ U
  · have := U.isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app F hx
    infer_instance
  · exact (U.isZero_stalk_extendByZero_obj _ hx).mono _

/-- For a homeomorphism `f` of `X` that maps `U` into `U`, the pushforward along `f` of the
extension by zero `j_! G` of a sheaf `G` on `U` has zero stalks at the points outside `U`. -/
theorem isZero_stalk_pushforward_extendByZero_obj (f : X ≃ₜ X) (hU : Set.MapsTo f U U)
    (G : Sheaf (Opens.grothendieckTopology U) C) {y : X} (hy : y ∉ U) :
    IsZero (((TopCat.Sheaf.pushforward C (TopCat.isoOfHomeo f).hom).obj
      ((U.extendByZero C).obj G)).presheaf.stalk y) := by
  obtain ⟨x, rfl⟩ := f.surjective y
  exact (U.isZero_stalk_extendByZero_obj _ fun hx ↦ hy (hU hx)).of_iso
    (TopCat.Presheaf.stalkPushforwardIso (f := (TopCat.isoOfHomeo f).hom) f.isInducing _ x)

section IsoExtendByZeroObj

variable {FC : C → C → Type*} {CC : C → Type v} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory.{v} C FC] [HasLimits C] [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms] {F : X.Sheaf C}
  {G : Sheaf (Opens.grothendieckTopology U) C}

/-- A sheaf `F` whose stalks vanish at the points outside the open subset `U` is the extension by
zero `j_! G` of every sheaf `G` on `U` isomorphic to its restriction `j^* F`: the inverse of the
counit `j_! j^* F → F`, an isomorphism by
`TopologicalSpace.Opens.isIso_extendByZeroAdjunction_counit_app`, followed by `j_!` of the
isomorphism `j^* F ≅ G`. -/
noncomputable def isoExtendByZeroObj (hF : ∀ x ∉ U, IsZero (F.presheaf.stalk x))
    (e : U.sheafRestrict.obj F ≅ G) : F ≅ (U.extendByZero C).obj G :=
  have := U.isIso_extendByZeroAdjunction_counit_app hF
  (asIso ((U.extendByZeroAdjunction C).counit.app F)).symm ≪≫ (U.extendByZero C).mapIso e

theorem isoExtendByZeroObj_hom (hF : ∀ x ∉ U, IsZero (F.presheaf.stalk x))
    (e : U.sheafRestrict.obj F ≅ G) :
    haveI := U.isIso_extendByZeroAdjunction_counit_app hF
    (U.isoExtendByZeroObj hF e).hom =
      inv ((U.extendByZeroAdjunction C).counit.app F) ≫ (U.extendByZero C).map e.hom :=
  (rfl)

theorem isoExtendByZeroObj_inv (hF : ∀ x ∉ U, IsZero (F.presheaf.stalk x))
    (e : U.sheafRestrict.obj F ≅ G) :
    (U.isoExtendByZeroObj hF e).inv =
      (U.extendByZero C).map e.inv ≫ (U.extendByZeroAdjunction C).counit.app F :=
  (rfl)

/-- The isomorphism `F ≅ j_! G`, followed by `j_!` of a morphism `ψ : G → j^* F'` and by the
counit `j_! j^* F' → F'`, restricts on `U` to the isomorphism `j^* F ≅ G` followed by `ψ`. -/
theorem sheafRestrict_map_isoExtendByZeroObj_hom_comp
    (hF : ∀ x ∉ U, IsZero (F.presheaf.stalk x)) (e : U.sheafRestrict.obj F ≅ G) {F' : X.Sheaf C}
    (ψ : G ⟶ U.sheafRestrict.obj F') :
    U.sheafRestrict.map ((U.isoExtendByZeroObj hF e).hom ≫ (U.extendByZero C).map ψ ≫
        (U.extendByZeroAdjunction C).counit.app F') =
      e.hom ≫ ψ := by
  have := U.isIso_extendByZeroAdjunction_counit_app hF
  simp [isoExtendByZeroObj_hom]

/-- A morphism `φ : F → F'` whose restriction to `U` is the isomorphism `j^* F ≅ G` followed by
`ψ : G → j^* F'` is, after the inverse of the isomorphism `F ≅ j_! G`, the morphism `j_! ψ`
followed by the counit `j_! j^* F' → F'`. -/
@[reassoc]
theorem isoExtendByZeroObj_inv_comp (hF : ∀ x ∉ U, IsZero (F.presheaf.stalk x))
    (e : U.sheafRestrict.obj F ≅ G) {F' : X.Sheaf C} (φ : F ⟶ F')
    (ψ : G ⟶ U.sheafRestrict.obj F') (h : U.sheafRestrict.map φ = e.hom ≫ ψ) :
    (U.isoExtendByZeroObj hF e).inv ≫ φ =
      (U.extendByZero C).map ψ ≫ (U.extendByZeroAdjunction C).counit.app F' := by
  rw [isoExtendByZeroObj_inv, Category.assoc, ← (U.extendByZeroAdjunction C).counit_naturality,
    ← Functor.map_comp_assoc, h, Iso.inv_hom_id_assoc]

/-- For an isomorphism `e : j^* F ≅ j^* F'`, the isomorphism `F ≅ j_! j^* F'`, followed by the
counit `j_! j^* F' → F'`, restricts on `U` to `e`. -/
theorem sheafRestrict_map_isoExtendByZeroObj_hom_comp_counit
    (hF : ∀ x ∉ U, IsZero (F.presheaf.stalk x)) {F' : X.Sheaf C}
    (e : U.sheafRestrict.obj F ≅ U.sheafRestrict.obj F') :
    U.sheafRestrict.map ((U.isoExtendByZeroObj hF e).hom ≫
        (U.extendByZeroAdjunction C).counit.app F') = e.hom := by
  simpa using U.sheafRestrict_map_isoExtendByZeroObj_hom_comp hF e (𝟙 _)

/-- For an isomorphism `e : j^* F ≅ j^* F'` and a point `x` of `U`, the isomorphism
`F ≅ j_! j^* F'` on the stalks at `x`, followed by the identification of the stalk of
`j_! j^* F'` at `x` with that of `F'`, is the map on stalks at `x` induced by `e`. -/
@[reassoc (attr := simp)]
theorem stalkFunctor_map_isoExtendByZeroObj_hom_comp_extendByZeroRestrictStalkIso_hom
    (hF : ∀ x ∉ U, IsZero (F.presheaf.stalk x)) {F' : X.Sheaf C}
    (e : U.sheafRestrict.obj F ≅ U.sheafRestrict.obj F') (x : U) :
    (TopCat.Presheaf.stalkFunctor C (x : X)).map (U.isoExtendByZeroObj hF e).hom.hom ≫
        (U.extendByZeroRestrictStalkIso F' x.property).hom =
      U.sheafRestrictStalkMap e.hom x := by
  rw [extendByZeroRestrictStalkIso_hom, ← Functor.map_comp,
    ← ObjectProperty.FullSubcategory.comp_hom, ← sheafRestrictStalkMap_sheafRestrict_map,
    sheafRestrict_map_isoExtendByZeroObj_hom_comp_counit]

/-- For an isomorphism `e : j^* F ≅ j^* F'`, a morphism `φ : F → F'` whose restriction to `U` is
`e` is, after the inverse of the isomorphism `F ≅ j_! j^* F'`, the counit `j_! j^* F' → F'`. -/
@[reassoc]
theorem isoExtendByZeroObj_inv_comp_eq_counit (hF : ∀ x ∉ U, IsZero (F.presheaf.stalk x))
    {F' : X.Sheaf C} (e : U.sheafRestrict.obj F ≅ U.sheafRestrict.obj F') (φ : F ⟶ F')
    (h : U.sheafRestrict.map φ = e.hom) :
    (U.isoExtendByZeroObj hF e).inv ≫ φ = (U.extendByZeroAdjunction C).counit.app F' := by
  simpa using U.isoExtendByZeroObj_inv_comp hF e φ (𝟙 _) (by rw [h, Category.comp_id])

end IsoExtendByZeroObj

section SheafCompose

variable {D : Type*} [Category.{v} D] [HasColimits D] (G : C ⥤ D)
  [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
  [(Opens.grothendieckTopology X).HasSheafCompose G] (F : X.Sheaf C)

/-- For a functor `G` that preserves zero morphisms and the colimits defining stalks, the stalks
of `G(j_! j^* F)` vanish at the points outside `U`. -/
theorem isZero_stalk_sheafCompose_extendByZero_obj [HasZeroMorphisms C] [HasZeroMorphisms D]
    [G.PreservesZeroMorphisms] {x : X} (hx : x ∉ U) :
    IsZero (TopCat.Presheaf.stalk (TopCat.Sheaf.presheaf
      ((sheafCompose _ G).obj ((U.extendByZero C).obj (U.sheafRestrict.obj F)))) x) :=
  (Functor.map_isZero G (U.isZero_stalk_extendByZero_obj _ hx)).of_iso
    (TopCat.Presheaf.stalkCompIso _ x _)

variable {FD : D → D → Type*} {CD : D → Type v} [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)]
  [ConcreteCategory.{v} D FD] [HasLimits D] [PreservesLimits (CategoryTheory.forget D)]
  [PreservesFilteredColimits (CategoryTheory.forget D)]
  [(CategoryTheory.forget D).ReflectsIsomorphisms]

/-- For a functor `G` that preserves the colimits defining stalks, the morphism
`G(j_! j^* F) → G(F)`, `G` applied to the counit of extension by zero, is an isomorphism on `U`. -/
instance isIso_sheafRestrict_map_sheafCompose_map_counit :
    IsIso (U.sheafRestrict.map
      ((sheafCompose _ G).map ((U.extendByZeroAdjunction C).counit.app F))) :=
  U.isIso_sheafRestrict_map_of_isIso_stalkFunctor_map _ fun x hx ↦
    have := U.isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app F hx
    TopCat.Presheaf.isIso_stalkFunctor_map_sheafCompose_map _ x _

variable [HasZeroMorphisms C] [HasZeroMorphisms D] [G.PreservesZeroMorphisms] [HasZeroObject D]
  [HasSheafify (Opens.grothendieckTopology X) D]

/-- **Composing with a functor commutes with extension by zero.** For a functor `G` that preserves
zero morphisms and the colimits defining stalks, an open subset `U` of `X` with inclusion `j`, and
a sheaf `F` on `X`, the isomorphism `G(j_! j^* F) ≅ j_! j^* G(F)`: the unique morphism that,
followed by the counit of `G(F)`, is `G` applied to the counit of `F`
(`sheafComposeExtendByZeroRestrictIso_hom_comp_counit`). -/
noncomputable def sheafComposeExtendByZeroRestrictIso :
    (sheafCompose _ G).obj ((U.extendByZero C).obj (U.sheafRestrict.obj F)) ≅
      (U.extendByZero D).obj (U.sheafRestrict.obj ((sheafCompose _ G).obj F)) :=
  U.isoExtendByZeroObj (fun _ hx ↦ U.isZero_stalk_sheafCompose_extendByZero_obj G F hx)
    (asIso (U.sheafRestrict.map
      ((sheafCompose _ G).map ((U.extendByZeroAdjunction C).counit.app F))))

/-- The inverse of `sheafComposeExtendByZeroRestrictIso`, followed by `G` applied to the counit
`j_! j^* F → F`, is the counit `j_! j^* G(F) → G(F)`. -/
@[reassoc (attr := simp)]
theorem sheafComposeExtendByZeroRestrictIso_inv_comp_sheafCompose_map_counit :
    (U.sheafComposeExtendByZeroRestrictIso G F).inv ≫
        (sheafCompose _ G).map ((U.extendByZeroAdjunction C).counit.app F) =
      (U.extendByZeroAdjunction D).counit.app ((sheafCompose _ G).obj F) :=
  U.isoExtendByZeroObj_inv_comp_eq_counit _ _ _ rfl

/-- The isomorphism `sheafComposeExtendByZeroRestrictIso`, followed by the counit
`j_! j^* G(F) → G(F)`, is `G` applied to the counit `j_! j^* F → F`. Since that counit is a
monomorphism, this characterizes the isomorphism. -/
@[reassoc (attr := simp)]
theorem sheafComposeExtendByZeroRestrictIso_hom_comp_counit :
    (U.sheafComposeExtendByZeroRestrictIso G F).hom ≫
        (U.extendByZeroAdjunction D).counit.app ((sheafCompose _ G).obj F) =
      (sheafCompose _ G).map ((U.extendByZeroAdjunction C).counit.app F) := by
  rw [← sheafComposeExtendByZeroRestrictIso_inv_comp_sheafCompose_map_counit,
    Iso.hom_inv_id_assoc]

/-- For open subsets `V ≤ W`, the isomorphisms `sheafComposeExtendByZeroRestrictIso` of `V` and of
`W` commute with `G` applied to the morphism `j_{V!} j_V^* F → j_{W!} j_W^* F` and with the
morphism `j_{V!} j_V^* G(F) → j_{W!} j_W^* G(F)` of
`TopologicalSpace.Opens.extendByZeroRestrictMap`. -/
@[reassoc]
theorem sheafCompose_map_extendByZeroRestrictMap_comp_sheafComposeExtendByZeroRestrictIso_hom
    {V W : Opens X} (h : V ≤ W) :
    (sheafCompose _ G).map (extendByZeroRestrictMap h F) ≫
        (W.sheafComposeExtendByZeroRestrictIso G F).hom =
      (V.sheafComposeExtendByZeroRestrictIso G F).hom ≫
        extendByZeroRestrictMap h ((sheafCompose _ G).obj F) := by
  rw [← cancel_mono ((W.extendByZeroAdjunction D).counit.app ((sheafCompose _ G).obj F)),
    Category.assoc, Category.assoc, sheafComposeExtendByZeroRestrictIso_hom_comp_counit,
    extendByZeroRestrictMap_comp_counit, sheafComposeExtendByZeroRestrictIso_hom_comp_counit,
    ← Functor.map_comp, extendByZeroRestrictMap_comp_counit]

end SheafCompose

end TopologicalSpace.Opens

namespace TopCat.Sheaf

open TopologicalSpace.Opens

variable {D : Type*} [Category* D] [HasZeroObject D] {X : TopCat.{u}}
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

variable {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : IsOpenEmbedding f) (C : Type*) [Category* C]
  [HasZeroObject C] [HasSheafify (Opens.grothendieckTopology Y) C]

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

/-- Extension by zero along an open embedding is the pushforward along the homeomorphism
`X ≅ f(X)`, followed by extension by zero from the open subset `f(X)`. -/
noncomputable def extendByZeroIsoPushforwardCompExtendByZero :
    hf.extendByZero C ≅ TopCat.Sheaf.pushforward C hf.isoFunctorObjTop.hom ⋙
      (hf.isOpenMap.functor.obj ⊤).extendByZero C :=
  Iso.refl _

/-- Extension by zero along an open embedding preserves finite limits. -/
instance preservesFiniteLimits_extendByZero [HasFiniteLimits C] :
    PreservesFiniteLimits (hf.extendByZero C) :=
  comp_preservesFiniteLimits _ _

end Topology.IsOpenEmbedding

namespace TopologicalSpace.Opens

variable {Y : TopCat.{u}} (C : Type*) [Category* C] [HasZeroObject C]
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
  pushforwardCompExtendByZeroIsoOfEq C (isOpenEmbedding_obj_top U).symm _
    U.isOpenEmbedding.coe_isoFunctorObjTop_hom_apply

end TopologicalSpace.Opens

namespace Topology.IsOpenEmbedding

section Adjunction

variable {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : IsOpenEmbedding f) (C : Type*) [Category.{u} C]
  [HasZeroObject C] [HasSheafify (Opens.grothendieckTopology Y) C]

/-- Extension by zero along an open embedding is fully faithful. -/
noncomputable def fullyFaithfulExtendByZero : (hf.extendByZero C).FullyFaithful :=
  (Functor.FullyFaithful.ofFullyFaithful (TopCat.Sheaf.pushforward C hf.isoFunctorObjTop.hom)).comp
    ((hf.isOpenMap.functor.obj ⊤).extendByZeroAdjunction C).fullyFaithfulLOfIsIsoUnit

/-- **Extension by zero along an open embedding is left adjoint to pullback.** For an open
embedding `f : X ⟶ Y`, the extension by zero `f_!` is left adjoint to Mathlib's naive pullback of
sheaves `IsOpenEmbedding.sheafPullback` along `f`. Its counit is described by
`Topology.IsOpenEmbedding.extendByZeroAdjunction_counit`. -/
noncomputable def extendByZeroAdjunction : hf.extendByZero C ⊣ hf.sheafPullback C :=
  ((hf.isOpenMap.functor.obj ⊤).extendByZeroAdjunction C).restrictFullyFaithful
    (Functor.FullyFaithful.ofFullyFaithful (TopCat.Sheaf.pushforward C hf.isoFunctorObjTop.hom))
    (Functor.FullyFaithful.id _)
    ((hf.extendByZeroIsoPushforwardCompExtendByZero C).symm ≪≫ (Functor.rightUnitor _).symm)
    (Functor.leftUnitor _ ≪≫ (hf.sheafPullbackCompPushforwardIso C).symm)

/-- The counit `f_! f^* G ⟶ G` of `Topology.IsOpenEmbedding.extendByZeroAdjunction` identifies the
pullback `f^* G` with the restriction of `G` to the range `f(X)`
(`Topology.IsOpenEmbedding.sheafPullbackCompPushforwardIso`), and then applies the counit of
`TopologicalSpace.Opens.extendByZeroAdjunction` for `f(X)`. -/
theorem extendByZeroAdjunction_counit :
    (hf.extendByZeroAdjunction C).counit =
      Functor.whiskerLeft _ (hf.extendByZeroIsoPushforwardCompExtendByZero C).hom ≫
        Functor.whiskerRight (hf.sheafPullbackCompPushforwardIso C).hom
          ((hf.isOpenMap.functor.obj ⊤).extendByZero C) ≫
        ((hf.isOpenMap.functor.obj ⊤).extendByZeroAdjunction C).counit := by
  ext G : 2
  simpa [extendByZeroAdjunction] using
    ((hf.isOpenMap.functor.obj ⊤).extendByZeroAdjunction C).map_restrictFullyFaithful_counit_app
      (Functor.FullyFaithful.ofFullyFaithful (TopCat.Sheaf.pushforward C hf.isoFunctorObjTop.hom))
      (Functor.FullyFaithful.id _)
      ((hf.extendByZeroIsoPushforwardCompExtendByZero C).symm ≪≫ (Functor.rightUnitor _).symm)
      (Functor.leftUnitor _ ≪≫ (hf.sheafPullbackCompPushforwardIso C).symm) G

/-- Extension by zero along an open embedding is a left adjoint, so it preserves all colimits. -/
instance isLeftAdjoint_extendByZero : (hf.extendByZero C).IsLeftAdjoint :=
  (hf.extendByZeroAdjunction C).isLeftAdjoint

/-- The unit `F ⟶ f^* f_! F` of the adjunction between extension by zero and pullback along an
open embedding is an isomorphism. -/
instance isIso_extendByZeroAdjunction_unit : IsIso (hf.extendByZeroAdjunction C).unit :=
  have := (hf.fullyFaithfulExtendByZero C).full
  have := (hf.fullyFaithfulExtendByZero C).faithful
  inferInstance

/-- **Pulling back the extension by zero recovers the sheaf.** For an open embedding `f`, the
pullback along `f` of the extension by zero of a sheaf `F` on `X` is naturally isomorphic to `F`,
by the inverse of the unit of `Topology.IsOpenEmbedding.extendByZeroAdjunction`. -/
noncomputable def extendByZeroCompSheafPullbackIso :
    hf.extendByZero C ⋙ hf.sheafPullback C ≅ 𝟭 _ :=
  (asIso (hf.extendByZeroAdjunction C).unit).symm

/-- The inverse of `Topology.IsOpenEmbedding.extendByZeroCompSheafPullbackIso` is the unit of
`Topology.IsOpenEmbedding.extendByZeroAdjunction`. -/
@[simp]
theorem extendByZeroCompSheafPullbackIso_inv_app (F : X.Sheaf C) :
    (hf.extendByZeroCompSheafPullbackIso C).inv.app F = (hf.extendByZeroAdjunction C).unit.app F :=
  (rfl)

end Adjunction

section Stalks

variable {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : IsOpenEmbedding f) {C : Type*} [Category.{u} C]
  [HasZeroObject C] [HasColimits C]
  [HasSheafify (Opens.grothendieckTopology Y) C]

/-- For an open embedding `f` and a point `x` of `X`, the stalk at `f x` of the extension by zero
of a sheaf `F` along `f` is the stalk of `F` at `x`. -/
noncomputable def extendByZeroStalkIso (F : X.Sheaf C) (x : X) :
    ((hf.extendByZero C).obj F).presheaf.stalk (f x) ≅ F.presheaf.stalk x :=
  eqToIso (congrArg _ (hf.coe_isoFunctorObjTop_hom_apply x).symm) ≪≫
    ((hf.isOpenMap.functor.obj ⊤).extendByZeroCompStalkFunctorIso
        (hf.isoFunctorObjTop.hom x)).app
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
  [ConcreteCategory.{u} C FC] [HasLimits C] [HasColimits C] [HasZeroObject C]
  [PreservesLimits (CategoryTheory.forget C)] [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]

variable (C) in
/-- For an open embedding `f`, the natural morphism `f_! f^* G ⟶ G` from the extension by zero
along `f` of the sheaf pullback `TopCat.Sheaf.pullback` of `G`:
`Topology.IsOpenEmbedding.sheafPullbackIso` identifies this pullback with the naive one
`IsOpenEmbedding.sheafPullback`, and then the counit of the adjunction
`Topology.IsOpenEmbedding.extendByZeroAdjunction` applies. -/
noncomputable def pullbackCompExtendByZeroCounit :
    TopCat.Sheaf.pullback C f ⋙ hf.extendByZero C ⟶ 𝟭 _ :=
  Functor.whiskerRight (hf.sheafPullbackIso C).hom _ ≫ (hf.extendByZeroAdjunction C).counit

variable (C) in
theorem pullbackCompExtendByZeroCounit_def :
    hf.pullbackCompExtendByZeroCounit C =
      Functor.whiskerRight (hf.sheafPullbackIso C).hom _ ≫
        (hf.extendByZeroAdjunction C).counit :=
  (rfl)

/-- **A sheaf supported on the range of an open embedding is the extension by zero of its
pullback.** For an open embedding `f : X ⟶ Y` and a sheaf `G` on `Y` whose stalks vanish at the
points outside the range of `f`, the extension by zero `f_! f^* G` of its sheaf pullback is
isomorphic to `G`. It is the inverse of `TopologicalSpace.Opens.isoExtendByZeroObj` for the range
`f(X)`, applied to the identification of the restriction of `G` to `f(X)` with the pushforward of
`f^* G` along `X ≅ f(X)`; its morphism is `Topology.IsOpenEmbedding.pullbackCompExtendByZeroCounit`
(`Topology.IsOpenEmbedding.extendByZeroObjPullbackObjIso_hom`). -/
noncomputable def extendByZeroObjPullbackObjIso {G : Y.Sheaf C}
    (hG : ∀ y ∉ Set.range f, IsZero (G.presheaf.stalk y)) :
    (hf.extendByZero C).obj ((TopCat.Sheaf.pullback C f).obj G) ≅ G :=
  ((hf.isOpenMap.functor.obj ⊤).isoExtendByZeroObj
    (fun y hy ↦ hG y fun ⟨x, hx⟩ ↦ hy ⟨x, trivial, hx⟩)
    (((hf.sheafPullbackCompPushforwardIso C).app G).symm ≪≫
      (TopCat.Sheaf.pushforward C hf.isoFunctorObjTop.hom).mapIso
        ((hf.sheafPullbackIso C).app G).symm)).symm

theorem extendByZeroObjPullbackObjIso_hom {G : Y.Sheaf C}
    (hG : ∀ y ∉ Set.range f, IsZero (G.presheaf.stalk y)) :
    (hf.extendByZeroObjPullbackObjIso hG).hom = (hf.pullbackCompExtendByZeroCounit C).app G := by
  rw [extendByZeroObjPullbackObjIso, Iso.symm_hom, Opens.isoExtendByZeroObj_inv,
    pullbackCompExtendByZeroCounit_def, NatTrans.comp_app, extendByZeroAdjunction_counit]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, Iso.trans_inv,
    Iso.symm_inv, Functor.mapIso_inv, Iso.app_hom, Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((hf.extendByZero C).map _),
    (hf.extendByZeroIsoPushforwardCompExtendByZero C).hom.naturality]
  simp only [extendByZeroIsoPushforwardCompExtendByZero, Iso.refl_hom, NatTrans.id_app]
  -- the identity is typed at `(hf.extendByZero C).obj _`, which `Category.id_comp` cannot rewrite
  -- in a composite with a morphism from the unfolded object, so the step goes through `congrArg`
  exact (congrArg (· ≫ _) (Category.id_comp _)).symm

end Pullback

end Topology.IsOpenEmbedding

namespace OnePoint

variable {Y : Type u} [TopologicalSpace Y] {C : Type*} [Category.{u} C]
  {FC : C → C → Type*} {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory.{u} C FC] [HasLimits C] [HasColimits C] [HasZeroObject C]
  [PreservesLimits (CategoryTheory.forget C)] [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]

/-- **A sheaf on `OnePoint Y` with zero stalk at `∞` is the extension by zero of its pullback.**
For a sheaf `G` on the one-point compactification `OnePoint Y` whose stalk at the point at
infinity vanishes, the extension by zero `f_! f^* G` of its sheaf pullback along the open
embedding `f = OnePoint.coeHom Y : Y → OnePoint Y` is isomorphic to `G`. This is
`Topology.IsOpenEmbedding.extendByZeroObjPullbackObjIso` for `f`, whose range misses only `∞`. -/
noncomputable def extendByZeroObjPullbackObjIso {G : (TopCat.of (OnePoint Y)).Sheaf C}
    (hG : IsZero (G.presheaf.stalk ∞)) :
    (isOpenEmbedding_coeHom.extendByZero C).obj ((TopCat.Sheaf.pullback C (coeHom Y)).obj G) ≅
      G :=
  isOpenEmbedding_coeHom.extendByZeroObjPullbackObjIso fun _ hy ↦
    notMem_range_coe_iff.1 (coe_coeHom (X := Y) ▸ hy) ▸ hG

theorem extendByZeroObjPullbackObjIso_hom {G : (TopCat.of (OnePoint Y)).Sheaf C}
    (hG : IsZero (G.presheaf.stalk ∞)) :
    (extendByZeroObjPullbackObjIso hG).hom =
      (isOpenEmbedding_coeHom.pullbackCompExtendByZeroCounit C).app G :=
  Topology.IsOpenEmbedding.extendByZeroObjPullbackObjIso_hom _ _

section Subtype

variable {M : Type u} [TopologicalSpace M]

variable (C) in
/-- For a subset `X` of a topological space `M`, the functor `F ↦ f_! i^* F` from sheaves on `M`
to sheaves on `OnePoint X`: the sheaf pullback along the inclusion `i : X → M`, followed by the
extension by zero along the open embedding `f = OnePoint.coeHom X : X → OnePoint X`. -/
noncomputable def extendByZeroPullbackSubtype (X : Set M) :
    (TopCat.of M).Sheaf C ⥤ (TopCat.of (OnePoint X)).Sheaf C :=
  TopCat.Sheaf.pullback C (TopCat.ofHom (ContinuousMap.subtypeVal X)) ⋙
    isOpenEmbedding_coeHom.extendByZero C

variable (C) in
theorem extendByZeroPullbackSubtype_def (X : Set M) :
    extendByZeroPullbackSubtype C X =
      TopCat.Sheaf.pullback C (TopCat.ofHom (ContinuousMap.subtypeVal X)) ⋙
        isOpenEmbedding_coeHom.extendByZero C :=
  (rfl)

theorem extendByZeroPullbackSubtype_obj (X : Set M) (F : (TopCat.of M).Sheaf C) :
    (extendByZeroPullbackSubtype C X).obj F =
      (isOpenEmbedding_coeHom.extendByZero C).obj
        ((TopCat.Sheaf.pullback C (TopCat.ofHom (ContinuousMap.subtypeVal X))).obj F) :=
  (rfl)

theorem extendByZeroPullbackSubtype_map (X : Set M) {F G : (TopCat.of M).Sheaf C} (φ : F ⟶ G) :
    (extendByZeroPullbackSubtype C X).map φ =
      eqToHom (extendByZeroPullbackSubtype_obj X F) ≫
        (isOpenEmbedding_coeHom.extendByZero C).map
          ((TopCat.Sheaf.pullback C (TopCat.ofHom (ContinuousMap.subtypeVal X))).map φ) ≫
        eqToHom (extendByZeroPullbackSubtype_obj X G).symm :=
  -- Both `eqToHom`s are identities once `extendByZeroPullbackSubtype` is unfolded, which only
  -- this file can do; they are needed since other files do not see that the two sides have the
  -- same type.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

end Subtype

end OnePoint
