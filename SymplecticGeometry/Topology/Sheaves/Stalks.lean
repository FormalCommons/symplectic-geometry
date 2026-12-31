/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Stalks
public import TauCeti.Topology.Sheaves.Stalks
public import TauCeti.Topology.Sheaves.Stalks.Pullback
public import TauCeti.Topology.Sheaves.Functors
public import SymplecticGeometry.Topology.Category.TopCat.IsIso
public import SymplecticGeometry.Topology.Sheaves.Pushforward
import Mathlib.CategoryTheory.Filtered.Final
import TauCeti.Topology.Sheaves.FiberStalk
import SymplecticGeometry.CategoryTheory.Limits.Final

/-!
# Stalks of a pushforward and of a sheaf pullback

For a continuous map `f : X → Y` and a presheaf `F` on `X`, Mathlib's
`TopCat.Presheaf.stalkPushforward` is the comparison map `(f_* F)_{f x} → F_x`, and
`TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing` says that it is an
isomorphism when `f` is inducing: the preimages of the neighbourhoods of `f x` are then cofinal
among the neighbourhoods of `x`. This file names that isomorphism, for presheaves with values in
any category with colimits, and says what it does on germs. This generalizes Tau Ceti's
`TauCeti.Topology.pushforwardStalkIso`, which is the same isomorphism, natural in the sheaf, for
sheaves of abelian groups only; its definition is the same `asIso` of Mathlib's comparison map.
The naturality here is Tau Ceti's `TopCat.Presheaf.stalkPushforward_naturality`.

For an inducing `f` and an isomorphism `α : f_* F ≅ G` with `G` a presheaf on `Y`, the
inverse of that isomorphism followed by the stalk map of `α` at `f x` is an isomorphism
`F_x ≅ G_{f x}`. Its inverse is Mathlib's `AlgebraicGeometry.PresheafedSpace.Hom.stalkMap` for
the morphism of presheafed spaces given by `f` and `α.inv`. Since every open set of `X` is the
preimage of an open set of `Y`, its germ lemma over preimages determines it, and gives its
identity and composition laws, the analogues of Mathlib's
`AlgebraicGeometry.PresheafedSpace.stalkMap.id` and
`AlgebraicGeometry.PresheafedSpace.stalkMap.comp`.

For a continuous map `f : X ⟶ Y` and a sheaf `F` on `Y`, Mathlib's sheaf pullback
`TopCat.Sheaf.pullback` is the sheafification of the presheaf pullback, whose stalk at `x` is
`F_{f x}` by Mathlib's `TopCat.Presheaf.stalkPullbackIso`. Sheafification does not change
stalks (Tau Ceti's `TopCat.Presheaf.isIso_stalkFunctor_map_toSheafify`), so the stalk of the sheaf
pullback at `x` is `F_{f x}` too: Tau Ceti's `TopCat.Sheaf.stalkPullbackIso`, written in the
direction `F_{f x} ≅ (f^* F)_x`. The file describes that isomorphism on germs through the unit
`F ⟶ f_* f^* F` of the adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction`.
For any `f`, the morphism `f^* F ⟶ G` that this adjunction attaches to a morphism
`g : F ⟶ f_* G` acts on the stalk at `x` as `g` acts on the stalk at `f x`, preceded by the
isomorphism of stalks of the pullback and followed by Mathlib's comparison map
`TopCat.Presheaf.stalkPushforward`. For an inducing `f`, that map is the isomorphism above, so
the transpose is an isomorphism once `g` is one on the stalks at the points of the range of `f`.

The sections of `f^* F` over an open set `O` of `X` on which `f` is an open embedding are those of
`F` over `f '' O`, even when `f` is not injective on all of `X`: the unit followed by the
restriction from `f⁻¹ (f '' O)` to `O` is bijective. Injectivity compares germs through
`stalkPullbackIso`. For surjectivity, a section of `f^* F` over `O` agrees near each point with
the image of a section of `F`; these local sections agree on overlaps because `f` is injective
on `O`, and they glue. The gluing follows Mathlib's
`TopCat.Presheaf.app_surjective_of_injective_of_locally_surjective`, and the local step is
`TopCat.Sheaf.exists_map_pullbackPushforwardUnit_app_eq_map`.

Two morphisms of sheaves with values in a concrete category, whose forgetful functor preserves
limits and filtered colimits and reflects isomorphisms, are equal once they agree on every stalk:
their sections then agree on every germ, and Mathlib's `TopCat.Presheaf.section_ext` applies.

A morphism of presheaves that is an isomorphism on a cofinal family of open
neighbourhoods of `x` is an isomorphism on the stalks at `x`: such a family is final among the
open neighbourhoods of `x`, so `CategoryTheory.Functor.Final.isIso_colimMap` applies.

The stalk of a pushforward `f_* F` of a sheaf vanishes off the closure of the range of `f`, for
sheaves with values in any category with colimits and zero morphisms: near such a point the
sections of `f_* F` are those of `F` over the empty set, which form a terminal object. This
generalizes Tau Ceti's `TauCeti.Topology.isZero_stalk_pushforward_of_notMem_closure_range` from
sheaves of abelian groups, and the proof follows it.

A morphism `L : M ⟶ F_x` from a finitely presentable object `M` factors through one term of the
filtered colimit that defines the stalk, by Mathlib's
`CategoryTheory.IsFinitelyPresentable.exists_hom_of_isColimit`. So on some open neighbourhood
`U` of `x` inside any given one, `L` is a morphism `M ⟶ F(U)` followed by the germ at `x`. This
is the morphism form of Mathlib's `TopCat.Presheaf.exists_le_germ_eq`, whose last step, the
restriction to `U ⊓ V`, the proof follows.

## Main declarations

* `TopCat.Presheaf.stalkPushforwardIso`: for an inducing map `f`, the isomorphism
  `(f_* F)_{f x} ≅ F_x`.
* `TopCat.Presheaf.germ_stalkPushforwardIso_hom`, `TopCat.Presheaf.germ_stalkPushforwardIso_inv`:
  the isomorphism sends the germ at `f x` of a section of `f_* F` over `U` to the germ at `x` of
  the same section of `F` over `f⁻¹ U`, and back.
* `TopCat.Presheaf.stalkPushforwardIso_hom_naturality`: the isomorphism is natural in `F`; so
  `f_* α` is an isomorphism on stalks at `f x` if and only if `α` is one at `x`
  (`TopCat.Presheaf.isIso_stalkFunctor_map_pushforward_map_iff`).
* `TopCat.Sheaf.pullbackPushforwardUnit`: the unit `F ⟶ f_* f^* F` of the adjunction between
  Mathlib's sheaf pullback and sheaf pushforward, on underlying presheaves, with its naturality
  `TopCat.Sheaf.pullbackPushforwardUnit_naturality`, and its components as those of the unit
  read through `TopCat.Sheaf.pushforwardObjObjIso`
  (`TopCat.Sheaf.pullbackPushforwardAdjunction_unit_app_hom_app_comp_pushforwardObjObjIso_hom`);
  by Tau Ceti's `TopCat.Sheaf.pullback_hom_ext`, morphisms out of `f^* F` are determined by their
  composites with it.
* `TopCat.Sheaf.germ_stalkPullbackIso_hom`, `TopCat.Sheaf.germ_stalkPullbackIso_inv`: Tau Ceti's
  `TopCat.Sheaf.stalkPullbackIso` sends the germ at `f x` of a section of `F` to the germ at `x`
  of its image under the unit, and its inverse sends that germ back.
* `TopCat.Sheaf.exists_map_pullbackPushforwardUnit_app_eq_map`: near each point, a section of
  `f^* F` agrees with the image under the unit of a section of `F`.
* `TopCat.Sheaf.bijective_pullbackPushforwardUnit_app_comp_map`,
  `TopCat.Sheaf.isIso_pullbackPushforwardUnit_app_comp_map`: for an open `O` on which `f` is an
  open embedding and `W = f '' O`, the map `F(W) → (f^* F)(O)` given by the unit and restriction
  is bijective, and an isomorphism; `TopCat.Sheaf.exists_germ_eq_stalkPullbackIso_inv` is its
  local step.
* `TopCat.Sheaf.stalkPullbackIso_inv_naturality`: the inverse of the isomorphism is natural in
  `F`, and `TopCat.Sheaf.stalkPullbackIso_hom_naturality`: the same for the isomorphism. So the
  pullback of a morphism that is an isomorphism on the stalk at `f x` is one on the stalk at `x`
  (`TopCat.Sheaf.isIso_stalkFunctor_map_pullback_map`), and two morphisms with equal pullbacks
  along `f` have equal maps on the stalk at `f x`
  (`TopCat.Sheaf.stalkFunctor_map_eq_of_pullback_map_eq`).
* `TopCat.Sheaf.stalkSpecializes_comp_stalkPullbackIso_inv`: the inverse of the isomorphism
  commutes with the maps `TopCat.Presheaf.stalkSpecializes` along a specialization `x ⤳ x'` and
  its image `f x ⤳ f x'`, and `TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkSpecializes`: the same
  for the isomorphism.
* `TopCat.Sheaf.germ_stalkPullbackIso_hom_stalkFunctor_map_homEquiv_symm` and its form on
  elements `TopCat.Sheaf.germ_stalkPullbackIso_hom_stalkFunctor_map_homEquiv_symm_apply`: for any
  `f`, through `stalkPullbackIso`, the transpose `f^* F ⟶ G` of `g : F ⟶ f_* G` sends the germ at
  `f x` of a section `s` of `F` to the germ at `x` of `g s`; and
  `TopCat.Sheaf.stalkFunctor_map_homEquiv_symm_eq_stalkPushforward`: its stalk map at `x` is that
  of `g` at `f x`, followed by `TopCat.Presheaf.stalkPushforward`.
* `TopCat.Sheaf.isIso_homEquiv_symm_of_isIso_stalkFunctor_map_comp_stalkPushforward`: for any
  `f`, the transpose `f^* F ⟶ G` of `g : F ⟶ f_* G` is an isomorphism when, at every `x`, the
  stalk map of `g` at `f x` followed by `TopCat.Presheaf.stalkPushforward` is one, and
  conversely (`TopCat.Sheaf.isIso_stalkFunctor_map_comp_stalkPushforward_of_isIso_homEquiv_symm`);
  and `TopCat.Sheaf.pullbackIsoOfIsIsoStalkFunctorMapCompStalkPushforward`: the resulting
  isomorphism `f^* F ≅ G`.
* `TopCat.Sheaf.stalkFunctor_map_homEquiv_symm`: for an inducing `f`, the stalk maps of the
  transpose `f^* F ⟶ G` of `g : F ⟶ f_* G` are those of `g`, and
  `TopCat.Sheaf.isIso_homEquiv_symm_of_isIso_stalkFunctor_map`: the transpose is an isomorphism
  when `g` is one on the stalks at the points of the range of `f`, and conversely
  (`TopCat.Sheaf.isIso_stalkFunctor_map_of_isIso_homEquiv_symm`).
* `TopCat.Sheaf.pullbackIsoOfIsIsoStalkFunctorMap`: the resulting isomorphism `f^* F ≅ G`, with
  its germ and stalk lemmas
  `TopCat.Sheaf.germ_stalkPullbackIso_hom_stalkFunctor_map_pullbackIsoOfIsIsoStalkFunctorMap_hom`
  and `TopCat.Sheaf.stalkFunctor_map_pullbackIsoOfIsIsoStalkFunctorMap_hom`.
* `TopCat.Presheaf.stalkIsoOfPushforwardIso`: for an inducing map `f` and an isomorphism
  `α : f_* F ≅ G`, the isomorphism `F_x ≅ G_{f x}`, with its germ lemma
  `TopCat.Presheaf.germ_stalkIsoOfPushforwardIso_hom`, its identity and composition laws, and
  `TopCat.Presheaf.stalkFunctor_map_pushforward_map_comp_iso_hom`, which reads `f_* S ≫ α` on
  stalks for a morphism `S` into `F`; and, for sheaves, its form
  `TopCat.Sheaf.stalkFunctor_map_pushforward_map_comp_iso_hom` and
  `TopCat.Sheaf.stalkIsoOfPushforwardIso_mapIso_eqToIso_trans_hom`, which reads the pushforward
  of an equality `F₁ = F₂` followed by `α` as the identification of the stalks of `F₁` and `F₂`
  followed by the stalk isomorphism of `α`;
  `TopCat.Sheaf.stalkIsoOfPushforwardIso_hom_comp_eqToHom_of_eq`, which compares the stalk
  isomorphisms along two equal maps; and
  `TopCat.Sheaf.stalkIsoOfPushforwardIso_hom_comp_of_eq`, the composition law for a map `k` with
  `f ≫ g = k`, through `TopCat.Sheaf.pushforwardCompIsoOfEq`.
* `TopCat.Sheaf.stalkFunctor_map_pushforwardId_inv_app_comp_stalkPushforward`: the inverse of
  `TopCat.Sheaf.pushforwardId` is the identity on stalks, read through
  `TopCat.Presheaf.stalkPushforward` for `𝟙 Y`; and
  `TopCat.Sheaf.stalkFunctor_map_pushforwardComp_hom_app_hom_comp_stalkPushforward`: on stalks,
  `TopCat.Sheaf.pushforwardComp` followed by the comparison maps of `g` and of `f` is the
  comparison map of `f ≫ g`. With it,
  `TopCat.Sheaf.stalkFunctor_map_pushforward_comp_map_comp_iso_hom` is the form of
  `TopCat.Sheaf.stalkFunctor_map_pushforward_map_comp_iso_hom` for a pushforward along a
  composite `f ≫ g` with `f` inducing.
* `TopCat.Sheaf.stalkIsoOfHomeomorph`: for a homeomorphism `φ : X ≃ₜ Y` and an isomorphism
  `α : φ_* F ≅ G` of sheaves, the pushforward taken along `(TopCat.isoOfHomeo φ).hom`, the
  isomorphism `F_x ≅ G_{φ x}`, the stalk isomorphism of `α` followed by an explicit `eqToIso` from
  the stalk at `(TopCat.isoOfHomeo φ).hom x`, so that its uses need not unfold
  `TopCat.isoOfHomeo`; with its germ lemma `TopCat.Sheaf.germ_stalkIsoOfHomeomorph_hom`, its
  comparison `TopCat.Sheaf.stalkIsoOfHomeomorph_hom_comp_eqToHom` with the stalk isomorphism, its
  forms `TopCat.Sheaf.stalkIsoOfHomeomorph_mapIso_eqToIso_trans_hom` and
  `TopCat.Sheaf.stalkIsoOfHomeomorph_trans_eqToIso_hom` for `α` composed with an `eqToIso`, and
  `TopCat.Sheaf.stalkFunctor_map_pushforward_map_comp_iso_hom_of_homeomorph`, which reads
  `φ_* S ≫ α` on stalks.
* `TopCat.Sheaf.pushforwardCompIsoOfEq_inv_app_hom_app_germ`: for `f ≫ g = k`, the inverse of
  `TopCat.Sheaf.pushforwardCompIsoOfEq` keeps the germs of sections.
* `TopCat.Presheaf.isIso_stalkFunctor_map_of_forall_exists_isIso_app`: a morphism of presheaves
  whose components are isomorphisms on arbitrarily small open neighbourhoods of `x` induces an
  isomorphism on the stalks at `x`.
* `TopCat.Presheaf.exists_le_comp_germ_eq`: a morphism from a finitely presentable object into
  the stalk at `x` is, near `x`, a morphism into the sections followed by the germ.
* `TopCat.Sheaf.hom_ext_of_stalkFunctor_map`: for sheaves in a concrete category whose
  forgetful functor preserves limits and filtered colimits and reflects isomorphisms, two
  morphisms that agree on every stalk are equal, and
  `TopCat.Sheaf.hom_ext_pushforward_of_stalkFunctor_map`: two morphisms into a pushforward are
  equal if they agree on the stalks at the points of the range of the map,
  `TopCat.Sheaf.hom_ext_pushforward_of_pullback_map`: or if their pullbacks along a map whose
  range contains that range are equal, and
  `TopCat.Sheaf.comp_eq_zero_of_isZero_stalk`: a composite `f ≫ g` is zero when at every point
  the stalk of the source of `f` or of the target of `g` is zero.
* `TopCat.Sheaf.jointlyFaithful_pullback`, `TopCat.Sheaf.jointlyReflectIsomorphisms_pullback`:
  the pullbacks along a family of continuous maps whose ranges cover the space are jointly
  faithful and jointly reflect isomorphisms.
* `TopCat.Sheaf.stalkFunctor_map_comp_hom_apply`: for sheaves in a concrete category, the stalk
  map of a composite `a ≫ b` is that of `a` followed by that of `b`, on elements.
* `TopCat.Sheaf.germ_pushforwardObjObjIso_hom_apply`: for sheaves in a concrete category, the
  germ of a section of `F` over `f⁻¹ W` that comes from a section of `f_* F` over `W` is the
  image under `TopCat.Presheaf.stalkPushforward` of the germ of the latter.
* `TopCat.Sheaf.isZero_stalk_pushforward_of_notMem_closure_range`: the stalk of `f_* F` at a
  point outside the closure of the range of `f` is zero, and
  `TopCat.Sheaf.isZero_stalk_pushforward_of_isClosed_range`: the same at a point outside the range
  of `f` when that range is closed.
* `TopCat.Sheaf.isZero_stalk_pushforward_subtypeVal_of_isClosed`: the same for the inclusion of a
  closed set, at a point outside it.
* `TopCat.Sheaf.isZero_stalk_pushforward_of_isClosedMap`: for a sheaf with values in a concrete
  category with zero morphisms, such as modules, and a closed map `f`, the stalk of `f_* F` at `y`
  is zero when the stalks of `F` at all points of `f⁻¹ y` are.
-/

public section

universe v u

open CategoryTheory Topology TopologicalSpace

open scoped AlgebraicGeometry

namespace TopCat.Presheaf

variable {C : Type u} [Category.{v} C] [Limits.HasColimits.{v} C] {X Y : TopCat.{v}}

/-- For an equality `F = G` of presheaves, taking the germ at `x` commutes with the casts that it
gives between the sections over `U` and between the stalks at `x`. -/
@[reassoc]
theorem germ_eqToHom_stalk {F G : X.Presheaf C} (h : F = G) (U : Opens X) (x : X) (hx : x ∈ U) :
    F.germ U x hx ≫ eqToHom (congrArg (fun P ↦ P.stalk x) h) =
      eqToHom (congrArg (fun P ↦ P.obj (Opposite.op U)) h) ≫ G.germ U x hx := by
  subst h
  simp

/-- For an equality `e : x = y` of points, the identification `eqToHom` of the stalks of `F` at `x`
and at `y` that `e` gives sends the germ at `x` of a section over `U` to its germ at `y`. -/
@[reassoc, elementwise]
theorem germ_comp_eqToHom_stalk (F : X.Presheaf C) {x y : X} (e : x = y) (U : Opens X)
    (hx : x ∈ U) : F.germ U x hx ≫ eqToHom (congrArg F.stalk e) = F.germ U y (e ▸ hx) := by
  subst e
  simp

/-- For an equality `e : x = y` of points, the identification `eqToHom` of the stalks of `F` at `x`
and at `y` that `e` gives is the map `TopCat.Presheaf.stalkSpecializes` along the specialization
`y ⤳ x` that `e` gives. -/
theorem eqToHom_congrArg_stalk (F : X.Presheaf C) {x y : X} (e : x = y) :
    eqToHom (congrArg F.stalk e) = F.stalkSpecializes (specializes_of_eq e.symm) := by
  subst e
  simp

/-- For an inducing map `f : X ⟶ Y`, a presheaf `F` on `X` and a point `x` of `X`, the stalk of
the pushforward `f_* F` at `f x` is isomorphic to the stalk of `F` at `x`, by Mathlib's comparison
map `TopCat.Presheaf.stalkPushforward`.

This generalizes Tau Ceti's `TauCeti.Topology.pushforwardStalkIso` from sheaves of
abelian groups to presheaves with values in any category with colimits. -/
noncomputable def stalkPushforwardIso {f : X ⟶ Y} (hf : IsInducing f) (F : X.Presheaf C)
    (x : X) : (f _* F).stalk (f x) ≅ F.stalk x :=
  @asIso _ _ _ _ (F.stalkPushforward C f x)
    (stalkPushforward.stalkPushforward_iso_of_isInducing C hf F x)

/-- The forward map of `stalkPushforwardIso` is Mathlib's comparison map
`TopCat.Presheaf.stalkPushforward`. -/
theorem stalkPushforwardIso_hom {f : X ⟶ Y} (hf : IsInducing f) (F : X.Presheaf C) (x : X) :
    (stalkPushforwardIso hf F x).hom = F.stalkPushforward C f x :=
  (rfl)

/-- `stalkPushforwardIso` sends the germ at `f x` of a section of `f_* F` over an open set `U`
of `Y` to the germ at `x` of the same section of `F` over `f⁻¹ U`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem germ_stalkPushforwardIso_hom {f : X ⟶ Y} (hf : IsInducing f) (F : X.Presheaf C)
    (U : Opens Y) (x : X) (hx : f x ∈ U) :
    (f _* F).germ U (f x) hx ≫ (stalkPushforwardIso hf F x).hom =
      F.germ ((Opens.map f).obj U) x hx := by
  rw [stalkPushforwardIso_hom, stalkPushforward_germ]

/-- The inverse of `stalkPushforwardIso` sends the germ at `x` of a section of `F` over `f⁻¹ U`
to the germ at `f x` of the same section of `f_* F` over `U`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem germ_stalkPushforwardIso_inv {f : X ⟶ Y} (hf : IsInducing f) (F : X.Presheaf C)
    (U : Opens Y) (x : X) (hx : f x ∈ U) :
    F.germ ((Opens.map f).obj U) x hx ≫ (stalkPushforwardIso hf F x).inv =
      (f _* F).germ U (f x) hx := by
  rw [Iso.comp_inv_eq, germ_stalkPushforwardIso_hom]

/-- `stalkPushforwardIso` is natural in the presheaf: for a morphism `α : F ⟶ G` of presheaves on
`X`, it intertwines the map on stalks at `f x` induced by `f_* α` with the map on stalks at `x`
induced by `α`. -/
@[reassoc]
theorem stalkPushforwardIso_hom_naturality {f : X ⟶ Y} (hf : IsInducing f) {F G : X.Presheaf C}
    (α : F ⟶ G) (x : X) :
    (stalkFunctor C (f x)).map ((pushforward C f).map α) ≫ (stalkPushforwardIso hf G x).hom =
      (stalkPushforwardIso hf F x).hom ≫ (stalkFunctor C x).map α := by
  rw [stalkPushforwardIso_hom, stalkPushforwardIso_hom, stalkPushforward_naturality]

/-- For an inducing map `f : X ⟶ Y`, a morphism `α : F ⟶ G` of presheaves on `X` and a point `x`
of `X`, the pushforward `f_* α` is an isomorphism on stalks at `f x` if and only if `α` is one
on stalks at `x`. -/
theorem isIso_stalkFunctor_map_pushforward_map_iff {f : X ⟶ Y} (hf : IsInducing f)
    {F G : X.Presheaf C} (α : F ⟶ G) (x : X) :
    IsIso ((stalkFunctor C (f x)).map ((pushforward C f).map α)) ↔
      IsIso ((stalkFunctor C x).map α) := by
  rw [← isIso_comp_right_iff _ (stalkPushforwardIso hf G x).hom,
    stalkPushforwardIso_hom_naturality, isIso_comp_left_iff]

/-- For an inducing map `f : X ⟶ Y`, presheaves `F` on `X` and `G` on `Y`, an isomorphism
`α : f_* F ≅ G` and a point `x` of `X`, the stalk of `F` at `x` is isomorphic to the stalk of `G`
at `f x`: the inverse of `stalkPushforwardIso` followed by the stalk map of `α` at `f x`.

Its inverse is Mathlib's `AlgebraicGeometry.PresheafedSpace.Hom.stalkMap` for the morphism of
presheafed spaces given by `f` and `α.inv`. -/
noncomputable def stalkIsoOfPushforwardIso {f : X ⟶ Y} (hf : IsInducing f) {F : X.Presheaf C}
    {G : Y.Presheaf C} (α : f _* F ≅ G) (x : X) : F.stalk x ≅ G.stalk (f x) :=
  (stalkPushforwardIso hf F x).symm ≪≫ (stalkFunctor C (f x)).mapIso α

theorem stalkIsoOfPushforwardIso_def {f : X ⟶ Y} (hf : IsInducing f) {F : X.Presheaf C}
    {G : Y.Presheaf C} (α : f _* F ≅ G) (x : X) :
    stalkIsoOfPushforwardIso hf α x =
      (stalkPushforwardIso hf F x).symm ≪≫ (stalkFunctor C (f x)).mapIso α :=
  (rfl)

/-- For an inducing map `f : X ⟶ Y`, an isomorphism `α : f_* F ≅ G'` and a morphism of presheaves
`S : G ⟶ F` on `X`, the stalk map at `f x` of `f_* S` followed by `α` is the comparison map
`stalkPushforward` from the stalk of `f_* G` at `f x` to that of `G` at `x`, followed by the
stalk map of `S` at `x` and `stalkIsoOfPushforwardIso` at `x`. -/
@[reassoc]
theorem stalkFunctor_map_pushforward_map_comp_iso_hom {f : X ⟶ Y} (hf : IsInducing f)
    {F G : X.Presheaf C} {G' : Y.Presheaf C} (α : f _* F ≅ G') (S : G ⟶ F) (x : X) :
    (stalkFunctor C (f x)).map ((pushforward C f).map S ≫ α.hom) =
      G.stalkPushforward C f x ≫ (stalkFunctor C x).map S ≫
        (stalkIsoOfPushforwardIso hf α x).hom := by
  rw [Functor.map_comp, ← stalkPushforward_naturality_assoc, stalkIsoOfPushforwardIso_def,
    Iso.trans_hom, Iso.symm_hom, ← stalkPushforwardIso_hom hf, Iso.hom_inv_id_assoc,
    Functor.mapIso_hom]

/-- `stalkIsoOfPushforwardIso` sends the germ at `x` of a section of `F` over the preimage `f⁻¹ V`
of an open set `V` of `Y` to the germ at `f x` of its image under `α` over `V`. Since `f` is
inducing, every open set of `X` is such a preimage, so this determines the map. -/
@[reassoc (attr := simp)]
theorem germ_stalkIsoOfPushforwardIso_hom {f : X ⟶ Y} (hf : IsInducing f) {F : X.Presheaf C}
    {G : Y.Presheaf C} (α : f _* F ≅ G) (V : Opens Y) (x : X) (hx : f x ∈ V) :
    F.germ ((Opens.map f).obj V) x hx ≫ (stalkIsoOfPushforwardIso hf α x).hom =
      α.hom.app (Opposite.op V) ≫ G.germ V (f x) hx := by
  rw [stalkIsoOfPushforwardIso_def, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    germ_stalkPushforwardIso_inv_assoc, stalkFunctor_map_germ]

/-- Two morphisms out of the stalk of `F` at `x` agree once they agree on the germs over the
preimages under an inducing map `f` of the open neighbourhoods of `f x`. -/
theorem stalk_hom_ext_of_isInducing {f : X ⟶ Y} (hf : IsInducing f) (F : X.Presheaf C) {x : X}
    {W : C} {φ ψ : F.stalk x ⟶ W}
    (h : ∀ (V : Opens Y) (hx : f x ∈ V),
      F.germ ((Opens.map f).obj V) x hx ≫ φ = F.germ ((Opens.map f).obj V) x hx ≫ ψ) :
    φ = ψ := by
  refine stalk_hom_ext _ fun U hx ↦ ?_
  obtain ⟨V, hV, hVU⟩ := hf.isOpen_iff.1 U.isOpen
  obtain rfl : (Opens.map f).obj ⟨V, hV⟩ = U := Opens.ext hVU
  exact h ⟨V, hV⟩ hx

/-- **`stalkIsoOfPushforwardIso` respects the identity.** For an isomorphism `α : 𝟙 _* F ≅ F`
whose forward map is the identity, the stalk isomorphism at `x` is the identity. -/
theorem stalkIsoOfPushforwardIso_hom_id (hid : IsInducing (𝟙 X)) (F : X.Presheaf C)
    (α : (𝟙 X) _* F ≅ F) (hα : α.hom = 𝟙 F) (x : X) :
    (stalkIsoOfPushforwardIso hid α x).hom = 𝟙 _ := by
  refine stalk_hom_ext_of_isInducing hid F fun V hx ↦ ?_
  refine (germ_stalkIsoOfPushforwardIso_hom hid α V x hx).trans ?_
  rw [hα]
  -- `exact`: the sections of `𝟙 _* F` over `V` are those of `F` over `V`, and the germ at
  -- `(𝟙 X) x` is the germ at `x`, only by unfolding
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- **`stalkIsoOfPushforwardIso` respects composition.** For inducing maps `f : X ⟶ Y` and
`g : Y ⟶ Z`, isomorphisms `α : f_* F ≅ G`, `β : g_* G ≅ H` and `γ : (f ≫ g)_* F ≅ H` with
`γ = g_* α ≫ β`, the stalk isomorphism of `γ` at `x` is that of `α` at `x` followed by that of `β`
at `f x`. -/
@[reassoc]
theorem stalkIsoOfPushforwardIso_hom_comp {Z : TopCat.{v}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsInducing f) (hg : IsInducing g) (hfg : IsInducing (f ≫ g)) {F : X.Presheaf C}
    {G : Y.Presheaf C} {H : Z.Presheaf C} (α : f _* F ≅ G) (β : g _* G ≅ H) (γ : (f ≫ g) _* F ≅ H)
    (hγ : γ.hom = (pushforward C g).map α.hom ≫ β.hom) (x : X) :
    (stalkIsoOfPushforwardIso hfg γ x).hom =
      (stalkIsoOfPushforwardIso hf α x).hom ≫ (stalkIsoOfPushforwardIso hg β (f x)).hom := by
  refine stalk_hom_ext_of_isInducing hfg F fun W hx ↦ ?_
  have hx' : g (f x) ∈ W := hx
  rw [germ_stalkIsoOfPushforwardIso_hom hfg γ W x hx', hγ, NatTrans.comp_app]
  -- `exact`: the preimage of `W` under `f ≫ g` is its preimage under `g` and then under `f`,
  -- and the component of `g_* α` at `W` is that of `α` at `g⁻¹ W`, both only by unfolding
  exact (Category.assoc _ _ _).trans ((whisker_eq _
    (germ_stalkIsoOfPushforwardIso_hom hg β W (f x) hx').symm).trans
      (germ_stalkIsoOfPushforwardIso_hom_assoc hf α ((Opens.map g).obj W) x hx' _).symm)

/-- A morphism of presheaves `α : F ⟶ G` induces an isomorphism on the stalks at `x` as soon as
every open neighbourhood of `x` contains an open neighbourhood `V` of `x` on which the component
`α_V` is an isomorphism. -/
theorem isIso_stalkFunctor_map_of_forall_exists_isIso_app {F G : X.Presheaf C} (α : F ⟶ G)
    {x : X} (h : ∀ W : Opens X, x ∈ W → ∃ V ≤ W, x ∈ V ∧ IsIso (α.app (Opposite.op V))) :
    IsIso ((stalkFunctor C x).map α) := by
  let P : ObjectProperty (OpenNhds x)ᵒᵖ := fun V ↦ IsIso (α.app (Opposite.op V.unop.val))
  have : P.ι.Final := by
    rw [ObjectProperty.final_ι_iff_of_isFilteredOrEmpty]
    intro W
    obtain ⟨V, hVW, hxV, hV⟩ := h W.unop.val W.unop.property
    exact ⟨Opposite.op ⟨V, hxV⟩, hV, ⟨(homOfLE hVW).op⟩⟩
  have : IsIso (Functor.whiskerLeft P.ι (Functor.whiskerLeft (OpenNhds.inclusion x).op α)) :=
    have (V : P.FullSubcategory) : IsIso ((Functor.whiskerLeft P.ι
        (Functor.whiskerLeft (OpenNhds.inclusion x).op α)).app V) := V.property
    NatIso.isIso_of_isIso_app _
  rw [stalkFunctor, Functor.comp_map, Functor.whiskeringLeft_obj_map, Limits.colim_map]
  exact Functor.Final.isIso_colimMap P.ι _

/-- A morphism `L : M ⟶ F_x` from a finitely presentable object into the stalk of a presheaf is,
on some open neighbourhood `U ≤ V` of `x`, a morphism `t : M ⟶ F(U)` followed by the germ at `x`,
for every open neighbourhood `V` of `x`. -/
theorem exists_le_comp_germ_eq (F : X.Presheaf C) {x : X} {M : C}
    [IsFinitelyPresentable.{v} M] (L : M ⟶ F.stalk x) {V : Opens X} (hxV : x ∈ V) :
    ∃ U ≤ V, ∃ (hxU : x ∈ U) (t : M ⟶ F.obj (Opposite.op U)), t ≫ F.germ U x hxU = L := by
  obtain ⟨⟨W, hxW⟩, t, ht⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (Limits.colimit.isColimit ((OpenNhds.inclusion x).op ⋙ F)) L
  -- `t` lands in the term of the diagram at `W`, which is `F(W)`, and the colimit injection at
  -- `W` is `F.germ W x hxW`, by the definition of `TopCat.Presheaf.germ`
  exact ⟨W ⊓ V, inf_le_right, ⟨hxW, hxV⟩, t ≫ F.map (homOfLE inf_le_left).op,
    (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (F.germ_res _ x _)).trans ht)⟩

end TopCat.Presheaf

namespace TopCat.Sheaf

section StalkIsoOfPushforwardIso

variable {C : Type u} [Category.{v} C] [Limits.HasColimits.{v} C] {X Y Z : TopCat.{v}}

/-- For an inducing map `f : X ⟶ Y`, an equality `F₁ = F₂` of sheaves on `X` and an isomorphism
`α : f_* F₂ ≅ G`, the stalk isomorphism at `x` of the pushforward of that equality followed by
`α` is the identification of the stalks of `F₁` and `F₂` at `x` followed by the stalk isomorphism
of `α` at `x`. -/
theorem stalkIsoOfPushforwardIso_mapIso_eqToIso_trans_hom {f : X ⟶ Y} (hf : IsInducing f)
    {F₁ F₂ : Sheaf C X} (h : F₁ = F₂) {G : Sheaf C Y} (α : (pushforward C f).obj F₂ ≅ G)
    (x : X) :
    (Presheaf.stalkIsoOfPushforwardIso hf
        ((forget C Y).mapIso ((pushforward C f).mapIso (eqToIso h) ≪≫ α)) x).hom =
      eqToHom (congrArg (fun F : Sheaf C X ↦ F.presheaf.stalk x) h) ≫
        (Presheaf.stalkIsoOfPushforwardIso hf ((forget C Y).mapIso α) x).hom := by
  subst h
  simp

/-- For an inducing map `f : X ⟶ Y`, an isomorphism `α : f_* F ≅ G₁` and an equality `G₁ = G₂` of
sheaves on `Y`, the stalk isomorphism at `x` of `α` followed by that equality is the stalk
isomorphism of `α` at `x` followed by the identification of the stalks of `G₁` and `G₂` at
`f x`. -/
theorem stalkIsoOfPushforwardIso_mapIso_trans_eqToIso_hom {f : X ⟶ Y} (hf : IsInducing f)
    {F : Sheaf C X} {G₁ G₂ : Sheaf C Y} (α : (pushforward C f).obj F ≅ G₁) (h : G₁ = G₂)
    (x : X) :
    (Presheaf.stalkIsoOfPushforwardIso hf ((forget C Y).mapIso (α ≪≫ eqToIso h)) x).hom =
      (Presheaf.stalkIsoOfPushforwardIso hf ((forget C Y).mapIso α) x).hom ≫
        eqToHom (congrArg (fun G : Sheaf C Y ↦ G.presheaf.stalk (f x)) h) := by
  subst h
  rw [eqToIso_refl, Iso.trans_refl]
  -- `exact`: `eqToHom` of `rfl` is the identity only by unfolding, since `rw [eqToHom_refl]`
  -- cannot abstract the stalk over the sheaf
  exact (Category.comp_id _).symm

/-- For equal inducing maps `f = g`, isomorphisms `α : f_* F ≅ G` and `β : g_* F ≅ G`, with `α`
the identification `pushforwardEq` of `f_* F` with `g_* F` followed by `β`, the stalk
isomorphism of `α` at `x`, followed by the identification of the stalks of `G` at the equal
points `f x` and `g x`, is the stalk isomorphism of `β` at `x`. -/
theorem stalkIsoOfPushforwardIso_hom_comp_eqToHom_of_eq {f g : X ⟶ Y} (hf : IsInducing f)
    (hg : IsInducing g) (h : f = g) {F : Sheaf C X} {G : Sheaf C Y}
    (α : (pushforward C f).obj F ≅ G) (β : (pushforward C g).obj F ≅ G)
    (hαβ : α.hom = (pushforwardEq C h).hom.app F ≫ β.hom) (x : X) :
    (Presheaf.stalkIsoOfPushforwardIso hf ((forget C Y).mapIso α) x).hom ≫
        eqToHom (congrArg G.presheaf.stalk (by rw [h])) =
      (Presheaf.stalkIsoOfPushforwardIso hg ((forget C Y).mapIso β) x).hom := by
  subst h
  rw [pushforwardEq_hom_app, eqToHom_refl, Category.id_comp] at hαβ
  obtain rfl : α = β := Iso.ext hαβ
  -- `exact`: `eqToHom` of `rfl` is the identity only by unfolding, since `rw [eqToHom_refl]`
  -- cannot abstract the stalk over the point
  exact Category.comp_id _

/-- For inducing maps `f : X ⟶ Y`, `g : Y ⟶ Z` and `k : X ⟶ Z` with `f ≫ g = k`, and
isomorphisms `α : f_* F ≅ G`, `β : g_* G ≅ H` and `γ : k_* F ≅ H` with `γ` the identification
`pushforwardCompIsoOfEq` of `k_* F` with `g_* f_* F`, followed by `g_* α` and `β`, the stalk
isomorphism of `γ` at `x` is that of `α` at `x` followed by that of `β` at `f x` and the
identification of the stalks of `H` at the equal points `g (f x)` and `k x`. This is
`TopCat.Presheaf.stalkIsoOfPushforwardIso_hom_comp` for sheaves, with `k` in place of `f ≫ g`. -/
theorem stalkIsoOfPushforwardIso_hom_comp_of_eq {Z : TopCat.{v}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {k : X ⟶ Z} (hf : IsInducing f) (hg : IsInducing g) (hk : IsInducing k) (h : f ≫ g = k)
    {F : Sheaf C X} {G : Sheaf C Y} {H : Sheaf C Z} (α : (pushforward C f).obj F ≅ G)
    (β : (pushforward C g).obj G ≅ H) (γ : (pushforward C k).obj F ≅ H)
    (hγ : γ.hom = (pushforwardCompIsoOfEq C h).inv.app F ≫ (pushforward C g).map α.hom ≫ β.hom)
    (x : X) :
    (Presheaf.stalkIsoOfPushforwardIso hk ((forget C Z).mapIso γ) x).hom =
      (Presheaf.stalkIsoOfPushforwardIso hf ((forget C Y).mapIso α) x).hom ≫
        (Presheaf.stalkIsoOfPushforwardIso hg ((forget C Z).mapIso β) (f x)).hom ≫
          eqToHom (congrArg H.presheaf.stalk (by rw [← h, ConcreteCategory.comp_apply])) := by
  subst h
  rw [pushforwardCompIsoOfEq_def, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    pushforwardEq_inv_app, eqToHom_refl, Category.id_comp] at hγ
  refine (Presheaf.stalkIsoOfPushforwardIso_hom_comp hf hg hk ((forget C Y).mapIso α)
    ((forget C Z).mapIso β) _ ?_ x).trans ?_
  · rw [Functor.mapIso_hom, hγ, Functor.map_comp]
    -- `exact`: the presheaf of `(f ≫ g)_* F` is that of `g_* (f_* F)`, and the presheaf of the
    -- sheaf pushforward of a morphism is the presheaf pushforward of its presheaf, both only by
    -- unfolding
    exact (eq_whisker (pushforwardComp_hom_app_hom_eq_id f g F) _).trans
      ((Category.id_comp _).trans ((forget C Z).map_comp _ _))
  · -- `exact`: `eqToHom` of `rfl` is the identity only by unfolding, since `rw [eqToHom_refl]`
    -- cannot abstract the stalk over the point
    exact (whisker_eq _ (Category.comp_id _)).symm

/-- On germs, the inverse of the identification `pushforwardCompIsoOfEq C h : g_* ∘ f_* ≅ k_*`
at a sheaf `F` does nothing: for `h : f ≫ g = k` and a point `x` with `k x ∈ W`, a section of
`k_* F` over `W`, sent to `g_* f_* F` and read as a section of `F` over `f⁻¹ (g⁻¹ W)`, has the
same germ at `x` as the section of `F` over `k⁻¹ W` that it is. -/
@[reassoc]
theorem pushforwardCompIsoOfEq_inv_app_hom_app_germ {Z : TopCat.{v}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {k : X ⟶ Z} (h : f ≫ g = k) (F : X.Sheaf C) (W : Opens Z) (x : X) (hx : k x ∈ W) :
    ((pushforwardCompIsoOfEq C h).inv.app F).hom.app (Opposite.op W) ≫
        (pushforwardObjObjIso g _ W).hom ≫ (pushforwardObjObjIso f F _).hom ≫
        F.presheaf.germ ((Opens.map f).obj ((Opens.map g).obj W)) x
          (by rw [← h] at hx; exact hx) =
      (pushforwardObjObjIso k F W).hom ≫ F.presheaf.germ ((Opens.map k).obj W) x hx := by
  rw [pushforwardCompIsoOfEq_inv_app_hom_app_comp_pushforwardObjObjIso_hom_assoc]
  exact whisker_eq _ (Presheaf.germ_res' _ _ _ _)

/-- The form for sheaves of `TopCat.Presheaf.stalkFunctor_map_pushforward_map_comp_iso_hom`: for
an inducing map `f : X ⟶ Y`, an isomorphism `α : f_* F ≅ G'` and a morphism of sheaves
`S : G ⟶ F` on `X`, the stalk map at `f x` of `f_* S` followed by `α` is the comparison map
`stalkPushforward` from the stalk of `f_* G` at `f x` to that of `G` at `x`, followed by the
stalk map of `S` at `x` and `stalkIsoOfPushforwardIso` of `α` at `x`. -/
theorem stalkFunctor_map_pushforward_map_comp_iso_hom {f : X ⟶ Y} (hf : IsInducing f)
    {F G : Sheaf C X} {G' : Sheaf C Y} (α : (pushforward C f).obj F ≅ G') (S : G ⟶ F) (x : X) :
    (Presheaf.stalkFunctor C (f x)).map ((pushforward C f).map S ≫ α.hom).hom =
      G.presheaf.stalkPushforward C f x ≫ (Presheaf.stalkFunctor C x).map S.hom ≫
        (Presheaf.stalkIsoOfPushforwardIso hf ((forget C Y).mapIso α) x).hom := by
  rw [ObjectProperty.FullSubcategory.comp_hom, pushforward_map]
  -- `exact`: the forgetful functor `TopCat.Sheaf.forget` sends a morphism of sheaves to its
  -- morphism of presheaves only by unfolding
  exact Presheaf.stalkFunctor_map_pushforward_map_comp_iso_hom hf ((forget C Y).mapIso α) S.hom x

/-- `TopCat.Sheaf.stalkFunctor_map_pushforward_map_comp_iso_hom` followed by a further morphism
`h`. -/
-- Written out, not generated by `@[reassoc]`: the middle objects of the composites are spelled
-- differently as the target of one morphism and the source of the next, so the generated form
-- keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem stalkFunctor_map_pushforward_map_comp_iso_hom_assoc {f : X ⟶ Y} (hf : IsInducing f)
    {F G : Sheaf C X} {G' : Sheaf C Y} (α : (pushforward C f).obj F ≅ G') (S : G ⟶ F) (x : X)
    {W : C} (h : G'.presheaf.stalk (f x) ⟶ W) :
    (Presheaf.stalkFunctor C (f x)).map ((pushforward C f).map S ≫ α.hom).hom ≫ h =
      G.presheaf.stalkPushforward C f x ≫ (Presheaf.stalkFunctor C x).map S.hom ≫
        (Presheaf.stalkIsoOfPushforwardIso hf ((forget C Y).mapIso α) x).hom ≫ h :=
  (eq_whisker (stalkFunctor_map_pushforward_map_comp_iso_hom hf α S x) h).trans <|
    (Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))

/-- On stalks, the inverse `F ≅ (𝟙 Y)_* F` of `TopCat.Sheaf.pushforwardId` at `F` is the identity:
followed by the comparison map `TopCat.Presheaf.stalkPushforward` for `𝟙 Y` from the stalk of
`(𝟙 Y)_* F` at `y` to that of `F`, its map on stalks at `y` is the identity. The proof reads the
comparison map through Mathlib's `TopCat.Presheaf.stalkPushforward.id`. -/
theorem stalkFunctor_map_pushforwardId_inv_app_comp_stalkPushforward (F : Y.Sheaf C) (y : Y) :
    (Presheaf.stalkFunctor C y).map ((pushforwardId C).inv.app F).hom ≫
        F.presheaf.stalkPushforward C (𝟙 Y) y = 𝟙 _ := by
  rw [Presheaf.stalkPushforward.id]
  refine ((Presheaf.stalkFunctor C y).map_comp _ _).symm.trans
    ((congrArg (Presheaf.stalkFunctor C y).map ?_).trans ((Presheaf.stalkFunctor C y).map_id _))
  ext U
  -- the sheaf `(𝟙 Y)_* F` and the presheaf pushforward of `F` along `𝟙 Y` agree only by
  -- unfolding, so the components are taken by `refine` rather than `rw`
  refine (NatTrans.comp_app _ _ U).trans ?_
  refine (congrArg (_ ≫ ·) (Presheaf.Pushforward.id_hom_app F.presheaf U)).trans ?_
  refine (Category.comp_id _).trans ((Category.comp_id _).symm.trans ?_)
  refine (congrArg (_ ≫ ·) (pushforwardObjObjIso_hom_def (𝟙 Y) F U.unop).symm).trans ?_
  refine (pushforwardId_inv_app_hom_app_comp_pushforwardObjObjIso_hom F U.unop).trans ?_
  exact (congrArg F.obj.map (eqToHom_refl _ rfl)).trans (F.obj.map_id _)

/-- `TopCat.Sheaf.stalkFunctor_map_pushforwardId_inv_app_comp_stalkPushforward` followed by a
further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite is spelled
-- differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `(_ ≫ _) ≫ h`.
theorem stalkFunctor_map_pushforwardId_inv_app_comp_stalkPushforward_assoc (F : Y.Sheaf C)
    (y : Y) {W : C} (h : F.presheaf.stalk y ⟶ W) :
    (Presheaf.stalkFunctor C y).map ((pushforwardId C).inv.app F).hom ≫
        F.presheaf.stalkPushforward C (𝟙 Y) y ≫ h = h :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (stalkFunctor_map_pushforwardId_inv_app_comp_stalkPushforward F y) h).trans
      (Category.id_comp h)

/-- The identification `pushforwardComp C f g : (f ≫ g)_* ≅ g_* ∘ f_*` on stalks: its map on the
stalks at `g (f x)`, followed by the comparison maps `TopCat.Presheaf.stalkPushforward` of `g` at
`f x` and of `f` at `x`, is the comparison map of `f ≫ g` at `x`. The proof reads the comparison
map through Mathlib's `TopCat.Presheaf.stalkPushforward.comp`. -/
theorem stalkFunctor_map_pushforwardComp_hom_app_hom_comp_stalkPushforward (f : X ⟶ Y)
    (g : Y ⟶ Z) (F : X.Sheaf C) (x : X) :
    (Presheaf.stalkFunctor C (g (f x))).map ((pushforwardComp C f g).hom.app F).hom ≫
        ((pushforward C f).obj F).presheaf.stalkPushforward C g (f x) ≫
        F.presheaf.stalkPushforward C f x =
      F.presheaf.stalkPushforward C (f ≫ g) x := by
  rw [Presheaf.stalkPushforward.comp, pushforwardComp_hom_app_hom_eq_id]
  -- a term, not `rw`: the identity is of a presheaf equal to its target only by unfolding
  -- `TopCat.Sheaf.pushforward`
  exact eq_whisker ((Presheaf.stalkFunctor C _).map_id _) _ |>.trans (Category.id_comp _)

/-- `TopCat.Sheaf.stalkFunctor_map_pushforwardComp_hom_app_hom_comp_stalkPushforward` followed by a
further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite is spelled
-- differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `(_ ≫ _) ≫ h`.
theorem stalkFunctor_map_pushforwardComp_hom_app_hom_comp_stalkPushforward_assoc (f : X ⟶ Y)
    (g : Y ⟶ Z) (F : X.Sheaf C) (x : X) {W : C} (h : F.presheaf.stalk x ⟶ W) :
    (Presheaf.stalkFunctor C (g (f x))).map ((pushforwardComp C f g).hom.app F).hom ≫
        ((pushforward C f).obj F).presheaf.stalkPushforward C g (f x) ≫
        F.presheaf.stalkPushforward C f x ≫ h =
      F.presheaf.stalkPushforward C (f ≫ g) x ≫ h :=
  (whisker_eq _ (Category.assoc _ _ _).symm).trans <| (Category.assoc _ _ _).symm.trans <|
    eq_whisker (stalkFunctor_map_pushforwardComp_hom_app_hom_comp_stalkPushforward f g F x) h

/-- The form of `TopCat.Sheaf.stalkFunctor_map_pushforward_map_comp_iso_hom` for a pushforward
along a composite `f ≫ g`, with `f : X ⟶ Y` inducing. For an isomorphism `α : f_* F ≅ G'` and a
morphism of sheaves `S : G ⟶ F` on `X`, the stalk map at `g (f x)` of `(f ≫ g)_* S`, followed by
the identification `pushforwardComp C f g : (f ≫ g)_* ≅ g_* ∘ f_*` at `F` and by `g_* α`, then by
the comparison map `TopCat.Presheaf.stalkPushforward` of `g` at `f x`, is the comparison map of
`f ≫ g` at `x`, followed by the stalk map of `S` at `x` and the stalk isomorphism
`TopCat.Presheaf.stalkIsoOfPushforwardIso` of `α` at `x`. -/
theorem stalkFunctor_map_pushforward_comp_map_comp_iso_hom {f : X ⟶ Y}
    (hf : Topology.IsInducing f) (g : Y ⟶ Z) {F G : X.Sheaf C} {G' : Y.Sheaf C}
    (α : (pushforward C f).obj F ≅ G') (S : G ⟶ F) (x : X) :
    (Presheaf.stalkFunctor C (g (f x))).map ((pushforward C (f ≫ g)).map S ≫
          (pushforwardComp C f g).hom.app F ≫ (pushforward C g).map α.hom).hom ≫
        G'.presheaf.stalkPushforward C g (f x) =
      G.presheaf.stalkPushforward C (f ≫ g) x ≫ (Presheaf.stalkFunctor C x).map S.hom ≫
        (Presheaf.stalkIsoOfPushforwardIso hf ((forget C Y).mapIso α) x).hom := by
  rw [pushforwardComp_hom_naturality_assoc, ← Functor.map_comp,
    ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp]
  refine (Category.assoc _ _ _).trans ?_
  rw [pushforward_map]
  refine (whisker_eq _ (Presheaf.stalkPushforward_naturality g _ (f x))).trans ?_
  refine (whisker_eq _ (whisker_eq _
    (stalkFunctor_map_pushforward_map_comp_iso_hom hf α S x))).trans ?_
  exact stalkFunctor_map_pushforwardComp_hom_app_hom_comp_stalkPushforward_assoc f g G x _

/-- For a homeomorphism `φ : X ≃ₜ Y`, sheaves `F` on `X` and `G` on `Y`, an isomorphism
`α : φ_* F ≅ G`, with the pushforward taken along `(TopCat.isoOfHomeo φ).hom`, and a point `x` of
`X`, the stalk of `F` at `x` is isomorphic to the stalk of `G` at `φ x`: this is
`TopCat.Presheaf.stalkIsoOfPushforwardIso` along `(TopCat.isoOfHomeo φ).hom`, which lands in the
stalk at `(TopCat.isoOfHomeo φ).hom x`, followed by the identification of the stalks of `G` at
that point and at `φ x`. -/
noncomputable def stalkIsoOfHomeomorph (φ : X ≃ₜ Y) {F : Sheaf C X} {G : Sheaf C Y}
    (α : (pushforward C (isoOfHomeo φ).hom).obj F ≅ G) (x : X) :
    F.presheaf.stalk x ≅ G.presheaf.stalk (φ x) :=
  Presheaf.stalkIsoOfPushforwardIso (isInducing_of_isIso (isoOfHomeo φ).hom)
      ((forget C Y).mapIso α) x ≪≫
    eqToIso (congrArg G.presheaf.stalk (by simp))

theorem stalkIsoOfHomeomorph_def (φ : X ≃ₜ Y) {F : Sheaf C X} {G : Sheaf C Y}
    (α : (pushforward C (isoOfHomeo φ).hom).obj F ≅ G) (x : X) :
    stalkIsoOfHomeomorph φ α x =
      Presheaf.stalkIsoOfPushforwardIso (isInducing_of_isIso (isoOfHomeo φ).hom)
          ((forget C Y).mapIso α) x ≪≫
        eqToIso (congrArg G.presheaf.stalk (by simp)) :=
  (rfl)

/-- `stalkIsoOfHomeomorph` followed by the identification of the stalks of `G` at `φ x` and at
`(TopCat.isoOfHomeo φ).hom x` is `TopCat.Presheaf.stalkIsoOfPushforwardIso` along
`(TopCat.isoOfHomeo φ).hom`. -/
theorem stalkIsoOfHomeomorph_hom_comp_eqToHom (φ : X ≃ₜ Y) {F : Sheaf C X} {G : Sheaf C Y}
    (α : (pushforward C (isoOfHomeo φ).hom).obj F ≅ G) (x : X)
    (h : G.presheaf.stalk (φ x) = G.presheaf.stalk ((isoOfHomeo φ).hom x)) :
    (stalkIsoOfHomeomorph φ α x).hom ≫ eqToHom h =
      (Presheaf.stalkIsoOfPushforwardIso (isInducing_of_isIso (isoOfHomeo φ).hom)
        ((forget C Y).mapIso α) x).hom := by
  rw [stalkIsoOfHomeomorph_def, Iso.trans_hom]
  -- `exact`, not `rw`: `(forget C Y).mapIso α` has the type that
  -- `TopCat.Presheaf.stalkIsoOfPushforwardIso` asks for only up to unfolding `TopCat.Sheaf.forget`,
  -- so `rw` cannot abstract the composite
  exact (Category.assoc _ _ _).trans ((whisker_eq _ ((eq_whisker (eqToIso.hom _) _).trans
    ((eqToHom_trans _ _).trans (eqToHom_refl _ _)))).trans (Category.comp_id _))

/-- For an equality `F₁ = F₂` of sheaves on `X` and an isomorphism `α : φ_* F₂ ≅ G`,
`stalkIsoOfHomeomorph` at `x` of the pushforward of that equality followed by `α` is the
identification of the stalks of `F₁` and `F₂` at `x` followed by `stalkIsoOfHomeomorph` of `α` at
`x`. -/
theorem stalkIsoOfHomeomorph_mapIso_eqToIso_trans_hom (φ : X ≃ₜ Y) {F₁ F₂ : Sheaf C X}
    (h : F₁ = F₂) {G : Sheaf C Y} (α : (pushforward C (isoOfHomeo φ).hom).obj F₂ ≅ G) (x : X) :
    (stalkIsoOfHomeomorph φ ((pushforward C (isoOfHomeo φ).hom).mapIso (eqToIso h) ≪≫ α)
        x).hom =
      eqToHom (congrArg (fun F : Sheaf C X ↦ F.presheaf.stalk x) h) ≫
        (stalkIsoOfHomeomorph φ α x).hom := by
  subst h
  simp

/-- For an isomorphism `α : φ_* F ≅ G₁` and an equality `G₁ = G₂` of sheaves on `Y`,
`stalkIsoOfHomeomorph` at `x` of `α` followed by that equality is `stalkIsoOfHomeomorph` of `α` at
`x` followed by the identification of the stalks of `G₁` and `G₂` at `φ x`. -/
theorem stalkIsoOfHomeomorph_trans_eqToIso_hom (φ : X ≃ₜ Y) {F : Sheaf C X} {G₁ G₂ : Sheaf C Y}
    (α : (pushforward C (isoOfHomeo φ).hom).obj F ≅ G₁) (h : G₁ = G₂) (x : X) :
    (stalkIsoOfHomeomorph φ (α ≪≫ eqToIso h) x).hom =
      (stalkIsoOfHomeomorph φ α x).hom ≫
        eqToHom (congrArg (fun G : Sheaf C Y ↦ G.presheaf.stalk (φ x)) h) := by
  subst h
  simp

/-- `stalkIsoOfHomeomorph` sends the germ at `x` of a section of `F` over the preimage `φ⁻¹ V` of
an open set `V` of `Y` to the germ at `φ x` of its image under `α` over `V`. -/
@[simp]
theorem germ_stalkIsoOfHomeomorph_hom (φ : X ≃ₜ Y) {F : Sheaf C X} {G : Sheaf C Y}
    (α : (pushforward C (isoOfHomeo φ).hom).obj F ≅ G) (V : Opens Y) (x : X) (hx : φ x ∈ V) :
    F.presheaf.germ ((Opens.map (isoOfHomeo φ).hom).obj V) x hx ≫
        (stalkIsoOfHomeomorph φ α x).hom =
      α.hom.hom.app (Opposite.op V) ≫ G.presheaf.germ V (φ x) hx := by
  rw [stalkIsoOfHomeomorph_def, Iso.trans_hom]
  exact (Presheaf.germ_stalkIsoOfPushforwardIso_hom_assoc (f := (isoOfHomeo φ).hom) _ _ V x hx
    _).trans (whisker_eq _
      (Presheaf.germ_comp_eqToHom_stalk _ (x := (isoOfHomeo φ).hom x) (y := φ x) (by simp) _ _))

/-- `TopCat.Sheaf.germ_stalkIsoOfHomeomorph_hom` followed by a further morphism `k`. -/
-- Written out, not generated by `@[reassoc]`: the stalk of `G` at `φ x` is spelled differently as
-- the target of `stalkIsoOfHomeomorph` and as that of the germ, and the spellings agree only by
-- unfolding, so the generated form keeps a composite `(_ ≫ _) ≫ k` on the right side.
@[simp]
theorem germ_stalkIsoOfHomeomorph_hom_assoc (φ : X ≃ₜ Y) {F : Sheaf C X} {G : Sheaf C Y}
    (α : (pushforward C (isoOfHomeo φ).hom).obj F ≅ G) (V : Opens Y) (x : X) (hx : φ x ∈ V)
    {W : C} (k : G.presheaf.stalk (φ x) ⟶ W) :
    F.presheaf.germ ((Opens.map (isoOfHomeo φ).hom).obj V) x hx ≫
        (stalkIsoOfHomeomorph φ α x).hom ≫ k =
      α.hom.hom.app (Opposite.op V) ≫ G.presheaf.germ V (φ x) hx ≫ k :=
  (Category.assoc _ _ _).symm.trans
    ((eq_whisker (germ_stalkIsoOfHomeomorph_hom φ α V x hx) k).trans (Category.assoc _ _ _))

/-- The form of `TopCat.Sheaf.stalkFunctor_map_pushforward_map_comp_iso_hom` for a homeomorphism
`φ : X ≃ₜ Y`: for an isomorphism `α : φ_* F ≅ G'`, with the pushforward taken along
`(TopCat.isoOfHomeo φ).hom`, and a morphism of sheaves `S : G ⟶ F` on `X`, the stalk map at
`(TopCat.isoOfHomeo φ).hom x` of `φ_* S` followed by `α` is the comparison map `stalkPushforward`
from the stalk of `φ_* G` at that point to that of `G` at `x`, followed by the stalk map of `S` at
`x`, `stalkIsoOfHomeomorph` of `α` at `x`, and the identification of the stalks of `G'` at `φ x`
and at `(TopCat.isoOfHomeo φ).hom x`. -/
theorem stalkFunctor_map_pushforward_map_comp_iso_hom_of_homeomorph (φ : X ≃ₜ Y)
    {F G : Sheaf C X} {G' : Sheaf C Y} (α : (pushforward C (isoOfHomeo φ).hom).obj F ≅ G')
    (S : G ⟶ F) (x : X) :
    (Presheaf.stalkFunctor C ((isoOfHomeo φ).hom x)).map
        ((pushforward C (isoOfHomeo φ).hom).map S ≫ α.hom).hom =
      G.presheaf.stalkPushforward C (isoOfHomeo φ).hom x ≫
        (Presheaf.stalkFunctor C x).map S.hom ≫ (stalkIsoOfHomeomorph φ α x).hom ≫
        eqToHom (congrArg G'.presheaf.stalk (by simp)) :=
  (stalkFunctor_map_pushforward_map_comp_iso_hom (isInducing_of_isIso _) α S x).trans
    (whisker_eq _ (whisker_eq _ (stalkIsoOfHomeomorph_hom_comp_eqToHom φ α x _).symm))

end StalkIsoOfPushforwardIso

section GermPushforward

variable {C : Type u} [Category.{v} C] [Limits.HasColimits.{v} C] {FC : C → C → Type*}
  {CC : C → Type v} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{v} C FC]
  {X Y : TopCat.{v}}

/-- The germ at `x` of a section of `F` over `f⁻¹ W`, read from a section of `f_* F` over `W`
through `pushforwardObjObjIso`, is the image under `TopCat.Presheaf.stalkPushforward` of the germ
at `f x` of that section of `f_* F`. -/
theorem germ_pushforwardObjObjIso_hom_apply (f : X ⟶ Y) (F : X.Sheaf C) (W : Opens Y) (x : X)
    (hx : f x ∈ W) (y : ToType (((pushforward C f).obj F).obj.obj (Opposite.op W))) :
    Presheaf.germ F.presheaf ((Opens.map f).obj W) x hx ((pushforwardObjObjIso f F W).hom y) =
      Presheaf.stalkPushforward C f F.presheaf x
        (Presheaf.germ ((pushforward C f).obj F).presheaf W (f x) hx y) := by
  rw [pushforwardObjObjIso_hom_def]
  exact (congrArg _ (ConcreteCategory.id_apply y)).trans
    (Presheaf.stalkPushforward_germ_apply C f F.presheaf W x hx y).symm

end GermPushforward

open Limits Opposite

variable {A : Type u} [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{v} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {X Y : TopCat.{v}}

/-- The unit `F ⟶ f_* f^* F` of the adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction`, as a
morphism from the presheaf of `F` to the presheaf pushforward of the presheaf of `f^* F`. This is
the underlying morphism of the unit, with its codomain written as
`TopCat.Presheaf.pushforward A f` applied to `((pullback A f).obj F).presheaf`, so that it composes
with the sections and germs of `f^* F` without unfolding. -/
noncomputable def pullbackPushforwardUnit (f : X ⟶ Y) (F : Y.Sheaf A) :
    F.presheaf ⟶ (Presheaf.pushforward A f).obj ((pullback A f).obj F).presheaf :=
  ((pullbackPushforwardAdjunction A f).unit.app F).hom

theorem pullbackPushforwardUnit_def (f : X ⟶ Y) (F : Y.Sheaf A) :
    pullbackPushforwardUnit f F = ((pullbackPushforwardAdjunction A f).unit.app F).hom :=
  (rfl)

/-- Tau Ceti's `TopCat.Sheaf.pullback_hom_ext` with the unit written as `pullbackPushforwardUnit`:
morphisms out of `f^* F` are determined by their composites with it. -/
theorem pullback_hom_ext' {f : X ⟶ Y} {F : Y.Sheaf A} {G : X.Sheaf A}
    {φ₁ φ₂ : (pullback A f).obj F ⟶ G}
    (h : pullbackPushforwardUnit f F ≫ (Presheaf.pushforward A f).map φ₁.hom =
      pullbackPushforwardUnit f F ≫ (Presheaf.pushforward A f).map φ₂.hom) :
    φ₁ = φ₂ := by
  rw [pullbackPushforwardUnit_def] at h
  exact pullback_hom_ext f F h

/-- The component over `U` of the unit `F ⟶ f_* f^* F` of the adjunction
`TopCat.Sheaf.pullbackPushforwardAdjunction`, followed by the identification
`TopCat.Sheaf.pushforwardObjObjIso` of the sections of `f_* f^* F` over `U` with those of `f^* F`
over `f⁻¹ U`, is the component of `pullbackPushforwardUnit` over `U`. -/
@[reassoc]
theorem pullbackPushforwardAdjunction_unit_app_hom_app_comp_pushforwardObjObjIso_hom
    (f : X ⟶ Y) (F : Y.Sheaf A) (U : Opens Y) :
    ((pullbackPushforwardAdjunction A f).unit.app F).hom.app (op U) ≫
        (pushforwardObjObjIso f ((pullback A f).obj F) U).hom =
      (pullbackPushforwardUnit f F).app (op U) := by
  rw [pushforwardObjObjIso_hom_def, pullbackPushforwardUnit_def]
  -- the identity is that of the sections of `f^* F` over `f⁻¹ U`, which are those of
  -- `f_* f^* F` over `U` only after unfolding the pushforward, so `simp` does not cancel it
  exact Category.comp_id _

/-- `pullbackPushforwardUnit` is natural in the sheaf: for a morphism `α : F ⟶ G` of sheaves on
`Y`, the morphism `α` followed by the unit of `G` is the unit of `F` followed by the pushforward
of `f^* α`. -/
@[reassoc]
theorem pullbackPushforwardUnit_naturality (f : X ⟶ Y) {F G : Y.Sheaf A} (α : F ⟶ G) :
    α.hom ≫ pullbackPushforwardUnit f G =
      pullbackPushforwardUnit f F ≫ (Presheaf.pushforward A f).map ((pullback A f).map α).hom :=
  -- the unit's naturality square, on underlying presheaves; its target is
  -- `(pullback A f ⋙ pushforward A f).obj G`, which is the codomain above only by unfolding
  congrArg (fun φ ↦ φ.hom) ((pullbackPushforwardAdjunction A f).unit.naturality α)

/-- `pullbackPushforwardUnit_naturality` on sections: for a morphism `α : F ⟶ G` of sheaves on `Y`
and an open `U` of `Y`, the component of `α` over `U` followed by the unit of `G` over `U` is the
unit of `F` over `U` followed by the component of `f^* α` over `f⁻¹ U`. -/
@[reassoc]
theorem pullbackPushforwardUnit_naturality_app (f : X ⟶ Y) {F G : Y.Sheaf A} (α : F ⟶ G)
    (U : Opens Y) :
    α.hom.app (op U) ≫ (pullbackPushforwardUnit f G).app (op U) =
      (pullbackPushforwardUnit f F).app (op U) ≫
        ((pullback A f).map α).hom.app (op ((Opens.map f).obj U)) := by
  simpa only [NatTrans.comp_app, Presheaf.pushforward_map_app] using
    NatTrans.congr_app (pullbackPushforwardUnit_naturality f α) (op U)

/-- `pullbackPushforwardUnit` characterizes the adjoint transpose: for a morphism of sheaves
`g : F ⟶ f_* G`, the unit of `F` followed by the pushforward of the morphism `f^* F ⟶ G` that the
adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction` gives for `g` is `g`. -/
@[reassoc]
theorem pullbackPushforwardUnit_comp_homEquiv_symm (f : X ⟶ Y) {F : Y.Sheaf A} {G : X.Sheaf A}
    (g : F ⟶ (pushforward A f).obj G) :
    pullbackPushforwardUnit f F ≫ (Presheaf.pushforward A f).map
        (((pullbackPushforwardAdjunction A f).homEquiv F G).symm g).hom = g.hom := by
  have h := congrArg (fun φ ↦ φ.hom)
    (((pullbackPushforwardAdjunction A f).homEquiv F G).apply_symm_apply g)
  rw [Adjunction.homEquiv_unit, ObjectProperty.FullSubcategory.comp_hom] at h
  rw [pullbackPushforwardUnit_def]
  exact h

/-- `pullbackPushforwardUnit_comp_homEquiv_symm` on sections: for a morphism of sheaves
`g : F ⟶ f_* G` and an open `U` of `Y`, the unit of `F` over `U` followed by the component over
`f⁻¹ U` of the morphism `f^* F ⟶ G` that the adjunction
`TopCat.Sheaf.pullbackPushforwardAdjunction` gives for `g` is the component of `g` over `U`. -/
@[reassoc, elementwise]
theorem pullbackPushforwardUnit_app_comp_homEquiv_symm_app (f : X ⟶ Y) {F : Y.Sheaf A}
    {G : X.Sheaf A} (g : F ⟶ (pushforward A f).obj G) (U : Opens Y) :
    (pullbackPushforwardUnit f F).app (op U) ≫
        (((pullbackPushforwardAdjunction A f).homEquiv F G).symm g).hom.app
          (op ((Opens.map f).obj U)) =
      g.hom.app (op U) := by
  simpa only [NatTrans.comp_app, Presheaf.pushforward_map_app] using
    NatTrans.congr_app (pullbackPushforwardUnit_comp_homEquiv_symm f g) (op U)

/-- Tau Ceti's `stalkPullbackIso`, from the stalk of `F` at `f x` to that of `f^* F` at `x`, sends
the germ at `f x` of a section `s` of `F` over `U` to the germ at `x` of the image of `s` in
`f^* F` over `f⁻¹ U` under the unit `F ⟶ f_* f^* F`. This is Tau Ceti's
`TopCat.Sheaf.pullbackPushforwardAdjunction_unit_app_hom_app_germ`, read from right to left, with
the unit written as `pullbackPushforwardUnit`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem germ_stalkPullbackIso_hom (f : X ⟶ Y) (F : Y.Sheaf A) (x : X) (U : Opens Y)
    (hx : f x ∈ U) :
    F.presheaf.germ U (f x) hx ≫ (stalkPullbackIso _ f F x).hom =
      (pullbackPushforwardUnit f F).app (op U) ≫
        ((pullback A f).obj F).presheaf.germ ((Opens.map f).obj U) x (Opens.mem_map.2 hx) := by
  rw [pullbackPushforwardUnit_def]
  exact (pullbackPushforwardAdjunction_unit_app_hom_app_germ A f F U x hx).symm

/-- The inverse of `stalkPullbackIso` sends the germ at `x` of the image of a section `s` of `F`
over `U` under the unit `F ⟶ f_* f^* F` to the germ of `s` at `f x`. The hypothesis is
`x ∈ f⁻¹ U`, the one that the germ on the left uses, so that `simp` can read it off that germ. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem germ_stalkPullbackIso_inv (f : X ⟶ Y) (F : Y.Sheaf A) (x : X) (U : Opens Y)
    (hx : x ∈ (Opens.map f).obj U) :
    (pullbackPushforwardUnit f F).app (op U) ≫
        ((pullback A f).obj F).presheaf.germ ((Opens.map f).obj U) x hx ≫
          (stalkPullbackIso _ f F x).inv =
      F.presheaf.germ U (f x) (Opens.mem_map.1 hx) := by
  rw [← germ_stalkPullbackIso_hom_assoc, Iso.hom_inv_id, Category.comp_id]

/-- A section `t` of `f^* F` over an open set `U` of `X` is, near each point `x` of `U`, the image
of a section of `F` under the unit `F ⟶ f_* f^* F`: there are an open set `W₀` of `Y`, a section
`s₀` of `F` over `W₀` and an open neighbourhood `N` of `x` contained in `f⁻¹ W₀` and in `U` on
which the image of `s₀` and `t` restrict to the same section. Indeed `s₀` is a section of `F`
whose germ at `f x` corresponds to the germ of `t` at `x` under `stalkPullbackIso`; then the image
of `s₀` and `t` have the same germ at `x`. In particular `f x ∈ W₀`, since `x ∈ N`. -/
theorem exists_map_pullbackPushforwardUnit_app_eq_map (f : X ⟶ Y) (F : Y.Sheaf A) {U : Opens X}
    (t : ToType (((pullback A f).obj F).presheaf.obj (op U))) (x : X) (hx : x ∈ U) :
    ∃ (W₀ : Opens Y) (s₀ : ToType (F.presheaf.obj (op W₀))) (N : Opens X) (_ : x ∈ N)
      (iW : N ⟶ (Opens.map f).obj W₀) (iU : N ⟶ U),
      ((pullback A f).obj F).presheaf.map iW.op ((pullbackPushforwardUnit f F).app (op W₀) s₀) =
        ((pullback A f).obj F).presheaf.map iU.op t := by
  obtain ⟨W₀, hxW₀, s₀, hs₀⟩ := F.presheaf.exists_germ_eq
    ((stalkPullbackIso _ f F x).inv (((pullback A f).obj F).presheaf.germ U x hx t))
  have hgerm : ((pullback A f).obj F).presheaf.germ ((Opens.map f).obj W₀) x hxW₀
      ((pullbackPushforwardUnit f F).app (op W₀) s₀) =
        ((pullback A f).obj F).presheaf.germ U x hx t := by
    apply (ConcreteCategory.bijective_of_isIso (stalkPullbackIso _ f F x).inv).injective
    exact (germ_stalkPullbackIso_inv_apply f F x W₀ hxW₀ s₀).trans hs₀
  obtain ⟨N, hxN, iW, iU, hN⟩ := ((pullback A f).obj F).presheaf.germ_eq x _ hx _ _ hgerm
  exact ⟨W₀, s₀, N, hxN, iW, iU, hN⟩

/-- Let `O` be an open set of `X` and `W` an open set of `Y` contained in `f '' O`. For
`i : O ⟶ f⁻¹ W`, the unit `F ⟶ f_* f^* F` on sections over `W`, followed by the restriction from
`f⁻¹ W` to `O`, is injective: by `germ_stalkPullbackIso_inv`, the germ at `x ∈ O` of the image of
a section `s` determines the germ of `s` at `f x`, and every point of `W` is such an `f x`. -/
theorem injective_pullbackPushforwardUnit_app_comp_map {f : X ⟶ Y} (F : Y.Sheaf A)
    {O : Opens X} {W : Opens Y} (hW : (W : Set Y) ⊆ f '' O) (i : O ⟶ (Opens.map f).obj W) :
    Function.Injective ((pullbackPushforwardUnit f F).app (op W) ≫
      ((pullback A f).obj F).presheaf.map i.op) := by
  intro s t h
  refine Presheaf.section_ext F W s t fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := hW hy
  simp only [ConcreteCategory.comp_apply] at h
  rw [← germ_stalkPullbackIso_inv_apply f F x W (i.le hx) s,
    ← germ_stalkPullbackIso_inv_apply f F x W (i.le hx) t, ← Presheaf.germ_res_apply _ i x hx,
    ← Presheaf.germ_res_apply _ i x hx, h]

/-- For a surjective `f`, the unit `F ⟶ f_* f^* F` is injective on sections: this is
`injective_pullbackPushforwardUnit_app_comp_map` for `O = f⁻¹ U`, since every point of `U` is
some `f x`. -/
theorem pullbackPushforwardUnit_app_injective {f : X ⟶ Y} (hf : Function.Surjective f)
    (F : Y.Sheaf A) (U : Opens Y) :
    Function.Injective ((pullbackPushforwardUnit f F).app (op U)) := by
  have h := injective_pullbackPushforwardUnit_app_comp_map F
    (O := (Opens.map f).obj U) (W := U) (fun y _ ↦ ?_) (𝟙 _)
  · exact fun s t hst ↦ h (by simp only [ConcreteCategory.comp_apply, hst])
  · obtain ⟨x, rfl⟩ := hf y
    exact ⟨x, ‹_›, rfl⟩

/-- Let `O` be an open set of `X` on which `f` is an open embedding, and `t` a section of `f^* F`
over `O`. For a point `x` of `O`, there is an open neighbourhood `V ⊆ f '' O` of `f x` and a
section `s` of `F` over `V` whose germ at every point `f x'` of `V` with `x' ∈ O` is the image
under the inverse of `stalkPullbackIso` of the germ of `t` at `x'`. -/
theorem exists_germ_eq_stalkPullbackIso_inv {f : X ⟶ Y} (F : Y.Sheaf A) {O : Opens X}
    (hf : IsOpenEmbedding (f ∘ ((↑) : O → X)))
    (t : ToType (((pullback A f).obj F).presheaf.obj (op O))) (x : X) (hx : x ∈ O) :
    ∃ (V : Opens Y) (_ : f x ∈ V) (_ : (V : Set Y) ⊆ f '' O)
      (s : ToType (F.presheaf.obj (op V))),
      ∀ x' (hx' : x' ∈ O) (hV : f x' ∈ V), F.presheaf.germ V (f x') hV s =
        (stalkPullbackIso _ f F x').inv (((pullback A f).obj F).presheaf.germ O x' hx' t) := by
  have hinj : Set.InjOn f O := Set.injOn_iff_injective.2 hf.injective
  obtain ⟨W₀, s₀, N, hxN, iW, iU, hN⟩ :=
    exists_map_pullbackPushforwardUnit_app_eq_map f F t x hx
  have himage : f '' N = (f ∘ ((↑) : O → X)) '' (((↑) : O → X) ⁻¹' N) := by
    rw [Set.image_comp, Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype,
      SetLike.setOfPred_mem_eq, Set.inter_eq_left.2 iU.le]
  let V : Opens Y :=
    ⟨f '' N, himage ▸ hf.isOpenMap _ (N.isOpen.preimage continuous_subtypeVal)⟩
  have hVW₀ : V ≤ W₀ := by
    rintro _ ⟨n, hn, rfl⟩
    exact iW.le hn
  refine ⟨V, ⟨x, hxN, rfl⟩, Set.image_mono iU.le, F.presheaf.map (homOfLE hVW₀).op s₀, ?_⟩
  intro x' hx' hV
  -- destructure a copy of `hV`: the germ over `V` in the goal refers to `hV` itself
  obtain ⟨n, hn, hnx'⟩ := id hV
  obtain rfl := hinj (iU.le hn) hx' hnx'
  rw [Presheaf.germ_res_apply, ← germ_stalkPullbackIso_inv_apply f F n W₀ (iW.le hn),
    ← Presheaf.germ_res_apply ((pullback A f).obj F).presheaf iW n hn, hN,
    Presheaf.germ_res_apply]

/-- Let `O` be an open set of `X` on which `f` is an open embedding, and `W` the open set
`f '' O` of `Y`. The image under the unit `F ⟶ f_* f^* F` of a section of `F` over `W` is a
section of `f^* F` over `f⁻¹ W`; its restriction to `O` is a bijection
`F(W) → (f^* F)(O)`, although `f` need not be injective on `f⁻¹ W ⊇ O`.

Injectivity is `injective_pullbackPushforwardUnit_app_comp_map`, which needs neither that `f`
is an open embedding on `O` nor more than `W ⊆ f '' O`. Surjectivity: near each
`f x`, a section of `F` has the germs of the given section of `f^* F`; shrinking it to the image
of a small open subset of `O` and using that `f` is injective on `O`, these sections agree on
overlaps, and glue. -/
theorem bijective_pullbackPushforwardUnit_app_comp_map {f : X ⟶ Y} (F : Y.Sheaf A)
    {O : Opens X} (hf : IsOpenEmbedding (f ∘ ((↑) : O → X))) {W : Opens Y}
    (hW : (W : Set Y) = f '' O) (i : O ⟶ (Opens.map f).obj W) :
    Function.Bijective ((pullbackPushforwardUnit f F).app (op W) ≫
      ((pullback A f).obj F).presheaf.map i.op) := by
  set P := (pullback A f).obj F
  have hmem {y : Y} (hy : y ∈ W) : ∃ x ∈ O, f x = y := by
    rw [← SetLike.mem_coe, hW] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, rfl⟩
  -- the germ at `x ∈ O` of the image of `s` determines the germ of `s` at `f x`
  have key (s : ToType (F.presheaf.obj (op W))) (x : X) (hx : x ∈ O) :
      (stalkPullbackIso _ f F x).inv (P.presheaf.germ O x hx
        (P.presheaf.map i.op ((pullbackPushforwardUnit f F).app (op W) s))) =
        F.presheaf.germ W (f x) (i.le hx) s := by
    rw [Presheaf.germ_res_apply, germ_stalkPullbackIso_inv_apply]
  refine ⟨injective_pullbackPushforwardUnit_app_comp_map F hW.subset i, fun t ↦ ?_⟩
  let Good (V : Opens Y) (s : ToType (F.presheaf.obj (op V))) : Prop :=
    ∀ x (hx : x ∈ O) (hV : f x ∈ V),
      F.presheaf.germ V (f x) hV s = (stalkPullbackIso _ f F x).inv (P.presheaf.germ O x hx t)
  have hloc (y : W) : ∃ (V : Opens Y) (_ : (y : Y) ∈ V) (_ : V ⟶ W)
      (s : ToType (F.presheaf.obj (op V))), Good V s := by
    obtain ⟨x, hx, hxy⟩ := hmem y.property
    obtain ⟨V, hxV, hVO, s, hs⟩ := exists_germ_eq_stalkPullbackIso_inv F hf t x hx
    exact ⟨V, hxy ▸ hxV, homOfLE (hVO.trans hW.symm.subset), s, hs⟩
  choose V hyV iVW sf hsf using hloc
  have hcover : W ≤ iSup V := fun y hy ↦ Opens.mem_iSup.2 ⟨⟨y, hy⟩, hyV _⟩
  have hcompat : Presheaf.IsCompatible F.presheaf V sf := by
    intro a b
    refine Presheaf.section_ext F _ _ _ fun z hz ↦ ?_
    obtain ⟨x, hx, rfl⟩ := hmem ((iVW a).le hz.1)
    rw [Presheaf.germ_res_apply, Presheaf.germ_res_apply, hsf a x hx, hsf b x hx]
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' V W iVW hcover sf hcompat
  refine ⟨s, Presheaf.section_ext P O _ _ fun x hx ↦ ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (stalkPullbackIso _ f F x).inv).injective
  obtain ⟨a, ha⟩ := Opens.mem_iSup.1 (hcover (i.le hx))
  rw [ConcreteCategory.comp_apply, key s x hx, ← hsf a x hx ha, ← hs a,
    Presheaf.germ_res_apply]

/-- Let `O` be an open set of `X` on which `f` is an open embedding, and `W` the open set
`f '' O` of `Y`. The image under the unit `F ⟶ f_* f^* F` of the sections over `W`, followed by
the restriction from `f⁻¹ W` to `O`, is an isomorphism `F(W) ≅ (f^* F)(O)`. -/
theorem isIso_pullbackPushforwardUnit_app_comp_map {f : X ⟶ Y} (F : Y.Sheaf A)
    {O : Opens X} (hf : IsOpenEmbedding (f ∘ ((↑) : O → X))) {W : Opens Y}
    (hW : (W : Set Y) = f '' O) (i : O ⟶ (Opens.map f).obj W) :
    IsIso ((pullbackPushforwardUnit f F).app (op W) ≫
      ((pullback A f).obj F).presheaf.map i.op) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_pullbackPushforwardUnit_app_comp_map F hf hW i)

/-- `stalkPullbackIso` is natural in the sheaf: for a morphism `α : F ⟶ G` of sheaves on `Y`,
the map on stalks at `f x` induced by `α`, followed by `stalkPullbackIso` for `G`, is
`stalkPullbackIso` for `F`, followed by the map on stalks at `x` induced by `f^* α`. -/
@[reassoc]
theorem stalkPullbackIso_hom_naturality (f : X ⟶ Y) {F G : Y.Sheaf A} (α : F ⟶ G) (x : X) :
    (Presheaf.stalkFunctor A (f x)).map α.hom ≫ (stalkPullbackIso _ f G x).hom =
      (stalkPullbackIso _ f F x).hom ≫
        (Presheaf.stalkFunctor A x).map ((pullback A f).map α).hom := by
  refine Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
  rw [Presheaf.stalkFunctor_map_germ_assoc, germ_stalkPullbackIso_hom_assoc,
    germ_stalkPullbackIso_hom, Presheaf.stalkFunctor_map_germ,
    pullbackPushforwardUnit_naturality_app_assoc]

/-- Two morphisms `α β : F ⟶ G` of sheaves on `Y` whose pullbacks along `f : X ⟶ Y` are equal
induce equal maps on the stalks at every point `f x` of the range of `f`: through
`stalkPullbackIso`, these are the maps of the pullbacks on the stalks at `x`
(`stalkPullbackIso_hom_naturality`). -/
theorem stalkFunctor_map_eq_of_pullback_map_eq (f : X ⟶ Y) {F G : Y.Sheaf A} {α β : F ⟶ G}
    (h : (pullback A f).map α = (pullback A f).map β) (x : X) :
    (Presheaf.stalkFunctor A (f x)).map α.hom = (Presheaf.stalkFunctor A (f x)).map β.hom := by
  rw [← cancel_mono (stalkPullbackIso _ f G x).hom, stalkPullbackIso_hom_naturality,
    stalkPullbackIso_hom_naturality, h]

/-- The inverse of `stalkPullbackIso` is natural in the sheaf: for a morphism `α : F ⟶ G` of
sheaves on `Y`, it intertwines the map on stalks at `x` induced by `f^* α` with the map on
stalks at `f x` induced by `α`. -/
@[reassoc]
theorem stalkPullbackIso_inv_naturality (f : X ⟶ Y) {F G : Y.Sheaf A} (α : F ⟶ G) (x : X) :
    (Presheaf.stalkFunctor A x).map ((pullback A f).map α).hom ≫ (stalkPullbackIso _ f G x).inv =
      (stalkPullbackIso _ f F x).inv ≫ (Presheaf.stalkFunctor A (f x)).map α.hom := by
  rw [← cancel_epi (stalkPullbackIso _ f F x).hom, Iso.hom_inv_id_assoc,
    ← stalkPullbackIso_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The inverse of `stalkPullbackIso` commutes with the maps between stalks along a
specialization: for `x ⤳ x'` in `X`, the map `TopCat.Presheaf.stalkSpecializes` from the stalk
of `f^* F` at `x'` to that at `x`, followed by the inverse of `stalkPullbackIso` at `x`, is the
inverse of `stalkPullbackIso` at `x'`, followed by the map `stalkSpecializes` of `F` along the
specialization `f x ⤳ f x'`. -/
@[reassoc]
theorem stalkSpecializes_comp_stalkPullbackIso_inv (f : X ⟶ Y) (F : Y.Sheaf A) {x x' : X}
    (h : x ⤳ x') :
    ((pullback A f).obj F).presheaf.stalkSpecializes h ≫ (stalkPullbackIso _ f F x).inv =
      (stalkPullbackIso _ f F x').inv ≫ F.presheaf.stalkSpecializes (h.map f.hom.continuous) := by
  rw [← cancel_epi (stalkPullbackIso _ f F x').hom, Iso.hom_inv_id_assoc]
  refine Presheaf.stalk_hom_ext _ fun U hU ↦ ?_
  rw [germ_stalkPullbackIso_hom_assoc, Presheaf.germ_stalkSpecializes_assoc,
    germ_stalkPullbackIso_inv, Presheaf.germ_stalkSpecializes]

/-- The isomorphism `stalkPullbackIso` commutes with the maps between stalks along a
specialization: for `x' ⤳ x` in `X`, `stalkPullbackIso` at `x`, followed by the map
`TopCat.Presheaf.stalkSpecializes` from the stalk of `f^* F` at `x` to that at `x'`, is the map
`stalkSpecializes` of `F` along `f x' ⤳ f x`, followed by `stalkPullbackIso` at `x'`. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_stalkSpecializes (f : X ⟶ Y) (F : Y.Sheaf A) {x x' : X}
    (h : x' ⤳ x) :
    (stalkPullbackIso _ f F x).hom ≫ ((pullback A f).obj F).presheaf.stalkSpecializes h =
      F.presheaf.stalkSpecializes (h.map f.hom.continuous) ≫ (stalkPullbackIso _ f F x').hom := by
  rw [← Iso.comp_inv_eq, Category.assoc, stalkSpecializes_comp_stalkPullbackIso_inv,
    Iso.hom_inv_id_assoc]

/-- The pullback `f^* α` of a morphism `α : F ⟶ G` of sheaves on `Y` is an isomorphism on the
stalk at `x` when `α` is one on the stalk at `f x`, since `stalkPullbackIso` identifies the two
stalk maps (`stalkPullbackIso_hom_naturality`). -/
theorem isIso_stalkFunctor_map_pullback_map (f : X ⟶ Y) {F G : Y.Sheaf A} (α : F ⟶ G) (x : X)
    [IsIso ((Presheaf.stalkFunctor A (f x)).map α.hom)] :
    IsIso ((Presheaf.stalkFunctor A x).map ((pullback A f).map α).hom) :=
  IsIso.of_isIso_fac_left (stalkPullbackIso_hom_naturality f α x).symm

/-- For a continuous map `f : X ⟶ Y`, through `stalkPullbackIso`, the morphism `f^* F ⟶ G` that
the adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction` attaches to `g : F ⟶ f_* G` sends
the germ at `f x` of a section `s` of `F` over `U` to the germ at `x` of the section `g s` of `G`
over `f⁻¹ U`. -/
theorem germ_stalkPullbackIso_hom_stalkFunctor_map_homEquiv_symm (f : X ⟶ Y) {F : Y.Sheaf A}
    {G : X.Sheaf A} (g : F ⟶ (pushforward A f).obj G) (x : X) (U : Opens Y) (hx : f x ∈ U) :
    F.presheaf.germ U (f x) hx ≫ (stalkPullbackIso _ f F x).hom ≫
        (Presheaf.stalkFunctor A x).map
          (((pullbackPushforwardAdjunction A f).homEquiv F G).symm g).hom =
      g.hom.app (op U) ≫ G.presheaf.germ ((Opens.map f).obj U) x (Opens.mem_map.2 hx) := by
  rw [germ_stalkPullbackIso_hom_assoc, Presheaf.stalkFunctor_map_germ,
    pullbackPushforwardUnit_app_comp_homEquiv_symm_app_assoc]
  -- `rfl`: the lemmas above leave the germ map of `G.obj`, which is that of its underlying
  -- presheaf `TopCat.Sheaf.presheaf`, an abbreviation
  rfl

/-- `TopCat.Sheaf.germ_stalkPullbackIso_hom_stalkFunctor_map_homEquiv_symm` followed by a further
morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite on the right side
-- is spelled differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the right side as `(_ ≫ _) ≫ h`.
theorem germ_stalkPullbackIso_hom_stalkFunctor_map_homEquiv_symm_assoc (f : X ⟶ Y)
    {F : Y.Sheaf A} {G : X.Sheaf A} (g : F ⟶ (pushforward A f).obj G) (x : X) (U : Opens Y)
    (hx : f x ∈ U) {W : A} (h : G.presheaf.stalk x ⟶ W) :
    F.presheaf.germ U (f x) hx ≫ (stalkPullbackIso _ f F x).hom ≫
        (Presheaf.stalkFunctor A x).map
          (((pullbackPushforwardAdjunction A f).homEquiv F G).symm g).hom ≫ h =
      g.hom.app (op U) ≫ G.presheaf.germ ((Opens.map f).obj U) x (Opens.mem_map.2 hx) ≫ h :=
  (whisker_eq _ (Category.assoc _ _ _).symm).trans <| (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (germ_stalkPullbackIso_hom_stalkFunctor_map_homEquiv_symm f g x U hx) h).trans
      (Category.assoc _ _ _)

/-- `germ_stalkPullbackIso_hom_stalkFunctor_map_homEquiv_symm` on elements: the stalk map at `x`
of the morphism `f^* F ⟶ G` that the adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction`
attaches to `g : F ⟶ f_* G` sends the image under `stalkPullbackIso` of the germ at `f x` of a
section `s` of `F` over `U` to the germ at `x` of the section `g s` of `G` over `f⁻¹ U`. -/
theorem germ_stalkPullbackIso_hom_stalkFunctor_map_homEquiv_symm_apply (f : X ⟶ Y)
    {F : Y.Sheaf A} {G : X.Sheaf A} (g : F ⟶ (pushforward A f).obj G) (x : X) (U : Opens Y)
    (hx : f x ∈ U) (s : ToType (F.presheaf.obj (op U))) :
    (Presheaf.stalkFunctor A x).map
        (((pullbackPushforwardAdjunction A f).homEquiv F G).symm g).hom
        ((stalkPullbackIso _ f F x).hom (F.presheaf.germ U (f x) hx s)) =
      G.presheaf.germ ((Opens.map f).obj U) x (Opens.mem_map.2 hx) (g.hom.app (op U) s) := by
  have h := ConcreteCategory.congr_hom
    (germ_stalkPullbackIso_hom_stalkFunctor_map_homEquiv_symm f g x U hx) s
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  exact h.trans (ConcreteCategory.comp_apply _ _ s)

/-- For a continuous map `f : X ⟶ Y`, the morphism `f^* F ⟶ G` that the adjunction
`TopCat.Sheaf.pullbackPushforwardAdjunction` attaches to a morphism `g : F ⟶ f_* G` acts on the
stalks at `x` as the inverse of `stalkPullbackIso`, then the map of `g` on the stalks at `f x`,
then Mathlib's comparison map `TopCat.Presheaf.stalkPushforward` from the stalk of `f_* G` at
`f x` to the stalk of `G` at `x`. -/
theorem stalkFunctor_map_homEquiv_symm_eq_stalkPushforward (f : X ⟶ Y) {F : Y.Sheaf A}
    {G : X.Sheaf A} (g : F ⟶ (pushforward A f).obj G) (x : X) :
    (Presheaf.stalkFunctor A x).map
        (((pullbackPushforwardAdjunction A f).homEquiv F G).symm g).hom =
      (stalkPullbackIso _ f F x).inv ≫ (Presheaf.stalkFunctor A (f x)).map g.hom ≫
        G.presheaf.stalkPushforward A f x := by
  rw [← cancel_epi (stalkPullbackIso _ f F x).hom, Iso.hom_inv_id_assoc]
  refine Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
  rw [germ_stalkPullbackIso_hom_stalkFunctor_map_homEquiv_symm]
  refine Eq.trans ?_ (Presheaf.stalkFunctor_map_germ_assoc _ _ _ _ _).symm
  exact whisker_eq _ (Presheaf.stalkPushforward_germ A f G.presheaf U x hx).symm

/-- `TopCat.Sheaf.stalkFunctor_map_homEquiv_symm_eq_stalkPushforward` followed by a further
morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle objects of the composites are spelled
-- differently as the target of one morphism and the source of the next, so the generated form
-- keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem stalkFunctor_map_homEquiv_symm_eq_stalkPushforward_assoc (f : X ⟶ Y) {F : Y.Sheaf A}
    {G : X.Sheaf A} (g : F ⟶ (pushforward A f).obj G) (x : X) {W : A}
    (h : G.presheaf.stalk x ⟶ W) :
    (Presheaf.stalkFunctor A x).map
        (((pullbackPushforwardAdjunction A f).homEquiv F G).symm g).hom ≫ h =
      (stalkPullbackIso _ f F x).inv ≫ (Presheaf.stalkFunctor A (f x)).map g.hom ≫
        G.presheaf.stalkPushforward A f x ≫ h :=
  (eq_whisker (stalkFunctor_map_homEquiv_symm_eq_stalkPushforward f g x) h).trans <|
    (Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))

/-- For an inducing map `f : X ⟶ Y`, the morphism `f^* F ⟶ G` that the adjunction
`TopCat.Sheaf.pullbackPushforwardAdjunction` attaches to a morphism `g : F ⟶ f_* G` acts on the
stalks at `x` as `g` does on the stalks at `f x`: through the inverse of `stalkPullbackIso` on the
source and `TopCat.Presheaf.stalkPushforwardIso` on the target. -/
theorem stalkFunctor_map_homEquiv_symm {f : X ⟶ Y} (hf : IsInducing f) {F : Y.Sheaf A}
    {G : X.Sheaf A} (g : F ⟶ (pushforward A f).obj G) (x : X) :
    (Presheaf.stalkFunctor A x).map
        (((pullbackPushforwardAdjunction A f).homEquiv F G).symm g).hom =
      (stalkPullbackIso _ f F x).inv ≫ (Presheaf.stalkFunctor A (f x)).map g.hom ≫
        (Presheaf.stalkPushforwardIso hf G.presheaf x).hom := by
  rw [stalkFunctor_map_homEquiv_symm_eq_stalkPushforward, Presheaf.stalkPushforwardIso_hom]

/-- `TopCat.Sheaf.stalkFunctor_map_homEquiv_symm` followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle objects of the composites are spelled
-- differently as the target of one morphism and the source of the next, so the generated form
-- keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem stalkFunctor_map_homEquiv_symm_assoc {f : X ⟶ Y} (hf : IsInducing f) {F : Y.Sheaf A}
    {G : X.Sheaf A} (g : F ⟶ (pushforward A f).obj G) (x : X) {W : A}
    (h : G.presheaf.stalk x ⟶ W) :
    (Presheaf.stalkFunctor A x).map
        (((pullbackPushforwardAdjunction A f).homEquiv F G).symm g).hom ≫ h =
      (stalkPullbackIso _ f F x).inv ≫ (Presheaf.stalkFunctor A (f x)).map g.hom ≫
        (Presheaf.stalkPushforwardIso hf G.presheaf x).hom ≫ h :=
  (eq_whisker (stalkFunctor_map_homEquiv_symm hf g x) h).trans <|
    (Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))

/-- For a continuous map `f : X ⟶ Y`, the morphism `f^* F ⟶ G` that the adjunction
`TopCat.Sheaf.pullbackPushforwardAdjunction` attaches to `g : F ⟶ f_* G` is an isomorphism as
soon as, for every `x : X`, the map of `g` on the stalks at `f x` followed by Mathlib's comparison
map `TopCat.Presheaf.stalkPushforward` to the stalk of `G` at `x` is an isomorphism. -/
theorem isIso_homEquiv_symm_of_isIso_stalkFunctor_map_comp_stalkPushforward (f : X ⟶ Y)
    {F : Y.Sheaf A} {G : X.Sheaf A} (g : F ⟶ (pushforward A f).obj G)
    (hg : ∀ x : X, IsIso ((Presheaf.stalkFunctor A (f x)).map g.hom ≫
      G.presheaf.stalkPushforward A f x)) :
    IsIso (((pullbackPushforwardAdjunction A f).homEquiv F G).symm g) := by
  have (x : X) : IsIso ((Presheaf.stalkFunctor A x).map
      (((pullbackPushforwardAdjunction A f).homEquiv F G).symm g).hom) := by
    rw [stalkFunctor_map_homEquiv_symm_eq_stalkPushforward]
    exact IsIso.comp_isIso' inferInstance (hg x)
  exact Presheaf.isIso_of_stalkFunctor_map_iso _

/-- For a continuous map `f : X ⟶ Y`, the isomorphism `f^* F ≅ G` given by a morphism
`g : F ⟶ f_* G` whose map on the stalks at `f x`, followed by Mathlib's comparison map
`TopCat.Presheaf.stalkPushforward` to the stalk of `G` at `x`, is an isomorphism for every
`x : X`: its forward map is the morphism that the adjunction
`TopCat.Sheaf.pullbackPushforwardAdjunction` attaches to `g`
(`pullbackIsoOfIsIsoStalkFunctorMapCompStalkPushforward_hom`), an isomorphism by
`isIso_homEquiv_symm_of_isIso_stalkFunctor_map_comp_stalkPushforward`. -/
noncomputable def pullbackIsoOfIsIsoStalkFunctorMapCompStalkPushforward (f : X ⟶ Y)
    {F : Y.Sheaf A} {G : X.Sheaf A} (g : F ⟶ (pushforward A f).obj G)
    (hg : ∀ x : X, IsIso ((Presheaf.stalkFunctor A (f x)).map g.hom ≫
      G.presheaf.stalkPushforward A f x)) :
    (pullback A f).obj F ≅ G :=
  haveI := isIso_homEquiv_symm_of_isIso_stalkFunctor_map_comp_stalkPushforward f g hg
  asIso (((pullbackPushforwardAdjunction A f).homEquiv F G).symm g)

/-- The forward map of `pullbackIsoOfIsIsoStalkFunctorMapCompStalkPushforward f g hg` is the
morphism that the adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction` attaches to `g`. -/
theorem pullbackIsoOfIsIsoStalkFunctorMapCompStalkPushforward_hom (f : X ⟶ Y) {F : Y.Sheaf A}
    {G : X.Sheaf A} (g : F ⟶ (pushforward A f).obj G)
    (hg : ∀ x : X, IsIso ((Presheaf.stalkFunctor A (f x)).map g.hom ≫
      G.presheaf.stalkPushforward A f x)) :
    (pullbackIsoOfIsIsoStalkFunctorMapCompStalkPushforward f g hg).hom =
      ((pullbackPushforwardAdjunction A f).homEquiv F G).symm g :=
  (rfl)

/-- For a continuous map `f : X ⟶ Y`, if the morphism `f^* F ⟶ G` that the adjunction
`TopCat.Sheaf.pullbackPushforwardAdjunction` attaches to `g : F ⟶ f_* G` is an isomorphism, then
for every `x : X` the map of `g` on the stalks at `f x` followed by Mathlib's comparison map
`TopCat.Presheaf.stalkPushforward` is an isomorphism. This is the converse of
`isIso_homEquiv_symm_of_isIso_stalkFunctor_map_comp_stalkPushforward`. -/
theorem isIso_stalkFunctor_map_comp_stalkPushforward_of_isIso_homEquiv_symm (f : X ⟶ Y)
    {F : Y.Sheaf A} {G : X.Sheaf A} (g : F ⟶ (pushforward A f).obj G)
    [IsIso (((pullbackPushforwardAdjunction A f).homEquiv F G).symm g)] (x : X) :
    IsIso ((Presheaf.stalkFunctor A (f x)).map g.hom ≫ G.presheaf.stalkPushforward A f x) := by
  rw [(Iso.inv_comp_eq _).1 (stalkFunctor_map_homEquiv_symm_eq_stalkPushforward f g x).symm]
  infer_instance

/-- For an inducing map `f : X ⟶ Y`, the morphism `f^* F ⟶ G` that the adjunction
`TopCat.Sheaf.pullbackPushforwardAdjunction` attaches to `g : F ⟶ f_* G` is an isomorphism as
soon as `g` induces isomorphisms on the stalks at the points `f x` of the range of `f`. -/
theorem isIso_homEquiv_symm_of_isIso_stalkFunctor_map {f : X ⟶ Y} (hf : IsInducing f)
    {F : Y.Sheaf A} {G : X.Sheaf A} (g : F ⟶ (pushforward A f).obj G)
    (hg : ∀ x : X, IsIso ((Presheaf.stalkFunctor A (f x)).map g.hom)) :
    IsIso (((pullbackPushforwardAdjunction A f).homEquiv F G).symm g) :=
  isIso_homEquiv_symm_of_isIso_stalkFunctor_map_comp_stalkPushforward f g fun x ↦
    IsIso.comp_isIso' (hg x)
      (Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing A hf G.presheaf x)

/-- For an inducing map `f : X ⟶ Y`, a morphism `g : F ⟶ f_* G` induces isomorphisms on the stalks
at the points `f x` of the range of `f` as soon as the morphism `f^* F ⟶ G` that the adjunction
`TopCat.Sheaf.pullbackPushforwardAdjunction` attaches to it is an isomorphism. This is the converse
of `isIso_homEquiv_symm_of_isIso_stalkFunctor_map`. -/
theorem isIso_stalkFunctor_map_of_isIso_homEquiv_symm {f : X ⟶ Y} (hf : IsInducing f)
    {F : Y.Sheaf A} {G : X.Sheaf A} (g : F ⟶ (pushforward A f).obj G)
    [IsIso (((pullbackPushforwardAdjunction A f).homEquiv F G).symm g)] (x : X) :
    IsIso ((Presheaf.stalkFunctor A (f x)).map g.hom) := by
  have h := isIso_stalkFunctor_map_comp_stalkPushforward_of_isIso_homEquiv_symm f g x
  rw [← Presheaf.stalkPushforwardIso_hom hf] at h
  -- `Iso.isIso_hom` is not found by instance search: the stalk is that of the presheaf of the
  -- sheaf pushforward, which is the presheaf pushforward only by unfolding
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (Iso.isIso_hom _) h

/-- For an inducing map `f : X ⟶ Y`, the isomorphism `f^* F ≅ G` given by a morphism
`g : F ⟶ f_* G` that induces isomorphisms on the stalks at the points `f x` of the range of `f`:
its forward map is the morphism that the adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction`
attaches to `g` (`pullbackIsoOfIsIsoStalkFunctorMap_hom`). It is
`pullbackIsoOfIsIsoStalkFunctorMapCompStalkPushforward`, whose hypothesis holds here since
`TopCat.Presheaf.stalkPushforward` is an isomorphism for an inducing map. -/
noncomputable def pullbackIsoOfIsIsoStalkFunctorMap {f : X ⟶ Y} (hf : IsInducing f)
    {F : Y.Sheaf A} {G : X.Sheaf A} (g : F ⟶ (pushforward A f).obj G)
    (hg : ∀ x : X, IsIso ((Presheaf.stalkFunctor A (f x)).map g.hom)) :
    (pullback A f).obj F ≅ G :=
  pullbackIsoOfIsIsoStalkFunctorMapCompStalkPushforward f g fun x ↦
    IsIso.comp_isIso' (hg x)
      (Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing A hf G.presheaf x)

/-- The forward map of `pullbackIsoOfIsIsoStalkFunctorMap hf g hg` is the morphism that the
adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction` attaches to `g`. -/
theorem pullbackIsoOfIsIsoStalkFunctorMap_hom {f : X ⟶ Y} (hf : IsInducing f) {F : Y.Sheaf A}
    {G : X.Sheaf A} (g : F ⟶ (pushforward A f).obj G)
    (hg : ∀ x : X, IsIso ((Presheaf.stalkFunctor A (f x)).map g.hom)) :
    (pullbackIsoOfIsIsoStalkFunctorMap hf g hg).hom =
      ((pullbackPushforwardAdjunction A f).homEquiv F G).symm g :=
  (rfl)

/-- Through `stalkPullbackIso`, the forward map of `pullbackIsoOfIsIsoStalkFunctorMap hf g hg`
sends the germ at `f x` of a section `s` of `F` over `U` to the germ at `x` of the section `g s`
of `G` over `f⁻¹ U`. -/
theorem germ_stalkPullbackIso_hom_stalkFunctor_map_pullbackIsoOfIsIsoStalkFunctorMap_hom
    {f : X ⟶ Y} (hf : IsInducing f) {F : Y.Sheaf A} {G : X.Sheaf A}
    (g : F ⟶ (pushforward A f).obj G)
    (hg : ∀ x : X, IsIso ((Presheaf.stalkFunctor A (f x)).map g.hom)) (x : X) (U : Opens Y)
    (hx : f x ∈ U) :
    F.presheaf.germ U (f x) hx ≫ (stalkPullbackIso _ f F x).hom ≫
        (Presheaf.stalkFunctor A x).map (pullbackIsoOfIsIsoStalkFunctorMap hf g hg).hom.hom =
      g.hom.app (op U) ≫ G.presheaf.germ ((Opens.map f).obj U) x (Opens.mem_map.2 hx) := by
  rw [pullbackIsoOfIsIsoStalkFunctorMap_hom]
  exact germ_stalkPullbackIso_hom_stalkFunctor_map_homEquiv_symm f g x U hx

/-- The germ lemma
`TopCat.Sheaf.germ_stalkPullbackIso_hom_stalkFunctor_map_pullbackIsoOfIsIsoStalkFunctorMap_hom`
followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`, for the reason given at
-- `germ_stalkPullbackIso_hom_stalkFunctor_map_homEquiv_symm_assoc`.
theorem germ_stalkPullbackIso_hom_stalkFunctor_map_pullbackIsoOfIsIsoStalkFunctorMap_hom_assoc
    {f : X ⟶ Y} (hf : IsInducing f) {F : Y.Sheaf A} {G : X.Sheaf A}
    (g : F ⟶ (pushforward A f).obj G)
    (hg : ∀ x : X, IsIso ((Presheaf.stalkFunctor A (f x)).map g.hom)) (x : X) (U : Opens Y)
    (hx : f x ∈ U) {W : A} (h : G.presheaf.stalk x ⟶ W) :
    F.presheaf.germ U (f x) hx ≫ (stalkPullbackIso _ f F x).hom ≫
        (Presheaf.stalkFunctor A x).map (pullbackIsoOfIsIsoStalkFunctorMap hf g hg).hom.hom ≫ h =
      g.hom.app (op U) ≫ G.presheaf.germ ((Opens.map f).obj U) x (Opens.mem_map.2 hx) ≫ h := by
  rw [pullbackIsoOfIsIsoStalkFunctorMap_hom]
  exact germ_stalkPullbackIso_hom_stalkFunctor_map_homEquiv_symm_assoc f g x U hx h

/-- The forward map of `pullbackIsoOfIsIsoStalkFunctorMap hf g hg` acts on the stalks at `x` as
`g` does on the stalks at `f x`: through the inverse of `stalkPullbackIso` on the source and
`TopCat.Presheaf.stalkPushforwardIso` on the target. -/
theorem stalkFunctor_map_pullbackIsoOfIsIsoStalkFunctorMap_hom {f : X ⟶ Y} (hf : IsInducing f)
    {F : Y.Sheaf A} {G : X.Sheaf A} (g : F ⟶ (pushforward A f).obj G)
    (hg : ∀ x : X, IsIso ((Presheaf.stalkFunctor A (f x)).map g.hom)) (x : X) :
    (Presheaf.stalkFunctor A x).map (pullbackIsoOfIsIsoStalkFunctorMap hf g hg).hom.hom =
      (stalkPullbackIso _ f F x).inv ≫ (Presheaf.stalkFunctor A (f x)).map g.hom ≫
        (Presheaf.stalkPushforwardIso hf G.presheaf x).hom := by
  rw [pullbackIsoOfIsIsoStalkFunctorMap_hom]
  exact stalkFunctor_map_homEquiv_symm hf g x

/-- `TopCat.Sheaf.stalkFunctor_map_pullbackIsoOfIsIsoStalkFunctorMap_hom` followed by a further
morphism `h`. -/
-- Written out, not generated by `@[reassoc]`, for the reason given at
-- `stalkFunctor_map_homEquiv_symm_assoc`.
theorem stalkFunctor_map_pullbackIsoOfIsIsoStalkFunctorMap_hom_assoc {f : X ⟶ Y}
    (hf : IsInducing f) {F : Y.Sheaf A} {G : X.Sheaf A} (g : F ⟶ (pushforward A f).obj G)
    (hg : ∀ x : X, IsIso ((Presheaf.stalkFunctor A (f x)).map g.hom)) (x : X) {W : A}
    (h : G.presheaf.stalk x ⟶ W) :
    (Presheaf.stalkFunctor A x).map (pullbackIsoOfIsIsoStalkFunctorMap hf g hg).hom.hom ≫ h =
      (stalkPullbackIso _ f F x).inv ≫ (Presheaf.stalkFunctor A (f x)).map g.hom ≫
        (Presheaf.stalkPushforwardIso hf G.presheaf x).hom ≫ h := by
  rw [pullbackIsoOfIsIsoStalkFunctorMap_hom]
  exact stalkFunctor_map_homEquiv_symm_assoc hf g x h

include FA CA in
/-- Two morphisms of sheaves with values in a concrete category, whose forgetful functor preserves
limits and filtered colimits and reflects isomorphisms, are equal if their maps on the stalks at
every point are. -/
theorem hom_ext_of_stalkFunctor_map {F G : X.Sheaf A} {f g : F ⟶ G}
    (h : ∀ x : X, (Presheaf.stalkFunctor A x).map f.hom = (Presheaf.stalkFunctor A x).map g.hom) :
    f = g := by
  ext U : 3
  refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  exact Presheaf.section_ext G U.unop _ _ fun x hx ↦ by
    rw [← Presheaf.stalkFunctor_map_germ_apply, ← Presheaf.stalkFunctor_map_germ_apply, h]

include FA CA in
/-- For sheaves with values in a concrete category as in `hom_ext_of_stalkFunctor_map`, with zero
morphisms, a composite `f ≫ g` of morphisms of sheaves is zero if at every point the stalk of the
source of `f` or the stalk of the target of `g` is zero. -/
theorem comp_eq_zero_of_isZero_stalk [HasZeroMorphisms A] {F G H : X.Sheaf A} (f : F ⟶ G)
    (g : G ⟶ H) (h : ∀ x : X, IsZero (F.presheaf.stalk x) ∨ IsZero (H.presheaf.stalk x)) :
    f ≫ g = 0 := by
  refine hom_ext_of_stalkFunctor_map fun x ↦ ?_
  rcases h x with h | h
  · exact h.eq_of_src _ _
  · exact h.eq_of_tgt _ _

include FA CA in
/-- Two morphisms of sheaves `F ⟶ f_* G` into the pushforward along a continuous map `f : X ⟶ Y`,
with values in a concrete category as in `hom_ext_of_stalkFunctor_map`, are equal if their maps
on the stalks at the points `f x` of the range of `f` are: the morphisms `f^* F ⟶ G` that the
adjunction `pullbackPushforwardAdjunction` attaches to them then agree on every stalk. -/
theorem hom_ext_pushforward_of_stalkFunctor_map {f : X ⟶ Y} {F : Y.Sheaf A} {G : X.Sheaf A}
    {g₁ g₂ : F ⟶ (pushforward A f).obj G}
    (h : ∀ x : X, (Presheaf.stalkFunctor A (f x)).map g₁.hom =
      (Presheaf.stalkFunctor A (f x)).map g₂.hom) :
    g₁ = g₂ := by
  refine ((pullbackPushforwardAdjunction A f).homEquiv F G).symm.injective
    (hom_ext_of_stalkFunctor_map fun x ↦ ?_)
  rw [stalkFunctor_map_homEquiv_symm_eq_stalkPushforward,
    stalkFunctor_map_homEquiv_symm_eq_stalkPushforward, h]

include FA CA in
/-- Two morphisms of sheaves `F ⟶ f_* G` into the pushforward along a continuous map `f : X ⟶ Y`,
with values in a concrete category as in `hom_ext_of_stalkFunctor_map`, are equal if their
pullbacks along a continuous map `j : Z ⟶ Y` whose range contains that of `f` are equal: at a
point `f x = j z`, the map of each on the stalk at `f x` is that of its pullback on the stalk at
`z`, up to `stalkPullbackIso`, so `hom_ext_pushforward_of_stalkFunctor_map` applies. -/
theorem hom_ext_pushforward_of_pullback_map {Z : TopCat.{v}} {f : X ⟶ Y} (j : Z ⟶ Y)
    (hj : Set.range f ⊆ Set.range j) {F : Y.Sheaf A} {G : X.Sheaf A}
    {g₁ g₂ : F ⟶ (pushforward A f).obj G} (h : (pullback A j).map g₁ = (pullback A j).map g₂) :
    g₁ = g₂ :=
  hom_ext_pushforward_of_stalkFunctor_map fun x ↦ by
    obtain ⟨z, hz⟩ := hj ⟨x, rfl⟩
    rw [← hz]
    exact stalkFunctor_map_eq_of_pullback_map_eq j h z

include FA CA in
/-- The pullbacks along a family of continuous maps `q i : Z i ⟶ X` whose ranges cover `X` are
jointly faithful: two morphisms of sheaves on `X`, with values in a concrete category as in
`hom_ext_of_stalkFunctor_map`, are equal if their pullbacks along every `q i` are. The stalk of
the pullback along `q i` at `z` is the stalk at `q i z` (`stalkPullbackIso`), and every point of
`X` is such a `q i z`. -/
theorem jointlyFaithful_pullback {ι : Type*} {Z : ι → TopCat.{v}} (q : ∀ i, Z i ⟶ X)
    (hq : ∀ x : X, ∃ i, ∃ z : Z i, q i z = x) :
    JointlyFaithful fun i ↦ pullback A (q i) where
  map_injective {F G f g} h := hom_ext_of_stalkFunctor_map fun x ↦ by
    obtain ⟨i, z, rfl⟩ := hq x
    exact stalkFunctor_map_eq_of_pullback_map_eq (q i) (h i) z

include FA CA in
/-- The pullbacks along a family of continuous maps `q i : Z i ⟶ X` whose ranges cover `X`
jointly reflect isomorphisms: a morphism of sheaves on `X`, with values in a concrete category as
in `hom_ext_of_stalkFunctor_map`, is an isomorphism if its pullback along every `q i` is. Its map
on the stalks at `q i z` is that of its pullback at `z`, up to `stalkPullbackIso`, and Mathlib's
`TopCat.Presheaf.isIso_of_stalkFunctor_map_iso` applies. -/
theorem jointlyReflectIsomorphisms_pullback {ι : Type*} {Z : ι → TopCat.{v}}
    (q : ∀ i, Z i ⟶ X) (hq : ∀ x : X, ∃ i, ∃ z : Z i, q i z = x) :
    JointlyReflectIsomorphisms fun i ↦ pullback A (q i) where
  isIso {F G} f _ := by
    have (x : X) : IsIso ((Presheaf.stalkFunctor A x).map f.hom) := by
      obtain ⟨i, z, rfl⟩ := hq x
      exact IsIso.of_isIso_fac_right (stalkPullbackIso_hom_naturality (q i) f z)
    exact Presheaf.isIso_of_stalkFunctor_map_iso f

/-- The map on stalks at `x` of `eqToHom` between equal sheaves `F = G` is `eqToHom` of the induced
equality of the stalks. -/
theorem stalkFunctor_map_eqToHom_hom {C : Type u} [Category.{v} C] [HasColimits.{v} C]
    {F G : X.Sheaf C} (h : F = G) (x : X) :
    (Presheaf.stalkFunctor C x).map (eqToHom h).hom =
      eqToHom (congrArg (fun F : X.Sheaf C ↦ F.presheaf.stalk x) h) := by
  subst h
  simp

section Concrete

variable {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type v}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{v} C FC] [HasColimits.{v} C]

/-- For sheaves with values in a concrete category, the map on stalks at `x` of a composite
`a ≫ b` of morphisms of sheaves sends an element `s` of the stalk of the source to the image under
the stalk map of `b` of the image of `s` under the stalk map of `a`. Rewriting with it repeatedly
reads the stalk map of a composite of several morphisms one step at a time. -/
theorem stalkFunctor_map_comp_hom_apply {F G H : X.Sheaf C} (a : F ⟶ G) (b : G ⟶ H) (x : X)
    (s : ToType ((Presheaf.stalkFunctor C x).obj F.presheaf)) :
    (Presheaf.stalkFunctor C x).map (a ≫ b).hom s =
      (Presheaf.stalkFunctor C x).map b.hom ((Presheaf.stalkFunctor C x).map a.hom s) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, ConcreteCategory.comp_apply]

end Concrete

section Zero

variable {C : Type u} [Category.{v} C] [HasColimits.{v} C] [HasZeroMorphisms C]
  {X Y : TopCat.{v}}

/-- The stalk of a pushforward `f_* F` vanishes at every point outside the closure of the range
of `f`: such a point has an open neighbourhood whose preimage is empty, where the sections of
`f_* F` form a terminal, hence zero, object.

This generalizes Tau Ceti's `TauCeti.Topology.isZero_stalk_pushforward_of_notMem_closure_range`
from sheaves of abelian groups to sheaves with values in any category with colimits and zero
morphisms; the proof follows it, read on morphisms out of the stalk. -/
theorem isZero_stalk_pushforward_of_notMem_closure_range (f : X ⟶ Y) (F : X.Sheaf C) {y : Y}
    (hy : y ∉ closure (Set.range f)) :
    IsZero (((pushforward C f).obj F).presheaf.stalk y) := by
  let V : Opens Y := ⟨(closure (Set.range f))ᶜ, isClosed_closure.isOpen_compl⟩
  rw [IsZero.iff_id_eq_zero]
  refine Presheaf.stalk_hom_ext _ fun U hyU ↦ ?_
  have hUV : (Opens.map f).obj (U ⊓ V) = ⊥ := by
    ext x
    exact iff_false_intro fun hx ↦ hx.2 (subset_closure (Set.mem_range_self x))
  have hZ : IsZero (((pushforward C f).obj F).presheaf.obj (op (U ⊓ V))) :=
    (F.isTerminalOfEqEmpty hUV).isZero
  rw [← Presheaf.germ_res _ (homOfLE inf_le_left : U ⊓ V ⟶ U) y (show y ∈ U ⊓ V from ⟨hyU, hy⟩),
    Category.assoc, Category.assoc,
    hZ.eq_of_src (Presheaf.germ _ _ _ _ ≫ 𝟙 _) (Presheaf.germ _ _ _ _ ≫ 0)]

/-- The stalk of a pushforward `f_* F` vanishes at every point outside the range of `f` when that
range is closed. -/
theorem isZero_stalk_pushforward_of_isClosed_range (f : X ⟶ Y) (hf : IsClosed (Set.range f))
    (F : X.Sheaf C) {y : Y} (hy : y ∉ Set.range f) :
    IsZero (((pushforward C f).obj F).presheaf.stalk y) :=
  isZero_stalk_pushforward_of_notMem_closure_range f F (by rwa [hf.closure_eq])

/-- The stalk of the pushforward `i_* F` along the inclusion `i` of a closed set `s` vanishes at
every point outside `s`. -/
theorem isZero_stalk_pushforward_subtypeVal_of_isClosed {s : Set X} (hs : IsClosed s)
    (F : (TopCat.of s).Sheaf C) {x : X} (hx : x ∉ s) :
    IsZero (((pushforward C (ofHom (ContinuousMap.subtypeVal s))).obj F).presheaf.stalk x) := by
  have hr : Set.range (ofHom (ContinuousMap.subtypeVal s)) = s := by ext; simp
  exact isZero_stalk_pushforward_of_isClosed_range _ (by rwa [hr]) F (by rwa [hr])

end Zero

section ConcreteZero

variable {C : Type u} [Category.{v} C] [HasColimits.{v} C] {X Y : TopCat.{v}}

/-- For a closed map `f`, the stalk of a pushforward `f_* F` at `y` vanishes once the stalks of `F`
vanish at every point of the fibre `f⁻¹ y`. Here `F` is a sheaf with values in a concrete category
with limits, colimits and zero morphisms, whose forgetful functor preserves limits and filtered
colimits and reflects isomorphisms, such as modules over a ring. By Tau Ceti's
`TopCat.Presheaf.fiberStalkMap_injective`, the stalk of `f_* F` at `y` maps by a monomorphism into
the product of the stalks of `F` along the fibre, and that product is zero. -/
theorem isZero_stalk_pushforward_of_isClosedMap {FC : C → C → Type*} {CC : C → Type v}
    [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{v} C FC] [HasLimits.{v} C]
    [PreservesFilteredColimits (CategoryTheory.forget C)]
    [PreservesLimits (CategoryTheory.forget C)]
    [(CategoryTheory.forget C).ReflectsIsomorphisms] [HasZeroMorphisms C]
    (f : X ⟶ Y) (hf : IsClosedMap f) (F : X.Sheaf C) {y : Y}
    (hF : ∀ x, f x = y → IsZero (F.presheaf.stalk x)) :
    IsZero (((pushforward C f).obj F).presheaf.stalk y) := by
  have hP : IsZero (∏ᶜ fun x : { x : X // f x = y } ↦ F.presheaf.stalk x.val) :=
    (IsZero.iff_id_eq_zero _).2
      (Pi.hom_ext _ _ fun x ↦ (hF x.val x.property).eq_of_tgt _ _)
  have := ConcreteCategory.mono_of_injective _ (Presheaf.fiberStalkMap_injective F hf y)
  exact (IsZero.iff_id_eq_zero _).2 ((cancel_mono (Presheaf.fiberStalkMap C f F.presheaf y)).1
    (hP.eq_of_tgt _ _))

end ConcreteZero

end TopCat.Sheaf

end
