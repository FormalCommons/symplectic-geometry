/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import SymplecticGeometry.Topology.Category.TopCat.Invariant
public import SymplecticGeometry.Topology.Category.TopCat.Opens
public import SymplecticGeometry.Topology.Sheaves.SheafCondition.Sites
public import TauCeti.Topology.Homeomorph.Congr

/-!
# Restricting an action by homeomorphisms to an invariant subset

Let a group `G` act on a space `Y` by homeomorphisms, through `ρ : G →* (Y ≃ₜ Y)`, and let
`Z ⊆ Y` be a subset that every `ρ g` maps into itself. Since `ρ g⁻¹` maps `Z` into itself too,
`ρ g` restricts to a homeomorphism of `Z`, and these restrictions form an action of `G` on `Z`
by homeomorphisms. It is built with Mathlib's `Homeomorph.subtype`.

## Main definitions

* `MonoidHom.restrictHomeomorph`: the action `G →* (Z ≃ₜ Z)`, with
  `MonoidHom.restrictHomeomorph_apply_coe`; a point of `Z` is fixed by `g` for it if and only if
  it is fixed by `ρ g` (`MonoidHom.restrictHomeomorph_apply_eq_self_iff`). It is jointly
  continuous when the action on `Y` is (`MonoidHom.continuous_restrictHomeomorph`).
* `MonoidHom.restrictHomeomorphSetLike`: the same action for the underlying set of a `SetLike`
  object `s`, such as a `SubMulAction`, typed as an action on `↥s`, so that its lemmas apply to the
  points of `↥s`.
* `MonoidHom.pullbackHomeomorph`: the action `G →* (X ≃ₜ X)` pulled back along an embedding
  `e : X → Y` whose range every `ρ g` maps into itself: the restriction to `range e`, moved to `X`
  by Tau Ceti's conjugation `Homeomorph.homeoCongr` along `X ≃ₜ range e`. The embedding is
  equivariant for it (`MonoidHom.apply_pullbackHomeomorph_apply`), and it is jointly continuous
  when the action on `Y` is (`MonoidHom.continuous_pullbackHomeomorph`).
* `TopCat.restrictAction`: the same action, for `Y : TopCat`, typed as an action on the object
  `TopCat.of Z`, so that it can be passed where an action on an object of `TopCat` is expected.
  A point of `Z` is fixed by `g` for it if and only if it is fixed by `ρ g`
  (`TopCat.restrictAction_apply_eq_self_iff`). The inclusion
  `TopCat.ofHom (ContinuousMap.subtypeVal Z)` is equivariant for it
  (`TopCat.ofHom_subtypeVal_restrictAction`), and `Homeomorph.setCongr` of an equality of
  invariant subsets intertwines the restricted actions (`TopCat.setCongr_restrictAction`).

## Main results

* `TopCat.restrictPreimage_restrictAction_apply`: if `q ∘ ρ g = q` for every `g`, each `ρ g`
  maps the preimage under `q` of an open into itself (`TopCat.mapsTo_map_obj_of_apply_eq`, in
  `SymplecticGeometry/Topology/Category/TopCat/Invariant.lean`), and the restriction of `q` to
  such a preimage is invariant under the restricted action;
  `TopCat.restrictAction_comp_apply_of_comm`: a map `Z → Z'` of invariant subsets that lies over
  a map `Y → Y'` equivariant along a hom of groups is equivariant for the restricted actions;
  `TopCat.restrictPreimage_restrictAction_comp_apply`: in particular, so is the restriction
  `p ⁻¹' Z → Z` of such a map `p`; and
  `TopCat.exists_restrictAction_eq_of_restrictPreimage_apply_eq`: if the fibres of `p` are
  orbits of the kernel of that hom, so are those of its restriction.

## Restriction to an open

* `TopologicalSpace.Opens.restrictAction`: for an open `V` of `Y` that each `ρ g` maps into
  itself, the restricted action typed as an action on `TopCat.of V`, the carrier of the open, which
  is the source of `TopologicalSpace.Opens.ofHomVal` and of
  `TopologicalSpace.Opens.ofHomRestrictPreimage`. The inclusion `V.ofHomVal` is equivariant for it
  (`TopologicalSpace.Opens.ofHomVal_restrictAction`), and for an invariant `q`, the restriction
  `U.ofHomRestrictPreimage q` of `q` to the preimage of an open `U` is invariant
  (`TopologicalSpace.Opens.ofHomRestrictPreimage_restrictAction_apply`).
* `TopologicalSpace.Opens.restrictAction_comp_apply_of_comm`,
  `TopologicalSpace.Opens.ofHomRestrictPreimage_restrictAction_comp_apply` and
  `TopologicalSpace.Opens.exists_restrictAction_eq_of_ofHomRestrictPreimage_apply_eq`: the
  results `TopCat.restrictAction_comp_apply_of_comm`,
  `TopCat.restrictPreimage_restrictAction_comp_apply` and
  `TopCat.exists_restrictAction_eq_of_restrictPreimage_apply_eq` for these actions on opens, with
  the inclusions written `Opens.ofHomVal` and the restriction of `p` to the preimage of an open
  `V` written `V.ofHomRestrictPreimage p`. The square of this restriction, `p` and the inclusions
  is `TopologicalSpace.Opens.ofHomVal_comp_eq_ofHomRestrictPreimage_comp`.
-/

public section

namespace MonoidHom

variable {G : Type*} [Group G] {Y : Type*} [TopologicalSpace Y]

/-- The action of a group `G` on a subset `Z` of `Y` that each `ρ g` maps into itself: on `Z`,
`g` acts by the restriction of `ρ g`, a homeomorphism of `Z` with inverse the restriction of
`ρ g⁻¹`. -/
def restrictHomeomorph (ρ : G →* (Y ≃ₜ Y)) (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) :
    G →* (Z ≃ₜ Z) where
  toFun g := (ρ g).subtype fun y ↦ ⟨fun hy ↦ hZ g hy, fun hy ↦ by
    simpa [← Homeomorph.mul_apply, ← map_mul] using hZ g⁻¹ hy⟩
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

@[simp]
theorem restrictHomeomorph_apply_coe (ρ : G →* (Y ≃ₜ Y)) (Z : Set Y)
    (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) (g : G) (z : Z) :
    (ρ.restrictHomeomorph Z hZ g z : Y) = ρ g z := (rfl)

/-- A point `z` of `Z` is fixed by `g` acting through `ρ.restrictHomeomorph Z hZ` if and only if
it is fixed by `ρ g` acting on `Y`. -/
@[simp]
theorem restrictHomeomorph_apply_eq_self_iff {ρ : G →* (Y ≃ₜ Y)} {Z : Set Y}
    {hZ : ∀ g, Set.MapsTo (ρ g) Z Z} {g : G} {z : Z} :
    ρ.restrictHomeomorph Z hZ g z = z ↔ ρ g z = z := by
  rw [Subtype.ext_iff, restrictHomeomorph_apply_coe]

/-- The restriction of a jointly continuous action to an invariant subset is jointly
continuous. -/
theorem continuous_restrictHomeomorph [TopologicalSpace G] {ρ : G →* (Y ≃ₜ Y)}
    (hρ : Continuous fun q : G × Y ↦ ρ q.1 q.2) (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) :
    Continuous fun q : G × Z ↦ ρ.restrictHomeomorph Z hZ q.1 q.2 := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, restrictHomeomorph_apply_coe]
  exact hρ.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))

/-- The action `MonoidHom.restrictHomeomorph` of `G` on the underlying set of a `SetLike` object
`s` of `Y`, such as a `SubMulAction`, that each `ρ g` maps into itself, as an action on `↥s`. It
has the same value as `ρ.restrictHomeomorph s hs`, an action on `↥(s : Set Y)`; only the stated
type differs. With this type, `MonoidHom.restrictHomeomorphSetLike_apply_coe` applies to the
points of `↥s`, which `simp` does not match with the points of `↥(s : Set Y)`. -/
def restrictHomeomorphSetLike {S : Type*} [SetLike S Y] (ρ : G →* (Y ≃ₜ Y)) (s : S)
    (hs : ∀ g, Set.MapsTo (ρ g) s s) : G →* (s ≃ₜ s) :=
  ρ.restrictHomeomorph s hs

theorem restrictHomeomorphSetLike_def {S : Type*} [SetLike S Y] (ρ : G →* (Y ≃ₜ Y)) (s : S)
    (hs : ∀ g, Set.MapsTo (ρ g) s s) :
    ρ.restrictHomeomorphSetLike s hs = ρ.restrictHomeomorph s hs :=
  (rfl)

@[simp]
theorem restrictHomeomorphSetLike_apply_coe {S : Type*} [SetLike S Y] (ρ : G →* (Y ≃ₜ Y))
    (s : S) (hs : ∀ g, Set.MapsTo (ρ g) s s) (g : G) (z : s) :
    (ρ.restrictHomeomorphSetLike s hs g z : Y) = ρ g z := (rfl)

/-- The restriction of a jointly continuous action to an invariant `SetLike` object is jointly
continuous. -/
theorem continuous_restrictHomeomorphSetLike [TopologicalSpace G] {S : Type*} [SetLike S Y]
    {ρ : G →* (Y ≃ₜ Y)} (hρ : Continuous fun q : G × Y ↦ ρ q.1 q.2) (s : S)
    (hs : ∀ g, Set.MapsTo (ρ g) s s) :
    Continuous fun q : G × s ↦ ρ.restrictHomeomorphSetLike s hs q.1 q.2 := by
  rw [restrictHomeomorphSetLike_def]
  -- `↥s` and `↥(s : Set Y)` agree up to unfolding the membership in `s`.
  exact continuous_restrictHomeomorph hρ s hs

/-- The action of `G` on `X` pulled back along an embedding `e : X → Y` whose range each `ρ g`
maps into itself: `g` acts on `X` by the restriction of `ρ g` to `range e`, moved to `X` by the
homeomorphism `X ≃ₜ range e` that `e` gives. The embedding `e` is equivariant for it
(`MonoidHom.apply_pullbackHomeomorph_apply`). -/
noncomputable def pullbackHomeomorph {X : Type*} [TopologicalSpace X] (ρ : G →* (Y ≃ₜ Y))
    {e : X → Y} (he : Topology.IsEmbedding e)
    (h : ∀ g, Set.MapsTo (ρ g) (Set.range e) (Set.range e)) : G →* (X ≃ₜ X) :=
  (Homeomorph.homeoCongr he.toHomeomorph.symm).toMonoidHom.comp (ρ.restrictHomeomorph _ h)

theorem pullbackHomeomorph_def {X : Type*} [TopologicalSpace X] (ρ : G →* (Y ≃ₜ Y))
    {e : X → Y} (he : Topology.IsEmbedding e)
    (h : ∀ g, Set.MapsTo (ρ g) (Set.range e) (Set.range e)) :
    ρ.pullbackHomeomorph he h =
      (Homeomorph.homeoCongr he.toHomeomorph.symm).toMonoidHom.comp
        (ρ.restrictHomeomorph _ h) :=
  (rfl)

/-- The embedding `e` is equivariant for the pulled back action: `e (g • x) = ρ g (e x)`. -/
theorem apply_pullbackHomeomorph_apply {X : Type*} [TopologicalSpace X] (ρ : G →* (Y ≃ₜ Y))
    {e : X → Y} (he : Topology.IsEmbedding e)
    (h : ∀ g, Set.MapsTo (ρ g) (Set.range e) (Set.range e)) (g : G) (x : X) :
    e (ρ.pullbackHomeomorph he h g x) = ρ g (e x) := by
  rw [← he.toHomeomorph_apply_coe]
  simp [pullbackHomeomorph_def, Homeomorph.homeoCongr_apply_apply]

/-- The pull-back of a jointly continuous action along an embedding is jointly continuous. -/
theorem continuous_pullbackHomeomorph [TopologicalSpace G] {X : Type*} [TopologicalSpace X]
    {ρ : G →* (Y ≃ₜ Y)} (hρ : Continuous fun q : G × Y ↦ ρ q.1 q.2) {e : X → Y}
    (he : Topology.IsEmbedding e) (h : ∀ g, Set.MapsTo (ρ g) (Set.range e) (Set.range e)) :
    Continuous fun q : G × X ↦ ρ.pullbackHomeomorph he h q.1 q.2 := by
  refine he.continuous_iff.2 ?_
  simp only [Function.comp_def, apply_pullbackHomeomorph_apply]
  exact hρ.comp (continuous_fst.prodMk (he.continuous.comp continuous_snd))

end MonoidHom

namespace TopCat

universe u

variable {G : Type*} [Group G] {Y : TopCat.{u}}

/-- The action `MonoidHom.restrictHomeomorph` of `G` on a subset `Z` of `Y` that each `ρ g` maps
into itself, as an action on the object `TopCat.of Z` of `TopCat`. The two have the same value;
only the stated type differs. With this type, the action can be given where an action on an object
of `TopCat` is expected, such as in statements about sheaves on `TopCat.of Z`. -/
def restrictAction (ρ : G →* (Y ≃ₜ Y)) (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) :
    G →* (TopCat.of Z ≃ₜ TopCat.of Z) :=
  ρ.restrictHomeomorph Z hZ

theorem restrictAction_def (ρ : G →* (Y ≃ₜ Y)) (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) :
    restrictAction ρ Z hZ = ρ.restrictHomeomorph Z hZ :=
  (rfl)

-- Not `@[simp]`: the types in this left-hand side contain `(TopCat.of Z).carrier`, which simp
-- reduces to `Z` in the goal but not when it indexes a lemma, so it never matches.
theorem restrictAction_apply_coe (ρ : G →* (Y ≃ₜ Y)) (Z : Set Y)
    (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) (g : G) (z : TopCat.of Z) :
    (restrictAction ρ Z hZ g z : Y) = ρ g z := (rfl)

/-- A point `z` of `Z` is fixed by `g` acting through `restrictAction ρ Z hZ` if and only if it is
fixed by `ρ g` acting on `Y`. -/
-- Not `@[simp]`, for the same reason as `restrictAction_apply_coe`.
theorem restrictAction_apply_eq_self_iff {ρ : G →* (Y ≃ₜ Y)} {Z : Set Y}
    {hZ : ∀ g, Set.MapsTo (ρ g) Z Z} {g : G} {z : TopCat.of Z} :
    restrictAction ρ Z hZ g z = z ↔ ρ g z = z := by
  rw [Subtype.ext_iff, restrictAction_apply_coe]

/-- The inclusion of `Z` into `Y` is equivariant for `restrictAction ρ Z hZ` and `ρ`. -/
theorem ofHom_subtypeVal_restrictAction (ρ : G →* (Y ≃ₜ Y)) (Z : Set Y)
    (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) (g : G) (z : TopCat.of Z) :
    ofHom (ContinuousMap.subtypeVal Z) (restrictAction ρ Z hZ g z) =
      ρ g (ofHom (ContinuousMap.subtypeVal Z) z) := (rfl)

/-- For an equality `Z = Z'` of subsets that each `ρ g` maps into themselves, the homeomorphism
`Homeomorph.setCongr` of `Z` with `Z'` intertwines the restricted actions. -/
theorem setCongr_restrictAction {ρ : G →* (Y ≃ₜ Y)} {Z Z' : Set Y} (h : Z = Z')
    (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) (hZ' : ∀ g, Set.MapsTo (ρ g) Z' Z') (g : G)
    (z : TopCat.of Z) :
    Homeomorph.setCongr h (restrictAction ρ Z hZ g z) =
      restrictAction ρ Z' hZ' g (Homeomorph.setCongr h z) :=
  Subtype.ext (rfl)

open TopologicalSpace

/-- If `q ∘ ρ g = q` for every `g`, then the restriction `q⁻¹ U → U` of `q` to the preimage of an
open `U` of `X` is invariant under the restricted action of `G` on `q⁻¹ U`. -/
theorem restrictPreimage_restrictAction_apply {X : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} (q : Y ⟶ X)
    (hq : ∀ g y, q (ρ g y) = q y) (U : Opens X) (g : G) (w : TopCat.of ((Opens.map q).obj U)) :
    U.ofHomRestrictPreimage q (restrictAction ρ _ (mapsTo_map_obj_of_apply_eq q hq U) g w) =
      U.ofHomRestrictPreimage q w :=
  Subtype.ext ((congrArg q (restrictAction_apply_coe ρ _ _ g w)).trans (hq g w))

open CategoryTheory in
/-- If `p : Y ⟶ Y'` is equivariant along `π : G →* G'`, each `ρ g` maps `Z ⊆ Y` into itself and each
`ρ' g'` maps `Z' ⊆ Y'` into itself, then a map `q : Z → Z'` that lies over `p`, in the sense that
the square `w` of `q`, `p` and the inclusions commutes, is equivariant along `π` for the
restricted actions. -/
theorem restrictAction_comp_apply_of_comm {G' : Type*} [Group G'] {Y' : TopCat.{u}}
    {ρ : G →* (Y ≃ₜ Y)} {ρ' : G' →* (Y' ≃ₜ Y')} {π : G →* G'} {p : Y ⟶ Y'}
    (hp : ∀ g y, p (ρ g y) = (ρ'.comp π) g (p y)) {Z : Set Y} (hZ : ∀ g, Set.MapsTo (ρ g) Z Z)
    {Z' : Set Y'} (hZ' : ∀ g, Set.MapsTo (ρ' g) Z' Z') {q : TopCat.of Z ⟶ TopCat.of Z'}
    (w : ofHom (ContinuousMap.subtypeVal Z) ≫ p = q ≫ ofHom (ContinuousMap.subtypeVal Z'))
    (g : G) (z : TopCat.of Z) :
    q (restrictAction ρ Z hZ g z) = ((restrictAction ρ' Z' hZ').comp π) g (q z) := by
  have hw (x : TopCat.of Z) : (q x : Y') = p x := (ConcreteCategory.congr_hom w x).symm
  refine Subtype.ext ?_
  rw [MonoidHom.comp_apply, restrictAction_apply_coe, hw, hw, restrictAction_apply_coe]
  exact hp g z

/-- If `p : Y ⟶ Y'` is equivariant along `π : G →* G'` and each `ρ' g'` maps a subset `Z` of `Y'`
into itself, then the restriction `p ⁻¹' Z → Z` of `p` is equivariant along `π` for the restricted
actions. -/
theorem restrictPreimage_restrictAction_comp_apply {G' : Type*} [Group G'] {Y' : TopCat.{u}}
    {ρ : G →* (Y ≃ₜ Y)} {ρ' : G' →* (Y' ≃ₜ Y')} {π : G →* G'} {p : Y ⟶ Y'}
    (hp : ∀ g y, p (ρ g y) = (ρ'.comp π) g (p y)) (Z : Set Y') (hZ : ∀ g, Set.MapsTo (ρ' g) Z Z)
    (g : G) (w : TopCat.of (p ⁻¹' Z)) :
    (ofHom (p.hom.restrictPreimage Z) : TopCat.of (p ⁻¹' Z) ⟶ TopCat.of Z)
        (restrictAction ρ _ (fun g ↦ Function.Semiconj.mapsTo_preimage (hp g) (hZ (π g))) g w) =
      ((restrictAction ρ' Z hZ).comp π) g
        ((ofHom (p.hom.restrictPreimage Z) : TopCat.of (p ⁻¹' Z) ⟶ TopCat.of Z) w) :=
  restrictAction_comp_apply_of_comm hp _ hZ rfl g w

/-- If each fibre of `p : Y ⟶ Y'` lies in an orbit of the kernel of a hom of groups `π`, then so
does each fibre of the restriction `p ⁻¹' Z → Z` of `p`, for the restricted action on `p ⁻¹' Z`. -/
theorem exists_restrictAction_eq_of_restrictPreimage_apply_eq {G' : Type*} [Group G']
    {Y' : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {π : G →* G'} {p : Y ⟶ Y'} (Z : Set Y')
    (hZ : ∀ g, Set.MapsTo (ρ g) (p ⁻¹' Z) (p ⁻¹' Z))
    (horb : ∀ y z, p y = p z → ∃ g : G, π g = 1 ∧ ρ g y = z) (y z : TopCat.of (p ⁻¹' Z))
    (h : (ofHom (p.hom.restrictPreimage Z) : TopCat.of (p ⁻¹' Z) ⟶ TopCat.of Z) y =
      (ofHom (p.hom.restrictPreimage Z) : TopCat.of (p ⁻¹' Z) ⟶ TopCat.of Z) z) :
    ∃ g : G, π g = 1 ∧ restrictAction ρ _ hZ g y = z := by
  obtain ⟨g, hg, hgz⟩ := horb y z (congrArg Subtype.val h)
  exact ⟨g, hg, Subtype.ext hgz⟩

end TopCat

namespace TopologicalSpace.Opens

universe u

variable {G : Type*} [Group G] {Y : TopCat.{u}}

/-- The action `MonoidHom.restrictHomeomorphSetLike` of `G` on an open `V` of `Y` that each `ρ g`
maps into itself, as an action on the object `TopCat.of V` of `TopCat`. This is the source of the
inclusion `V.ofHomVal` and, for `V = (Opens.map q).obj U`, of `U.ofHomRestrictPreimage q`, whereas
`TopCat.restrictAction ρ V hV` acts on `TopCat.of ↥(V : Set Y)`. -/
def restrictAction (ρ : G →* (Y ≃ₜ Y)) (V : Opens Y) (hV : ∀ g, Set.MapsTo (ρ g) V V) :
    G →* (TopCat.of V ≃ₜ TopCat.of V) :=
  ρ.restrictHomeomorphSetLike V hV

theorem restrictAction_def (ρ : G →* (Y ≃ₜ Y)) (V : Opens Y) (hV : ∀ g, Set.MapsTo (ρ g) V V) :
    V.restrictAction ρ hV = ρ.restrictHomeomorphSetLike V hV :=
  (rfl)

-- Not `@[simp]`, for the same reason as `TopCat.restrictAction_apply_coe`.
theorem restrictAction_apply_coe (ρ : G →* (Y ≃ₜ Y)) (V : Opens Y)
    (hV : ∀ g, Set.MapsTo (ρ g) V V) (g : G) (z : TopCat.of V) :
    (V.restrictAction ρ hV g z : Y) = ρ g z := (rfl)

/-- The inclusion `V.ofHomVal` of an open `V` into `Y` is equivariant for `V.restrictAction ρ hV`
and `ρ`. -/
theorem ofHomVal_restrictAction (ρ : G →* (Y ≃ₜ Y)) (V : Opens Y)
    (hV : ∀ g, Set.MapsTo (ρ g) V V) (g : G) (z : TopCat.of V) :
    V.ofHomVal (V.restrictAction ρ hV g z) = ρ g (V.ofHomVal z) := (rfl)

/-- If `q ∘ ρ g = q` for every `g`, then the restriction `U.ofHomRestrictPreimage q` of `q` to the
preimage of an open `U` of `X` is invariant under the restricted action of `G` on the open
`(Opens.map q).obj U`. -/
theorem ofHomRestrictPreimage_restrictAction_apply {X : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)}
    (q : Y ⟶ X) (hq : ∀ g y, q (ρ g y) = q y) (U : Opens X) (g : G)
    (w : TopCat.of ((Opens.map q).obj U)) :
    U.ofHomRestrictPreimage q
        (((Opens.map q).obj U).restrictAction ρ (TopCat.mapsTo_map_obj_of_apply_eq q hq U) g w) =
      U.ofHomRestrictPreimage q w :=
  Subtype.ext ((congrArg q (restrictAction_apply_coe ρ _ _ g w)).trans (hq g w))

open CategoryTheory in
/-- The inclusion of the preimage `(Opens.map f).obj U` of an open `U` of `X'` followed by
`f : X ⟶ X'` is the restriction `U.ofHomRestrictPreimage f` of `f` followed by the inclusion of
`U`. This is `TopologicalSpace.Opens.ofHomRestrictPreimage_comp_inclusion'`, read from right to
left, with the inclusions written `Opens.ofHomVal`, whose sources are those of
`Opens.restrictAction`. -/
theorem ofHomVal_comp_eq_ofHomRestrictPreimage_comp {X X' : TopCat.{u}} (f : X ⟶ X')
    (U : Opens X') :
    ((Opens.map f).obj U).ofHomVal ≫ f = U.ofHomRestrictPreimage f ≫ U.ofHomVal :=
  (rfl)

open CategoryTheory in
/-- If `p : Y ⟶ Y'` is equivariant along `π : G →* G'`, each `ρ g` maps an open `V` of `Y` into
itself and each `ρ' g'` maps an open `V'` of `Y'` into itself, then a map `q : V → V'` that lies
over `p`, in the sense that the square `w` of `q`, `p` and the inclusions commutes, is equivariant
along `π` for the restricted actions. -/
theorem restrictAction_comp_apply_of_comm {G' : Type*} [Group G'] {Y' : TopCat.{u}}
    {ρ : G →* (Y ≃ₜ Y)} {ρ' : G' →* (Y' ≃ₜ Y')} {π : G →* G'} {p : Y ⟶ Y'}
    (hp : ∀ g y, p (ρ g y) = (ρ'.comp π) g (p y)) {V : Opens Y} (hV : ∀ g, Set.MapsTo (ρ g) V V)
    {V' : Opens Y'} (hV' : ∀ g, Set.MapsTo (ρ' g) V' V') {q : TopCat.of V ⟶ TopCat.of V'}
    (w : V.ofHomVal ≫ p = q ≫ V'.ofHomVal) (g : G) (z : TopCat.of V) :
    q (V.restrictAction ρ hV g z) = ((V'.restrictAction ρ' hV').comp π) g (q z) := by
  have hw (x : TopCat.of V) : (q x : Y') = p x := (ConcreteCategory.congr_hom w x).symm
  refine Subtype.ext ?_
  rw [MonoidHom.comp_apply, restrictAction_apply_coe, hw, hw, restrictAction_apply_coe]
  exact hp g z

/-- If `p : Y ⟶ Y'` is equivariant along `π : G →* G'` and each `ρ' g'` maps an open `V` of `Y'`
into itself, then the restriction `V.ofHomRestrictPreimage p` of `p` to the preimage of `V` is
equivariant along `π` for the restricted actions. -/
theorem ofHomRestrictPreimage_restrictAction_comp_apply {G' : Type*} [Group G']
    {Y' : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {ρ' : G' →* (Y' ≃ₜ Y')} {π : G →* G'} {p : Y ⟶ Y'}
    (hp : ∀ g y, p (ρ g y) = (ρ'.comp π) g (p y)) (V : Opens Y')
    (hV : ∀ g, Set.MapsTo (ρ' g) V V) (g : G) (w : TopCat.of ((Opens.map p).obj V)) :
    V.ofHomRestrictPreimage p (((Opens.map p).obj V).restrictAction ρ
        (fun g ↦ Function.Semiconj.mapsTo_preimage (hp g) (hV (π g))) g w) =
      ((V.restrictAction ρ' hV).comp π) g (V.ofHomRestrictPreimage p w) :=
  restrictAction_comp_apply_of_comm hp _ hV (ofHomVal_comp_eq_ofHomRestrictPreimage_comp p V) g w

/-- If each fibre of `p : Y ⟶ Y'` lies in an orbit of the kernel of a hom of groups `π`, then so
does each fibre of the restriction `V.ofHomRestrictPreimage p` of `p` to the preimage of an open
`V` of `Y'`, for the restricted action on that preimage. -/
theorem exists_restrictAction_eq_of_ofHomRestrictPreimage_apply_eq {G' : Type*} [Group G']
    {Y' : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {π : G →* G'} {p : Y ⟶ Y'} (V : Opens Y')
    (hV : ∀ g, Set.MapsTo (ρ g) ((Opens.map p).obj V) ((Opens.map p).obj V))
    (horb : ∀ y z, p y = p z → ∃ g : G, π g = 1 ∧ ρ g y = z)
    (y z : TopCat.of ((Opens.map p).obj V))
    (h : V.ofHomRestrictPreimage p y = V.ofHomRestrictPreimage p z) :
    ∃ g : G, π g = 1 ∧ ((Opens.map p).obj V).restrictAction ρ hV g y = z := by
  obtain ⟨g, hg, hgz⟩ := horb y z (congrArg Subtype.val h)
  exact ⟨g, hg, Subtype.ext hgz⟩

end TopologicalSpace.Opens

end
