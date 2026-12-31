/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Sheaves.Stalks
public import SymplecticGeometry.Topology.Category.TopCat.IsIso
public import SymplecticGeometry.Topology.Sheaves.Pushforward

/-!
# Stalks of a pushforward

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

The stalks of a sheaf pullback, and the criteria that read morphisms of sheaves on stalks, are in
`SymplecticGeometry.Topology.Sheaves.Stalks.Basic`.

## Main declarations

* `TopCat.Presheaf.stalkPushforwardIso`: for an inducing map `f`, the isomorphism
  `(f_* F)_{f x} ≅ F_x`.
* `TopCat.Presheaf.germ_stalkPushforwardIso_hom`, `TopCat.Presheaf.germ_stalkPushforwardIso_inv`:
  the isomorphism sends the germ at `f x` of a section of `f_* F` over `U` to the germ at `x` of
  the same section of `F` over `f⁻¹ U`, and back.
* `TopCat.Presheaf.stalkPushforwardIso_hom_naturality`: the isomorphism is natural in `F`; so
  `f_* α` is an isomorphism on stalks at `f x` if and only if `α` is one at `x`
  (`TopCat.Presheaf.isIso_stalkFunctor_map_pushforward_map_iff`).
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
  `φ_* S ≫ α` on stalks, with its form `..._of_homeomorph'` without the trailing `eqToHom`, and
  its form `TopCat.Sheaf.stalkFunctor_map_pushforward_comp_map_comp_iso_hom_of_homeomorph` for a
  pushforward along a composite `φ ≫ g`, which is also the form for homeomorphisms of
  `TopCat.Sheaf.stalkFunctor_map_pushforward_comp_map_comp_iso_hom`, and
  `TopCat.Sheaf.stalkFunctor_map_iso_hom_of_homeomorph`, `α` itself.
* `TopCat.Sheaf.pushforwardCompIsoOfEq_inv_app_hom_app_germ`: for `f ≫ g = k`, the inverse of
  `TopCat.Sheaf.pushforwardCompIsoOfEq` keeps the germs of sections.
* `TopCat.Sheaf.germ_pushforwardObjObjIso_hom_apply`: for sheaves in a concrete category, the
  germ of a section of `F` over `f⁻¹ W` that comes from a section of `f_* F` over `W` is the
  image under `TopCat.Presheaf.stalkPushforward` of the germ of the latter.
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
theorem stalkIsoOfPushforwardIso_hom_comp_of_eq {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
    (hf : IsInducing f) (hg : IsInducing g) (hk : IsInducing k) (h : f ≫ g = k)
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
theorem pushforwardCompIsoOfEq_inv_app_hom_app_germ {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
    (h : f ≫ g = k) (F : X.Sheaf C) (W : Opens Z) (x : X) (hx : k x ∈ W) :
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

/-- `TopCat.Sheaf.stalkFunctor_map_pushforward_map_comp_iso_hom_of_homeomorph` without its
trailing `eqToHom`, so that the composite ends with `stalkIsoOfHomeomorph` of `α` at `x`. -/
theorem stalkFunctor_map_pushforward_map_comp_iso_hom_of_homeomorph' (φ : X ≃ₜ Y)
    {F G : Sheaf C X} {G' : Sheaf C Y} (α : (pushforward C (isoOfHomeo φ).hom).obj F ≅ G')
    (S : G ⟶ F) (x : X) :
    (Presheaf.stalkFunctor C ((isoOfHomeo φ).hom x)).map
        ((pushforward C (isoOfHomeo φ).hom).map S ≫ α.hom).hom =
      G.presheaf.stalkPushforward C (isoOfHomeo φ).hom x ≫
        (Presheaf.stalkFunctor C x).map S.hom ≫ (stalkIsoOfHomeomorph φ α x).hom :=
  -- the stalks of `G'` at `(TopCat.isoOfHomeo φ).hom x` and at `φ x` agree by unfolding
  (stalkFunctor_map_pushforward_map_comp_iso_hom_of_homeomorph φ α S x).trans
    (whisker_eq _ (whisker_eq _ ((whisker_eq _ (eqToHom_refl _ _)).trans (Category.comp_id _))))

/-- The form of `TopCat.Sheaf.stalkFunctor_map_pushforward_comp_map_comp_iso_hom` for a
homeomorphism `φ : X ≃ₜ Y`, through `TopCat.Sheaf.stalkIsoOfHomeomorph`. Write `ψ` for
`(TopCat.isoOfHomeo φ).hom`. For an isomorphism `α : ψ_* F ≅ G'`, a continuous map `g : Y ⟶ Z` and
a morphism of sheaves `S : G ⟶ F` on `X`, the stalk map at `g (ψ x)` of `(ψ ≫ g)_* S`, followed by
`pushforwardComp C ψ g` at `F` and by `g_* α`, then by the comparison map of `g` at `ψ x`, is the
comparison map of `ψ ≫ g` at `x`, followed by the stalk map of `S` at `x`, `stalkIsoOfHomeomorph`
of `α` at `x`, and the identification of the stalks of `G'` at `φ x` and at `ψ x`. -/
theorem stalkFunctor_map_pushforward_comp_map_comp_iso_hom_of_homeomorph (φ : X ≃ₜ Y) (g : Y ⟶ Z)
    {F G : X.Sheaf C} {G' : Y.Sheaf C} (α : (pushforward C (isoOfHomeo φ).hom).obj F ≅ G')
    (S : G ⟶ F) (x : X) :
    (Presheaf.stalkFunctor C (g ((isoOfHomeo φ).hom x))).map
          ((pushforward C ((isoOfHomeo φ).hom ≫ g)).map S ≫
            (pushforwardComp C (isoOfHomeo φ).hom g).hom.app F ≫
            (pushforward C g).map α.hom).hom ≫
        G'.presheaf.stalkPushforward C g ((isoOfHomeo φ).hom x) =
      G.presheaf.stalkPushforward C ((isoOfHomeo φ).hom ≫ g) x ≫
        (Presheaf.stalkFunctor C x).map S.hom ≫ (stalkIsoOfHomeomorph φ α x).hom ≫
        eqToHom (congrArg G'.presheaf.stalk (by simp)) :=
  (stalkFunctor_map_pushforward_comp_map_comp_iso_hom (isInducing_of_isIso _) g α S x).trans
    (whisker_eq _ (whisker_eq _ (stalkIsoOfHomeomorph_hom_comp_eqToHom φ α x _).symm))

/-- The stalk map of `α : φ_* F ≅ G` at `q = φ p`, through `stalkIsoOfHomeomorph φ α p`. -/
theorem stalkFunctor_map_iso_hom_of_homeomorph (φ : X ≃ₜ Y) {F : Sheaf C X} {G : Sheaf C Y}
    (α : (pushforward C (isoOfHomeo φ).hom).obj F ≅ G) (p : X) (q : Y) (hq : φ p = q) :
    (Presheaf.stalkFunctor C q).map α.hom.hom =
      ((pushforward C (isoOfHomeo φ).hom).obj F).presheaf.stalkSpecializes (specializes_of_eq hq) ≫
        F.presheaf.stalkPushforward C (isoOfHomeo φ).hom p ≫
        (stalkIsoOfHomeomorph φ α p).hom ≫ eqToHom (congrArg G.presheaf.stalk hq) := by
  subst hq
  have hS := stalkFunctor_map_pushforward_map_comp_iso_hom_of_homeomorph φ α (𝟙 _) p
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, ObjectProperty.FullSubcategory.id_hom,
    Presheaf.stalkSpecializes_refl] at hS ⊢
  exact hS.trans (whisker_eq _ (Category.id_comp _))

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

end TopCat.Sheaf

end
