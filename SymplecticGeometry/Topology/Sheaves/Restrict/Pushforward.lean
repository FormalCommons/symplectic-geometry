/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Restrict.AlongInclusion

/-!
# Morphisms into the restriction of a pushforward from an open

Let `W` and `U` be opens of a topological space `X`, and `G` a sheaf on `W`. The sections of the
restriction to `U` of the pushforward `ι_* G` along the inclusion `ι : W → X`, over an open `D` of
`U`, are the sections of `G` over `W ∩ D`; they only depend on `D ∩ W`. So a morphism from a sheaf
on `U` into this restriction is determined by its restriction to `W ⊓ U`
(`TopologicalSpace.Opens.sheafRestrict_pushforward_hom_ext`), the restriction from `U` to `W ⊓ U`
being Tau Ceti's `TopologicalSpace.Opens.restrictAlongInclusion`.

The restriction to `W ⊓ U` of `(ι_* G)|_U` is the restriction of `G` from `W` to `W ⊓ U`, through
Tau Ceti's `TopologicalSpace.Opens.sheafRestrictionCompositionIso` and by
`TopologicalSpace.Opens.sheafRestrictPushforwardIso`. Read through these isomorphisms, the
morphism `F ⟶ ι_* G` that `TopologicalSpace.Opens.sheafRestrictPushforwardAdjunction` attaches to
`x : F|_W ⟶ G`, restricted to `U` and then to `W ⊓ U`, is the restriction of `x` to `W ⊓ U`
(`TopologicalSpace.Opens.restrictAlongInclusion_map_sheafRestrict_map_homEquiv`), and the unit of
the adjunction becomes an isomorphism of restrictions of `F`
(`TopologicalSpace.Opens.restrictAlongInclusion_map_sheafRestrict_map_unit_app`).

Conversely, every morphism `y` from the restriction of a sheaf `F` on `U` to `W ⊓ U` to that of
`G` is the restriction to `W ⊓ U` of a morphism `F ⟶ (ι_* G)|_U`,
`TopologicalSpace.Opens.sheafRestrictPushforwardLift y`: on an open `D` of `U`, it is the
restriction map of `F` from `D` to `D ∩ W` followed by the component of `y` there. Its
restriction to `W ⊓ U`, read through the isomorphism
`TopologicalSpace.Opens.restrictAlongInclusionSheafRestrictPushforwardIso` of the restriction to
`W ⊓ U` of `(ι_* G)|_U` with that of `G`, is `y`
(`TopologicalSpace.Opens.restrictAlongInclusion_map_sheafRestrictPushforwardLift`),
and its restriction to an open inside `W ⊓ U` is that of `y`
(`TopologicalSpace.Opens.restrictAlongInclusion_map_sheafRestrictPushforwardLift_of_le`). The lift
is natural in `F` and in `G`, and with the uniqueness above it is a bijection,
`TopologicalSpace.Opens.sheafRestrictPushforwardHomEquiv`.

The components used on the way are in
`SymplecticGeometry.Topology.Sheaves.Restrict.AlongInclusion`.
-/

public section

universe u v w

open CategoryTheory Opposite TopologicalSpace

namespace TopologicalSpace.Opens

variable {X : TopCat.{u}} {A : Type v} [Category.{w} A]

/-- For opens `W` and `U` of `X` and an open `D` of `U`, the preimage in `W` of the image of `D` in
`X` is the preimage of `D` in `W ⊓ U`, seen in `W`. -/
lemma map_obj_functor_obj_eq_inclusionSites_obj {W U : Opens X} (D : Opens U) :
    (Opens.map W.ofHomVal).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D) =
      (inclusionSites (inf_le_left : W ⊓ U ≤ W)).obj
        ((Opens.map ((Opens.toTopCat X).map (homOfLE (inf_le_right : W ⊓ U ≤ U)))).obj D) := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨z, hz, hzx⟩ := hx
    exact ⟨⟨z.val, (show (z : X) = x from hzx) ▸ x.property, z.property⟩, hz, Subtype.ext hzx⟩
  · obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨_, hz, rfl⟩

/-- For opens `W` and `U` of `X` and an open `P` of `W ⊓ U`, the preimage in `W` of the image in
`X` of `P`, seen in `U`, is `P` seen in `W`. -/
lemma map_obj_functor_obj_inclusionSites_obj {W U : Opens X} (P : Opens (W ⊓ U : Opens X)) :
    (Opens.map W.ofHomVal).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
        ((inclusionSites (inf_le_right : W ⊓ U ≤ U)).obj P)) =
      (inclusionSites (inf_le_left : W ⊓ U ≤ W)).obj P :=
  (map_obj_functor_obj_eq_inclusionSites_obj _).trans (congrArg (inclusionSites inf_le_left).obj
    (map_functor_eq' ((Opens.toTopCat X).map (homOfLE _)) (isOpenEmbedding_of_le inf_le_right) P))

/-- For opens `W` and `U` of `X` and a sheaf `G` on `W`, two morphisms from a sheaf on `U` to the
restriction to `U` of the pushforward of `G` along the inclusion `W → X` are equal when their
restrictions to `W ⊓ U` are. -/
theorem sheafRestrict_pushforward_hom_ext {W U : Opens X}
    {F : (TopCat.of U).Sheaf A} {G : (TopCat.of W).Sheaf A}
    {a a' : F ⟶ U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A W.ofHomVal).obj G)}
    (h : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).map a =
      (restrictAlongInclusion inf_le_right).map a') :
    a = a' := by
  ext D : 3
  induction D using Opposite.rec with | op D => ?_
  -- the preimage `E` of `D` in `W ⊓ U`, seen again in `U`, has the same intersection with `W`
  let E : Opens (W ⊓ U : Opens X) :=
    (Opens.map ((Opens.toTopCat X).map (homOfLE (inf_le_right : W ⊓ U ≤ U)))).obj D
  have hle : (inclusionSites (inf_le_right : W ⊓ U ≤ U)).obj E ≤ D :=
    inclusionSites_obj_map_obj_le _ D
  have e : (Opens.map W.ofHomVal).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
        ((inclusionSites (inf_le_right : W ⊓ U ≤ U)).obj E)) =
      (Opens.map W.ofHomVal).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D) :=
    (map_obj_functor_obj_inclusionSites_obj E).trans
      (map_obj_functor_obj_eq_inclusionSites_obj D).symm
  -- so the restriction map of the target from `D` to that open is invertible
  have hi : (U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A W.ofHomVal).obj G)).obj.map
      (homOfLE hle).op = G.obj.map (eqToHom e).op := by
    -- the restriction maps of the restricted pushforward are those of `G` only after unfolding
    -- `Opens.sheafRestrict` and the pushforward
    change G.obj.map _ = _
    exact congrArg (fun f ↦ G.obj.map (Quiver.Hom.op f)) (Subsingleton.elim _ _)
  have : IsIso ((U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A W.ofHomVal).obj G)).obj.map
      (homOfLE hle).op) := by
    rw [hi]
    exact (G.obj.mapIso (eqToIso e).op).isIso_hom
  refine (cancel_mono _).1 ((a.hom.naturality (homOfLE hle).op).symm.trans
    (Eq.trans ?_ (a'.hom.naturality (homOfLE hle).op)))
  exact congrArg (fun f ↦ F.obj.map (homOfLE hle).op ≫ f.hom.app (op E)) h

variable (A) in
/-- For opens `W` and `U` of `X`, a sheaf `F` on `X`, a sheaf `G` on `W` and `x : F|_W ⟶ G`, let
`x'` be the morphism `F ⟶ ι_* G` that `sheafRestrictPushforwardAdjunction` attaches to `x`, `ι`
being the inclusion `W → X`. The restriction to `W ⊓ U` of the restriction of `x'` to `U`, followed
by the isomorphism of the restriction to `W ⊓ U` of `(ι_* G)|_U` with that of `G`, is the
isomorphism of the restriction to `W ⊓ U` of `F|_U` with that of `F|_W`, followed by the
restriction of `x` to `W ⊓ U`. -/
@[reassoc]
theorem restrictAlongInclusion_map_sheafRestrict_map_homEquiv {W U : Opens X}
    {F : X.Sheaf A} {G : (TopCat.of W).Sheaf A} (x : W.sheafRestrict.obj F ⟶ G) :
    (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).map
        (U.sheafRestrict.map ((W.sheafRestrictPushforwardAdjunction A).homEquiv F G x)) ≫
        (sheafRestrictionCompositionIso inf_le_right).hom.app _ ≫
        (sheafRestrictionCompositionIso inf_le_left).inv.app _ ≫
        (restrictAlongInclusion inf_le_left).map (W.sheafRestrictPushforwardIso G).hom =
      (sheafRestrictionCompositionIso inf_le_right).hom.app F ≫
        (sheafRestrictionCompositionIso inf_le_left).inv.app F ≫
        (restrictAlongInclusion inf_le_left).map x := by
  have hx := ((W.sheafRestrictPushforwardAdjunction A).homEquiv_counit
    (g := (W.sheafRestrictPushforwardAdjunction A).homEquiv F G x)).symm
  rw [Equiv.symm_apply_apply, sheafRestrictPushforwardAdjunction_counit_app] at hx
  have n₁ : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).map
        (U.sheafRestrict.map ((W.sheafRestrictPushforwardAdjunction A).homEquiv F G x)) ≫
        (sheafRestrictionCompositionIso inf_le_right).hom.app _ =
      (sheafRestrictionCompositionIso inf_le_right).hom.app F ≫
        (W ⊓ U).sheafRestrict.map ((W.sheafRestrictPushforwardAdjunction A).homEquiv F G x) :=
    (sheafRestrictionCompositionIso inf_le_right).hom.naturality _
  have n₂ : (W ⊓ U).sheafRestrict.map ((W.sheafRestrictPushforwardAdjunction A).homEquiv F G x) ≫
        (sheafRestrictionCompositionIso inf_le_left).inv.app _ =
      (sheafRestrictionCompositionIso inf_le_left).inv.app F ≫
        (restrictAlongInclusion (inf_le_left : W ⊓ U ≤ W)).map
          (W.sheafRestrict.map ((W.sheafRestrictPushforwardAdjunction A).homEquiv F G x)) :=
    (sheafRestrictionCompositionIso inf_le_left).inv.naturality _
  rw [reassoc_of% n₁, reassoc_of% n₂, ← Functor.map_comp, hx]

variable (A) in
/-- For opens `W` and `U` of `X` and a sheaf `F` on `X`, the restriction to `W ⊓ U` of the
restriction to `U` of the unit `F ⟶ ι_* F|_W` of `sheafRestrictPushforwardAdjunction`, followed by
the isomorphism of the restriction to `W ⊓ U` of `(ι_* F|_W)|_U` with that of `F|_W`, is the
isomorphism of the restriction to `W ⊓ U` of `F|_U` with that of `F|_W`. -/
@[reassoc]
theorem restrictAlongInclusion_map_sheafRestrict_map_unit_app {W U : Opens X} (F : X.Sheaf A) :
    (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).map
        (U.sheafRestrict.map ((W.sheafRestrictPushforwardAdjunction A).unit.app F)) ≫
        (sheafRestrictionCompositionIso inf_le_right).hom.app _ ≫
        (sheafRestrictionCompositionIso inf_le_left).inv.app _ ≫
        (restrictAlongInclusion inf_le_left).map
          (W.sheafRestrictPushforwardIso (W.sheafRestrict.obj F)).hom =
      (sheafRestrictionCompositionIso inf_le_right).hom.app F ≫
        (sheafRestrictionCompositionIso inf_le_left).inv.app F := by
  rw [← Adjunction.homEquiv_id]
  exact (restrictAlongInclusion_map_sheafRestrict_map_homEquiv A (𝟙 _)).trans
    (by rw [CategoryTheory.Functor.map_id]; exact _ ≫= Category.comp_id _)

/-- For opens `W` and `U` of `X`, an open `W'` inside both and a sheaf `G` on `W`, the restriction
to `W'` of the restriction to `U` of the pushforward `ι_* G` along the inclusion `ι : W → X` is the
restriction of `G` to `W'`. Both restrictions in two steps are the restriction of `ι_* G` to `W'`
by Tau Ceti's `sheafRestrictionCompositionIso`, and `(ι_* G)|_W` is `G` by
`sheafRestrictPushforwardIso`. -/
noncomputable def restrictAlongInclusionSheafRestrictPushforwardIso {W U W' : Opens X}
    (h₁ : W' ≤ U) (h₂ : W' ≤ W) (G : (TopCat.of W).Sheaf A) :
    (restrictAlongInclusion h₁).obj
        (U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A W.ofHomVal).obj G)) ≅
      (restrictAlongInclusion h₂).obj G :=
  (sheafRestrictionCompositionIso h₁).app _ ≪≫ ((sheafRestrictionCompositionIso h₂).app _).symm ≪≫
    (restrictAlongInclusion h₂).mapIso (W.sheafRestrictPushforwardIso G)

/-- `restrictAlongInclusionSheafRestrictPushforwardIso` is the component of Tau Ceti's
`sheafRestrictionCompositionIso` for `W' ≤ U`, followed by the inverse of that for `W' ≤ W` and by
the restriction to `W'` of `sheafRestrictPushforwardIso`. -/
lemma restrictAlongInclusionSheafRestrictPushforwardIso_hom {W U W' : Opens X} (h₁ : W' ≤ U)
    (h₂ : W' ≤ W) (G : (TopCat.of W).Sheaf A) :
    (restrictAlongInclusionSheafRestrictPushforwardIso h₁ h₂ G).hom =
      (sheafRestrictionCompositionIso h₁).hom.app _ ≫
        (sheafRestrictionCompositionIso h₂).inv.app _ ≫
        (restrictAlongInclusion h₂).map (W.sheafRestrictPushforwardIso G).hom := by
  simp [restrictAlongInclusionSheafRestrictPushforwardIso]

/-- `restrictAlongInclusionSheafRestrictPushforwardIso` is natural in the sheaf on `W`. -/
@[reassoc]
lemma restrictAlongInclusionSheafRestrictPushforwardIso_hom_naturality {W U W' : Opens X}
    (h₁ : W' ≤ U) (h₂ : W' ≤ W) {G G' : (TopCat.of W).Sheaf A} (g : G ⟶ G') :
    (restrictAlongInclusion h₁).map
        (U.sheafRestrict.map ((TopCat.Sheaf.pushforward A W.ofHomVal).map g)) ≫
        (restrictAlongInclusionSheafRestrictPushforwardIso h₁ h₂ G').hom =
      (restrictAlongInclusionSheafRestrictPushforwardIso h₁ h₂ G).hom ≫
        (restrictAlongInclusion h₂).map g := by
  have n₁ : (restrictAlongInclusion h₁).map
        (U.sheafRestrict.map ((TopCat.Sheaf.pushforward A W.ofHomVal).map g)) ≫
        (sheafRestrictionCompositionIso h₁).hom.app _ =
      (sheafRestrictionCompositionIso h₁).hom.app _ ≫
        W'.sheafRestrict.map ((TopCat.Sheaf.pushforward A W.ofHomVal).map g) :=
    (sheafRestrictionCompositionIso h₁).hom.naturality _
  have n₂ : W'.sheafRestrict.map ((TopCat.Sheaf.pushforward A W.ofHomVal).map g) ≫
        (sheafRestrictionCompositionIso h₂).inv.app _ =
      (sheafRestrictionCompositionIso h₂).inv.app _ ≫
        (restrictAlongInclusion h₂).map
          (W.sheafRestrict.map ((TopCat.Sheaf.pushforward A W.ofHomVal).map g)) :=
    (sheafRestrictionCompositionIso h₂).inv.naturality _
  rw [restrictAlongInclusionSheafRestrictPushforwardIso_hom,
    restrictAlongInclusionSheafRestrictPushforwardIso_hom, reassoc_of% n₁, reassoc_of% n₂,
    ← Functor.map_comp, sheafRestrictPushforwardIso_hom_naturality, Functor.map_comp]
  simp only [Category.assoc]

/-! ### Lifting a morphism on `W ⊓ U` -/

section Lift

variable {W U : Opens X} {F : (TopCat.of U).Sheaf A} {G : (TopCat.of W).Sheaf A}

/-- **Lifting a morphism on `W ⊓ U`.** For opens `W` and `U` of `X`, a sheaf `F` on `U` and a sheaf
`G` on `W`, the morphism from `F` to the restriction to `U` of the pushforward `ι_* G` along the
inclusion `ι : W → X` attached to a morphism `y` from the restriction of `F` to `W ⊓ U` to that of
`G`. On an open `D` of `U`, it is the restriction map of `F` from `D` to `D ∩ W`, followed by the
component of `y` there; the sections of `(ι_* G)|_U` over `D` are those of `G` over `D ∩ W`.

Its restriction to `W ⊓ U` is `y` (`restrictAlongInclusion_map_sheafRestrictPushforwardLift`), and
it is the only such morphism (`sheafRestrict_pushforward_hom_ext`). -/
noncomputable def sheafRestrictPushforwardLift
    (y : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).obj F ⟶
      (restrictAlongInclusion (inf_le_left : W ⊓ U ≤ W)).obj G) :
    F ⟶ U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A W.ofHomVal).obj G) :=
  ObjectProperty.homMk
  { app D := F.obj.map (homOfLE (inclusionSites_obj_map_obj_le _ D.unop)).op ≫
      y.hom.app (op ((Opens.map ((Opens.toTopCat X).map (homOfLE inf_le_right))).obj D.unop)) ≫
      G.obj.map (eqToHom (map_obj_functor_obj_eq_inclusionSites_obj D.unop)).op
    naturality := by
      rintro ⟨D⟩ ⟨D'⟩ ⟨⟨⟨f⟩⟩⟩
      have hle : (Opens.map ((Opens.toTopCat X).map (homOfLE (inf_le_right : W ⊓ U ≤ U)))).obj D' ≤
          (Opens.map ((Opens.toTopCat X).map (homOfLE (inf_le_right : W ⊓ U ≤ U)))).obj D :=
        (Opens.map _).monotone f
      have hy : F.obj.map ((inclusionSites inf_le_right).map (homOfLE hle)).op ≫ y.hom.app _ =
          y.hom.app _ ≫ G.obj.map ((inclusionSites inf_le_left).map (homOfLE hle)).op :=
        y.hom.naturality (homOfLE hle).op
      have h1 : F.obj.map (op (homOfLE f)) ≫
            F.obj.map (homOfLE (inclusionSites_obj_map_obj_le _ D')).op =
          F.obj.map (homOfLE (inclusionSites_obj_map_obj_le _ D)).op ≫
            F.obj.map ((inclusionSites inf_le_right).map (homOfLE hle)).op := by
        rw [← F.obj.map_comp, ← F.obj.map_comp]
        -- two morphisms between the same opens, equal by proof irrelevance
        rfl
      have h2 : G.obj.map ((inclusionSites inf_le_left).map (homOfLE hle)).op ≫
            G.obj.map (eqToHom (map_obj_functor_obj_eq_inclusionSites_obj D')).op =
          G.obj.map (eqToHom (map_obj_functor_obj_eq_inclusionSites_obj D)).op ≫
            (U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A W.ofHomVal).obj G)).obj.map
              (op (homOfLE f)) := by
        rw [← G.obj.map_comp]
        exact (congrArg G.obj.map (Subsingleton.elim _ _)).trans (G.obj.map_comp _ _)
      -- `rw` cannot reassociate here: the composite of a restriction map of `F` with a component
      -- of `y` type-checks only after unfolding `restrictAlongInclusion`
      exact ((Category.assoc _ _ _).symm.trans (h1 =≫ _)).trans <|
        (Category.assoc _ _ _).trans <| (_ ≫= (Category.assoc _ _ _).symm).trans <|
        (_ ≫= (hy =≫ _)).trans <| (_ ≫= Category.assoc _ _ _).trans <| (_ ≫= _ ≫= h2).trans <|
        (_ ≫= (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm }

/-- On an open `D` of `U`, `sheafRestrictPushforwardLift y` is the restriction map of `F` from `D`
to the image of the preimage of `D` in `W ⊓ U`, followed by the component of `y` on that preimage
and a restriction map of `G` along an equality of opens. The `eqToHom`s of
`restrictAlongInclusion_obj_obj`, `TopCat.Sheaf.pushforward_obj_obj_obj` and
`Opens.sheafRestrict_obj_obj_obj'` make each factor meet the next without unfolding. -/
lemma sheafRestrictPushforwardLift_hom_app
    (y : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).obj F ⟶
      (restrictAlongInclusion (inf_le_left : W ⊓ U ≤ W)).obj G) (D : Opens U) :
    (sheafRestrictPushforwardLift y).hom.app (op D) =
      F.obj.map (homOfLE (inclusionSites_obj_map_obj_le _ D)).op ≫
        eqToHom (restrictAlongInclusion_obj_obj _ F _).symm ≫
        y.hom.app (op ((Opens.map ((Opens.toTopCat X).map (homOfLE inf_le_right))).obj D)) ≫
        eqToHom (restrictAlongInclusion_obj_obj _ G _) ≫
        G.obj.map (eqToHom (map_obj_functor_obj_eq_inclusionSites_obj D)).op ≫
        eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj W.ofHomVal G _).symm ≫
        eqToHom (U.sheafRestrict_obj_obj_obj' _ D).symm := by
  -- the `eqToHom`s are identities, which `rw` cannot remove, as in
  -- `sheafRestrictionCompositionIso_hom_app_hom_app'`
  symm
  refine _ ≫= (eqToHom_refl _ _ =≫ _).trans ((Category.id_comp _).trans (_ ≫= ?_))
  exact (eqToHom_refl _ _ =≫ _).trans <| (Category.id_comp _).trans <|
    (_ ≫= (eqToHom_refl _ _ =≫ _).trans (Category.id_comp _)).trans <|
    (_ ≫= eqToHom_refl _ _).trans (Category.comp_id _)

/-- The composites of the form of `sheafRestrictPushforwardLift_hom_app`, through a component of
`y` on equal opens `P = Q` of `W ⊓ U`, agree. -/
private lemma map_comp_app_comp_map_eq
    (y : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).obj F ⟶
      (restrictAlongInclusion (inf_le_left : W ⊓ U ≤ W)).obj G) {P Q : Opens (W ⊓ U : Opens X)}
    (hPQ : P = Q) {D : Opens U} {E : Opens W} {Z : A}
    (a : op D ⟶ op ((inclusionSites (inf_le_right : W ⊓ U ≤ U)).obj P))
    (b : op ((inclusionSites (inf_le_left : W ⊓ U ≤ W)).obj P) ⟶ op E)
    (a' : op D ⟶ op ((inclusionSites (inf_le_right : W ⊓ U ≤ U)).obj Q))
    (b' : op ((inclusionSites (inf_le_left : W ⊓ U ≤ W)).obj Q) ⟶ op E)
    (t : G.obj.obj (op E) ⟶ Z) :
    F.obj.map a ≫ eqToHom (restrictAlongInclusion_obj_obj _ F P).symm ≫ y.hom.app (op P) ≫
        eqToHom (restrictAlongInclusion_obj_obj _ G P) ≫ G.obj.map b ≫ t =
      F.obj.map a' ≫ eqToHom (restrictAlongInclusion_obj_obj _ F Q).symm ≫ y.hom.app (op Q) ≫
        eqToHom (restrictAlongInclusion_obj_obj _ G Q) ≫ G.obj.map b' ≫ t := by
  subst hPQ
  obtain rfl := Subsingleton.elim a a'
  obtain rfl := Subsingleton.elim b b'
  rfl

/-- On an open `D` of `U` that is the image of an open `P` of `W ⊓ U`, `sheafRestrictPushforwardLift
y` is the component of `y` on `P`, between restriction maps of `F` and `G` along equalities of
opens and the `eqToHom`s of `sheafRestrictPushforwardLift_hom_app`. -/
lemma sheafRestrictPushforwardLift_hom_app_of_eq
    (y : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).obj F ⟶
      (restrictAlongInclusion (inf_le_left : W ⊓ U ≤ W)).obj G) {D : Opens U}
    {P : Opens (W ⊓ U : Opens X)} (hP : (inclusionSites inf_le_right).obj P = D)
    (h : (Opens.map W.ofHomVal).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D) =
      (inclusionSites (inf_le_left : W ⊓ U ≤ W)).obj P) :
    (sheafRestrictPushforwardLift y).hom.app (op D) =
      F.obj.map (eqToHom (congrArg op hP.symm)) ≫
        eqToHom (restrictAlongInclusion_obj_obj _ F P).symm ≫ y.hom.app (op P) ≫
        eqToHom (restrictAlongInclusion_obj_obj _ G P) ≫ G.obj.map (eqToHom (congrArg op h.symm)) ≫
        eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj W.ofHomVal G _).symm ≫
        eqToHom (U.sheafRestrict_obj_obj_obj' _ D).symm := by
  subst hP
  rw [sheafRestrictPushforwardLift_hom_app]
  exact map_comp_app_comp_map_eq y
    (map_functor_eq' ((Opens.toTopCat X).map (homOfLE _)) (isOpenEmbedding_of_le inf_le_right) P)
    _ _ _ _ _

/-- **The lift restricts to `y` on `W ⊓ U`.** The restriction to `W ⊓ U` of
`sheafRestrictPushforwardLift y`, read as a morphism to the restriction of `G` to `W ⊓ U` through
`restrictAlongInclusionSheafRestrictPushforwardIso`, is `y`. With
`sheafRestrict_pushforward_hom_ext`, `sheafRestrictPushforwardLift` is a bijection, with inverse
this restriction (`sheafRestrictPushforwardHomEquiv`). -/
@[reassoc (attr := simp)]
theorem restrictAlongInclusion_map_sheafRestrictPushforwardLift
    (y : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).obj F ⟶
      (restrictAlongInclusion (inf_le_left : W ⊓ U ≤ W)).obj G) :
    (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).map (sheafRestrictPushforwardLift y) ≫
        (restrictAlongInclusionSheafRestrictPushforwardIso inf_le_right inf_le_left G).hom = y := by
  rw [restrictAlongInclusionSheafRestrictPushforwardIso_hom]
  ext P : 3
  induction P using Opposite.rec with | op P => ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    restrictAlongInclusion_map_hom_app', restrictAlongInclusion_map_hom_app',
    sheafRestrictionCompositionIso_hom_app_hom_app', sheafRestrictPushforwardIso_hom_hom_app,
    sheafRestrictionCompositionIso_inv_app_hom_app',
    sheafRestrictPushforwardLift_hom_app_of_eq y rfl (map_obj_functor_obj_inclusionSites_obj P)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_op, eqToHom_map, eqToHom_refl,
    CategoryTheory.Functor.map_id, eqToHom_trans, Category.id_comp, Category.comp_id]

/-- **The lift restricts to `y` on every open inside `W ⊓ U`.** For an open `W' ≤ W ⊓ U`, the
restriction to `W'` of `sheafRestrictPushforwardLift y`, read as a morphism to the restriction of
`G` to `W'` through `restrictAlongInclusionSheafRestrictPushforwardIso`, is the restriction of `y`
from `W ⊓ U` to `W'`, the restrictions in two steps being identified with those at once by
`restrictAlongInclusionCompIso`. -/
theorem restrictAlongInclusion_map_sheafRestrictPushforwardLift_of_le {W' : Opens X}
    (h : W' ≤ W ⊓ U)
    (y : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).obj F ⟶
      (restrictAlongInclusion (inf_le_left : W ⊓ U ≤ W)).obj G) :
    (restrictAlongInclusion (h.trans inf_le_right)).map (sheafRestrictPushforwardLift y) ≫
        (restrictAlongInclusionSheafRestrictPushforwardIso (h.trans inf_le_right)
          (h.trans inf_le_left) G).hom =
      (restrictAlongInclusionCompIso A inf_le_right h).inv.app F ≫
        (restrictAlongInclusion h).map y ≫
        (restrictAlongInclusionCompIso A inf_le_left h).hom.app G := by
  rw [restrictAlongInclusionSheafRestrictPushforwardIso_hom]
  ext D : 3
  induction D using Opposite.rec with | op D => ?_
  have hP := inclusionSites_obj_inclusionSites_obj (inf_le_right : W ⊓ U ≤ U) h D
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    restrictAlongInclusion_map_hom_app', restrictAlongInclusion_map_hom_app',
    restrictAlongInclusion_map_hom_app',
    sheafRestrictionCompositionIso_hom_app_hom_app', sheafRestrictPushforwardIso_hom_hom_app,
    sheafRestrictionCompositionIso_inv_app_hom_app', restrictAlongInclusionCompIso_hom_app_hom_app,
    restrictAlongInclusionCompIso_inv_app_hom_app,
    sheafRestrictPushforwardLift_hom_app_of_eq y hP
      (by rw [← hP]; exact map_obj_functor_obj_inclusionSites_obj _)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_op, eqToHom_map, eqToHom_trans]

/-- `sheafRestrictPushforwardLift` is natural in the sheaf on `U`: precomposing the lift of `y`
with `φ : F' ⟶ F` lifts the restriction of `φ` to `W ⊓ U` followed by `y`. -/
lemma comp_sheafRestrictPushforwardLift {F' : (TopCat.of U).Sheaf A} (φ : F' ⟶ F)
    (y : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).obj F ⟶
      (restrictAlongInclusion (inf_le_left : W ⊓ U ≤ W)).obj G) :
    φ ≫ sheafRestrictPushforwardLift y =
      sheafRestrictPushforwardLift ((restrictAlongInclusion inf_le_right).map φ ≫ y) := by
  refine sheafRestrict_pushforward_hom_ext ((cancel_mono
    (restrictAlongInclusionSheafRestrictPushforwardIso inf_le_right inf_le_left G).hom).1 ?_)
  simp only [Functor.map_comp, Category.assoc,
    restrictAlongInclusion_map_sheafRestrictPushforwardLift]

/-- `sheafRestrictPushforwardLift` is natural in the sheaf on `W`: the lift of `y` followed by the
restriction to `U` of the pushforward of `g : G ⟶ G'` lifts `y` followed by the restriction of `g`
to `W ⊓ U`. -/
lemma sheafRestrictPushforwardLift_comp {G' : (TopCat.of W).Sheaf A}
    (y : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).obj F ⟶
      (restrictAlongInclusion (inf_le_left : W ⊓ U ≤ W)).obj G) (g : G ⟶ G') :
    sheafRestrictPushforwardLift y ≫
        U.sheafRestrict.map ((TopCat.Sheaf.pushforward A W.ofHomVal).map g) =
      sheafRestrictPushforwardLift (y ≫ (restrictAlongInclusion inf_le_left).map g) := by
  refine sheafRestrict_pushforward_hom_ext ((cancel_mono
    (restrictAlongInclusionSheafRestrictPushforwardIso inf_le_right inf_le_left G').hom).1 ?_)
  simp only [Functor.map_comp, Category.assoc,
    restrictAlongInclusionSheafRestrictPushforwardIso_hom_naturality,
    restrictAlongInclusion_map_sheafRestrictPushforwardLift_assoc,
    restrictAlongInclusion_map_sheafRestrictPushforwardLift]

/-- Every morphism `a` from a sheaf on `U` to the restriction to `U` of the pushforward of `G` is
the lift of its restriction to `W ⊓ U`, read through
`restrictAlongInclusionSheafRestrictPushforwardIso`. -/
@[simp]
lemma sheafRestrictPushforwardLift_restrictAlongInclusion_map
    (a : F ⟶ U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A W.ofHomVal).obj G)) :
    sheafRestrictPushforwardLift ((restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).map a ≫
        (restrictAlongInclusionSheafRestrictPushforwardIso inf_le_right inf_le_left G).hom) = a :=
  sheafRestrict_pushforward_hom_ext ((cancel_mono
    (restrictAlongInclusionSheafRestrictPushforwardIso inf_le_right inf_le_left G).hom).1
    (restrictAlongInclusion_map_sheafRestrictPushforwardLift _))

variable (F G) in
/-- For opens `W` and `U` of `X`, a sheaf `F` on `U` and a sheaf `G` on `W`, the morphisms from the
restriction of `F` to `W ⊓ U` to that of `G` correspond to the morphisms from `F` to the
restriction to `U` of the pushforward of `G` along the inclusion `W → X`: a morphism goes to its
lift `sheafRestrictPushforwardLift`, and back by restricting to `W ⊓ U` and reading the target
through `restrictAlongInclusionSheafRestrictPushforwardIso`. -/
@[expose, simps]
noncomputable def sheafRestrictPushforwardHomEquiv :
    ((restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).obj F ⟶
        (restrictAlongInclusion (inf_le_left : W ⊓ U ≤ W)).obj G) ≃
      (F ⟶ U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A W.ofHomVal).obj G)) where
  toFun := sheafRestrictPushforwardLift
  invFun a := (restrictAlongInclusion inf_le_right).map a ≫
    (restrictAlongInclusionSheafRestrictPushforwardIso inf_le_right inf_le_left G).hom
  left_inv := restrictAlongInclusion_map_sheafRestrictPushforwardLift
  right_inv := sheafRestrictPushforwardLift_restrictAlongInclusion_map

end Lift

end TopologicalSpace.Opens

end
