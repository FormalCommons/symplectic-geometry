/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Restrict.Basic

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
-/

public section

universe u v w

open CategoryTheory Opposite TopologicalSpace

namespace TopologicalSpace.Opens

variable {X : TopCat.{u}} {A : Type v} [Category.{w} A]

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
  have hle : (inclusionSites (inf_le_right : W ⊓ U ≤ U)).obj E ≤ D := by
    rintro x ⟨y, hy, rfl⟩
    exact hy
  have e : (Opens.map W.ofHomVal).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
        ((inclusionSites (inf_le_right : W ⊓ U ≤ U)).obj E)) =
      (Opens.map W.ofHomVal).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D) := by
    refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · obtain ⟨z, ⟨y, hy, rfl⟩, hz⟩ := hx
      exact ⟨_, hy, hz⟩
    · obtain ⟨z, hz, hzx⟩ := hx
      exact ⟨z, ⟨⟨z.val, (show (z : X) = x from hzx) ▸ x.property, z.property⟩, hz, rfl⟩, hzx⟩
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

end TopologicalSpace.Opens

end
