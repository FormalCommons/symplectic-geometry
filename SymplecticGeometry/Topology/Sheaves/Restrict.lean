/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Restricting a pushforward along an open inclusion

Let `U` be an open subset of a topological space `X`, with inclusion `ι : U → X`. For a sheaf `G`
on `U`, the sections of `ι_* G` on an open `W ⊆ X` are `G(ι⁻¹ W)`, and restricting `ι_* G` back to
`U` evaluates them on the images `ι(V)` of opens `V ⊆ U`. Since `ι` is injective, `ι⁻¹(ι(V)) = V`,
so the restriction of `ι_* G` to `U` is `G` again. This file records this as a natural
isomorphism.

## Main declarations

* `Topology.IsOpenEmbedding.functorCompMapIso`: for an open embedding `f`, taking images under `f`
  and then preimages is isomorphic to the identity functor on opens.
* `TopologicalSpace.Opens.pushforwardCompSheafRestrictIso`: the composite of the pushforward of
  sheaves along `U.inclusion'` with `U.sheafRestrict` is isomorphic to the identity functor.
* `TopologicalSpace.Opens.sheafRestrictPushforwardIso`: its component at a sheaf `G` on `U`, with
  its components on opens (`sheafRestrictPushforwardIso_hom_hom_app`,
  `sheafRestrictPushforwardIso_inv_hom_app`).

The isomorphism is built, like Tau Ceti's `TopologicalSpace.Opens.sheafRestrictionCompositionIso`,
from Mathlib's `CategoryTheory.Functor.sheafPushforwardContinuousComp'`, applied to
`functorCompMapIso`. The components of `functorCompMapIso` are those of the counit of Tau Ceti's
`Topology.IsOpenEmbedding.overEquivalence`, given by Mathlib's
`TopologicalSpace.Opens.map_functor_eq'`.
-/

public section

universe u v w

open CategoryTheory Opposite TopologicalSpace Topology

namespace Topology.IsOpenEmbedding

/-- For an open embedding `f : X ⟶ Y`, taking the preimage under `f` of the image of an open of `X`
gives back that open. -/
def functorCompMapIso {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : IsOpenEmbedding f) :
    hf.functor ⋙ Opens.map f ≅ 𝟭 (Opens X) :=
  NatIso.ofComponents (fun V ↦ eqToIso (Opens.map_functor_eq' f hf V))

end Topology.IsOpenEmbedding

namespace TopologicalSpace.Opens

variable {X : TopCat.{u}} (U : Opens X) (A : Type v) [Category.{w} A]

/- The source of `U.inclusion'` is `(Opens.toTopCat X).obj U`, which instance search does not
identify with `TopCat.of U`, so the continuity of `Opens.map U.inclusion'` for the site of
`TopCat.of U` is restated here, to be passed by hand. -/
private lemma isContinuous_map_inclusion' :
    (Opens.map U.inclusion').IsContinuous (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology (TopCat.of U)) :=
  inferInstanceAs ((Opens.map U.inclusion').IsContinuous (Opens.grothendieckTopology X)
    (Opens.grothendieckTopology ((Opens.toTopCat X).obj U)))

/-- Restricting to an open subset `U` the pushforward of a sheaf on `U` along the inclusion gives
back that sheaf, naturally in the sheaf. -/
noncomputable def pushforwardCompSheafRestrictIso :
    TopCat.Sheaf.pushforward A U.inclusion' ⋙ U.sheafRestrict ≅ 𝟭 ((TopCat.of U).Sheaf A) :=
  @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ (𝟭 (Opens (TopCat.of U)))
    U.isOpenEmbedding.functorCompMapIso A _ (Opens.grothendieckTopology (TopCat.of U))
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology (TopCat.of U))
    U.isOpenEmbedding.functor_isContinuous U.isContinuous_map_inclusion'
    (Functor.isContinuous_id ..) ≪≫
  Functor.sheafPushforwardContinuousId _ _

variable {A}

/-- The restriction to an open subset `U` of the pushforward of a sheaf `G` on `U` along the
inclusion is isomorphic to `G`. -/
noncomputable def sheafRestrictPushforwardIso (G : (TopCat.of U).Sheaf A) :
    U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A U.inclusion').obj G) ≅ G :=
  (U.pushforwardCompSheafRestrictIso A).app G

/-- On an open `V` of `U`, the isomorphism `sheafRestrictPushforwardIso` is the restriction map of
`G` along the equality of `V` with the preimage of its image. -/
@[simp]
lemma sheafRestrictPushforwardIso_hom_hom_app (G : (TopCat.of U).Sheaf A) (V : Opens U) :
    (U.sheafRestrictPushforwardIso G).hom.hom.app (op V) =
      G.obj.map (eqToHom (map_functor_eq V).symm).op := by
  -- The component of the composite is that of `sheafPushforwardContinuousComp'` followed by an
  -- identity; the sheaves involved live on `TopCat.of U` and on `(Opens.toTopCat X).obj U`, which
  -- are only equal after unfolding, so `rw` with the component lemmas does not apply.
  exact (Category.comp_id _).trans
    ((@Functor.sheafPushforwardContinuousComp'_hom_app_hom_app _ _ _ _ _ _ _ _
      (𝟭 (Opens (TopCat.of U))) U.isOpenEmbedding.functorCompMapIso A _ _ _ _
      U.isOpenEmbedding.functor_isContinuous U.isContinuous_map_inclusion'
      (Functor.isContinuous_id ..) G (op V)).trans
      (by congr 1))

/-- On an open `V` of `U`, the inverse of `sheafRestrictPushforwardIso` is the restriction map of
`G` along the equality of the preimage of the image of `V` with `V`. -/
@[simp]
lemma sheafRestrictPushforwardIso_inv_hom_app (G : (TopCat.of U).Sheaf A) (V : Opens U) :
    (U.sheafRestrictPushforwardIso G).inv.hom.app (op V) =
      G.obj.map (eqToHom (map_functor_eq V)).op := by
  -- The component of the composite is that of `sheafPushforwardContinuousComp'` after an
  -- identity; the sheaves involved live on `TopCat.of U` and on `(Opens.toTopCat X).obj U`, which
  -- are only equal after unfolding, so `rw` with the component lemmas does not apply.
  exact (Category.id_comp _).trans
    ((@Functor.sheafPushforwardContinuousComp'_inv_app_hom_app _ _ _ _ _ _ _ _
      (𝟭 (Opens (TopCat.of U))) U.isOpenEmbedding.functorCompMapIso A _ _ _ _
      U.isOpenEmbedding.functor_isContinuous U.isContinuous_map_inclusion'
      (Functor.isContinuous_id ..) G (op V)).trans
      (by congr 1))

end TopologicalSpace.Opens
