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
isomorphism, first for any open embedding in place of `ι`.

## Main declarations

* `Topology.IsOpenEmbedding.functorCompMapIso`: for an open embedding `f`, taking images under `f`
  and then preimages is isomorphic to the identity functor on opens.
* `Topology.IsOpenEmbedding.pushforwardCompSheafPushforwardIso`: for an open embedding `f`, the
  pushforward of sheaves along `f` followed by the pushforward along the image functor of `f` is
  isomorphic to the identity functor, with its components on opens.
* `TopologicalSpace.Opens.pushforwardCompSheafRestrictIso`: its case `f = U.inclusion'`, the
  composite of the pushforward of sheaves along `U.inclusion'` with `U.sheafRestrict`.
* `TopologicalSpace.Opens.sheafRestrictPushforwardIso`: its component at a sheaf `G` on `U`, with
  its components on opens (`sheafRestrictPushforwardIso_hom_hom_app`,
  `sheafRestrictPushforwardIso_inv_hom_app`).

The isomorphism is built, like Tau Ceti's `TopologicalSpace.Opens.sheafRestrictionCompositionIso`,
from Mathlib's `CategoryTheory.Functor.sheafPushforwardContinuousComp'`, applied to
`functorCompMapIso`; Tau Ceti's `Topology.IsOpenEmbedding.overPullbackSheafCongrIso` follows
the same pattern. The components of `functorCompMapIso` are those of the counit of Tau Ceti's
`Topology.IsOpenEmbedding.overEquivalence`, given by Mathlib's
`TopologicalSpace.Opens.map_functor_eq'`.
-/

public section

universe u v w

open CategoryTheory Opposite TopologicalSpace Topology

namespace Topology.IsOpenEmbedding

variable {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : IsOpenEmbedding f)

/-- For an open embedding `f : X ⟶ Y`, taking the preimage under `f` of the image of an open of `X`
gives back that open. -/
def functorCompMapIso : hf.functor ⋙ Opens.map f ≅ 𝟭 (Opens X) :=
  NatIso.ofComponents (fun V ↦ eqToIso (Opens.map_functor_eq' f hf V))

variable (A : Type v) [Category.{w} A]

/-- For an open embedding `f : X ⟶ Y`, pushing a sheaf on `X` forward along `f` and then pulling
it back along the image functor `hf.functor` gives back that sheaf, naturally in the sheaf. -/
noncomputable def pushforwardCompSheafPushforwardIso :
    haveI := hf.functor_isContinuous
    TopCat.Sheaf.pushforward A f ⋙ hf.functor.sheafPushforwardContinuous A
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) ≅ 𝟭 (X.Sheaf A) :=
  haveI := hf.functor_isContinuous
  Functor.sheafPushforwardContinuousComp' hf.functorCompMapIso A _ _ _ ≪≫
    Functor.sheafPushforwardContinuousId _ _

variable {A}

/-- On an open `V` of `X`, the isomorphism `pushforwardCompSheafPushforwardIso` at a sheaf `G` is
the restriction map of `G` along the equality of `V` with the preimage of its image. -/
@[simp]
lemma pushforwardCompSheafPushforwardIso_hom_app_hom_app (G : X.Sheaf A) (V : Opens X) :
    ((hf.pushforwardCompSheafPushforwardIso A).hom.app G).hom.app (op V) =
      G.obj.map (eqToHom (Opens.map_functor_eq' f hf V).symm).op := by
  have := hf.functor_isContinuous
  exact (Category.comp_id _).trans
    (Functor.sheafPushforwardContinuousComp'_hom_app_hom_app _ _ _ _ _ _ _)

/-- On an open `V` of `X`, the inverse of `pushforwardCompSheafPushforwardIso` at a sheaf `G` is
the restriction map of `G` along the equality of the preimage of the image of `V` with `V`. -/
@[simp]
lemma pushforwardCompSheafPushforwardIso_inv_app_hom_app (G : X.Sheaf A) (V : Opens X) :
    ((hf.pushforwardCompSheafPushforwardIso A).inv.app G).hom.app (op V) =
      G.obj.map (eqToHom (Opens.map_functor_eq' f hf V)).op := by
  have := hf.functor_isContinuous
  exact (Category.id_comp _).trans
    (Functor.sheafPushforwardContinuousComp'_inv_app_hom_app _ _ _ _ _ _ _)

end Topology.IsOpenEmbedding

namespace TopologicalSpace.Opens

variable {X : TopCat.{u}} (U : Opens X) (A : Type v) [Category.{w} A]

/-- Restricting to an open subset `U` the pushforward of a sheaf on `U` along the inclusion gives
back that sheaf, naturally in the sheaf. -/
noncomputable def pushforwardCompSheafRestrictIso :
    TopCat.Sheaf.pushforward A U.inclusion' ⋙ U.sheafRestrict ≅ 𝟭 ((TopCat.of U).Sheaf A) :=
  U.isOpenEmbedding.pushforwardCompSheafPushforwardIso A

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
      G.obj.map (eqToHom (map_functor_eq V).symm).op :=
  U.isOpenEmbedding.pushforwardCompSheafPushforwardIso_hom_app_hom_app G V

/-- On an open `V` of `U`, the inverse of `sheafRestrictPushforwardIso` is the restriction map of
`G` along the equality of the preimage of the image of `V` with `V`. -/
@[simp]
lemma sheafRestrictPushforwardIso_inv_hom_app (G : (TopCat.of U).Sheaf A) (V : Opens U) :
    (U.sheafRestrictPushforwardIso G).inv.hom.app (op V) =
      G.obj.map (eqToHom (map_functor_eq V)).op :=
  U.isOpenEmbedding.pushforwardCompSheafPushforwardIso_inv_app_hom_app G V

end TopologicalSpace.Opens
