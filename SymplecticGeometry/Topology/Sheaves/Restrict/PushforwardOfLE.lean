/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import SymplecticGeometry.Topology.Sheaves.SheafCondition.Sites

/-!
# Restricting a pushforward to an open, through an open of the source over it

Let `f : X ⟶ Y` be continuous, `U` an open of `Y` and `U'` an open of `X` that contains the
preimage `f⁻¹(U)`, and let `e : U' → U` be a continuous map that agrees with `f` on the points of
`U'`. Then `U'` and `f⁻¹(U)` have the same points, and `e⁻¹(V)` is `f⁻¹(V)` for every open `V`
of `U`.
So restricting `f_* G` to `U` is pushing the restriction of `G` to `U'` forward along `e`,
naturally in `G`. For `U' = f⁻¹(U)` and `e` the restriction of `f`, this is
`TopologicalSpace.Opens.pushforwardCompSheafRestrictIsoRestrictPreimage` in
`SymplecticGeometry.Topology.Sheaves.Restrict.Basic`, which is defined as that case of the
isomorphism here; the generality lets `U'` be an open of `X` that is equal to `f⁻¹(U)` as a set but
not as a term.

## Main declarations

* `TopologicalSpace.Opens.pushforwardCompSheafRestrictIsoOfLE f U hU' e he`: the isomorphism
  `f_* ⋙ U.sheafRestrict ≅ U'.sheafRestrict ⋙ e_*`.
* `TopologicalSpace.Opens.pushforwardCompSheafRestrictIsoOfLE_hom_app_hom_app`: on an open `V` of
  `U` it is the restriction map of `G` along the equality
  `functor_obj_map_obj_eq_map_obj_functor_obj` of the image in `X` of `e⁻¹(V)` with `f⁻¹(V)`.

It is built, like Tau Ceti's `TopologicalSpace.Opens.sheafRestrictionCompositionIso`, from
Mathlib's `CategoryTheory.Functor.sheafPushforwardContinuousComp'`.
-/

public section

open CategoryTheory Opposite TopologicalSpace Topology

universe u v w

namespace TopologicalSpace.Opens

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (U : Opens Y) {U' : Opens X}
  (hU' : (Opens.map f).obj U ≤ U') (e : TopCat.of U' ⟶ TopCat.of U)
  (he : ∀ x, (e x : Y) = f x) (A : Type v) [Category.{w} A]

include hU' he in
/-- For `U' ⊇ f⁻¹(U)` and `e : U' → U` that agrees with `f`, the image in `X` of the preimage
under `e` of an open `V` of `U` is the preimage under `f` of the image of `V` in `Y`. -/
theorem functor_obj_map_obj_eq_map_obj_functor_obj (V : Opens U) :
    U'.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj ((Opens.map e).obj V) =
      (Opens.map f).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V) := by
  ext x
  simp only [IsOpenMap.coe_functor_obj, Opens.map_coe, Set.mem_image, Set.mem_preimage,
    SetLike.mem_coe]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e y, hy, he y⟩
  · rintro ⟨z, hz, hzx⟩
    have hx : x ∈ U' := hU' (show f x ∈ U from hzx ▸ z.property)
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    have : e ⟨x, hx⟩ = z := Subtype.ext ((he _).trans hzx.symm)
    -- membership in a preimage is membership of the image, by definition
    exact (congrArg (· ∈ V) this).mpr hz

include hU' he in
/-- **Restricting a pushforward through an open of the source over it.** For `f : X ⟶ Y`, an open
`U` of `Y`, an open `U'` of `X` that contains `f⁻¹(U)` and `e : U' → U` that agrees with `f`,
pushing a sheaf forward along `f` and restricting it to `U` is the same as restricting it to `U'`
and pushing it forward along `e`, naturally in the sheaf: both give the sections of the sheaf over
`f⁻¹(V)`, for `V` open in `U` (`pushforwardCompSheafRestrictIsoOfLE_hom_app_hom_app`). -/
noncomputable def pushforwardCompSheafRestrictIsoOfLE :
    TopCat.Sheaf.pushforward A f ⋙ U.sheafRestrict ≅
      U'.sheafRestrict ⋙ TopCat.Sheaf.pushforward A e :=
  Functor.sheafPushforwardContinuousComp' (F := U.isOpenEmbedding_ofHomVal.functor)
    (G := Opens.map f) (FG := Opens.map e ⋙ U'.isOpenEmbedding_ofHomVal.functor)
    (NatIso.ofComponents (fun V ↦ eqToIso
      (functor_obj_map_obj_eq_map_obj_functor_obj f U hU' e he V).symm) (by intros; rfl)) A _ _ _ ≪≫
    (Functor.sheafPushforwardContinuousComp _ _ A _ _ _).symm

/-- On an open `V` of `U`, the isomorphism `pushforwardCompSheafRestrictIsoOfLE` at a sheaf `G`
on `X` is the restriction map of `G` along the equality
`functor_obj_map_obj_eq_map_obj_functor_obj` of the two descriptions of the preimage of `V` in
`X`. -/
-- Not `@[simp]`: the right side has the type of the left only by unfolding `Opens.sheafRestrict`
-- and `Sheaf.pushforward`.
lemma pushforwardCompSheafRestrictIsoOfLE_hom_app_hom_app (G : X.Sheaf A) (V : Opens U) :
    ((pushforwardCompSheafRestrictIsoOfLE f U hU' e he A).hom.app G).hom.app (op V) =
      G.obj.map (eqToHom (functor_obj_map_obj_eq_map_obj_functor_obj f U hU' e he V)).op := by
  rw [pushforwardCompSheafRestrictIsoOfLE]
  -- `erw`: the instances of continuity in the statement are those of `Opens.sheafRestrict`, which
  -- agree with those of the definition only up to unfolding
  erw [Iso.trans_hom, NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    Category.comp_id, Functor.sheafPushforwardContinuousComp_hom_app_hom_app, Category.id_comp,
    Functor.sheafPushforwardContinuousIso_hom, Functor.sheafPushforwardContinuousNatTrans_app_hom]
  rfl

end TopologicalSpace.Opens
