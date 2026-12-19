/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.Topology.Sheaves.Stalks
public import TauCeti.CategoryTheory.Sites.LocallyConstant.Basic
import Mathlib.Geometry.RingedSpace.Stalks
import Mathlib.Topology.Sheaves.Over
import SymplecticGeometry.Topology.Sheaves.Stalks

/-!
# Restricting sheaves to an open subset

Let `U` be an open subset of a topological space `X`, with inclusion `ι : U → X`. For a sheaf `G`
on `U`, the sections of `ι_* G` on an open `W ⊆ X` are `G(ι⁻¹ W)`, and restricting `ι_* G` back to
`U` evaluates them on the images `ι(V)` of opens `V ⊆ U`. Since `ι` is injective, `ι⁻¹(ι(V)) = V`,
so the restriction of `ι_* G` to `U` is `G` again. This file records this as a natural
isomorphism, first for any open embedding in place of `ι`.

More generally, for a continuous map `f : X ⟶ Y` and an open `U ⊆ Y`, restricting the pushforward
`f_* G` to `U` is pushing forward the restriction of `G` to `f⁻¹(U)` along the restriction
`f⁻¹(U) → U` of `f`, naturally in `G`.

The file also compares stalks: a morphism of sheaves whose restriction to `U` is an isomorphism
is an isomorphism on the stalks at the points of `U`. The proof identifies these stalks with those
of the restrictions by Mathlib's `AlgebraicGeometry.PresheafedSpace.restrictStalkIso`, as Tau
Ceti's `TauCeti.smoothSheafRing.stalkIso` does.
At a point `x` that need not lie in `U`, the unit `F ⟶ ι_* ι^* F` of the adjunction between
restriction and pushforward is still an isomorphism on the stalks at `x` when the restriction maps
of `F` from `V` to `V ⊓ U` are isomorphisms for arbitrarily small open neighbourhoods `V` of `x`:
on such a `V` the unit is that restriction map.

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
* `TopologicalSpace.Opens.pushforwardCompSheafRestrictIsoRestrictPreimage`: for a continuous map
  `f : X ⟶ Y` and an open `U ⊆ Y`, the pushforward along `f` followed by restriction to `U` is
  isomorphic to restriction to `f⁻¹(U)` followed by the pushforward along `f⁻¹(U) → U`, with its
  components on opens (`pushforwardCompSheafRestrictIsoRestrictPreimage_hom_app_hom_app`).
* `TopologicalSpace.Opens.sheafRestrictPushforwardAdjunction`: restriction of sheaves to `U` is left
  adjoint to the pushforward along the inclusion of `U`; its counit is
  `pushforwardCompSheafRestrictIso` (`sheafRestrictPushforwardAdjunction_counit`), so the
  restriction to `U` of the morphism `F ⟶ ι_* G` that it attaches to a morphism of restrictions to
  `U` gives that morphism back
  (`sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIso_hom`).
* `TopologicalSpace.Opens.sheafRestrictPushforwardIsoPushforwardInclusion`: for opens `U ≤ V`, the
  restriction to `V` of the pushforward of a sheaf along `U → X` is its pushforward along `U → V`,
  naturally in the sheaf (`sheafRestrictPushforwardIsoPushforwardInclusion_hom_naturality`). Read
  through it, the restriction to `V` of the morphism that the adjunction attaches to `g` is the
  restricted unit followed by the pushforward of `g` along `U → V`
  (`sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIsoPushforwardInclusion_hom`).
* `TopologicalSpace.Opens.constantSheafCompSheafRestrictIso`: restricting a constant sheaf on `X`
  to `U` gives the constant sheaf on `U` with the same value, naturally in the value.
* `TopologicalSpace.Opens.isIso_stalkFunctor_map_of_isIso_sheafRestrict_map`: a morphism of sheaves
  that restricts to an isomorphism on `U` induces isomorphisms on the stalks at the points of `U`.
* `TopologicalSpace.Opens.isIso_stalkFunctor_map_sheafRestrictPushforwardAdjunction_unit_app`: the
  unit of `sheafRestrictPushforwardAdjunction` at `F` is an isomorphism on the stalks at `x` when
  the restriction maps of `F` from `V` to `V ⊓ U` are isomorphisms for arbitrarily small open
  neighbourhoods `V` of `x`.
* `CategoryTheory.Sheaf.isLocallyConstantIn_opensGrothendieckTopology_iff`: a sheaf on `X` is
  locally constant, in the sense of Tau Ceti's `CategoryTheory.Sheaf.IsLocallyConstantIn`, if and
  only if every point has an open neighbourhood `U` on which its restriction is isomorphic to the
  restriction of a constant sheaf; `locallyConstantSieve_opensGrothendieckTopology_iff` says the
  same of a single inclusion `V ⟶ U`.
* `CategoryTheory.Sheaf.isLocallyConstantIn_opensGrothendieckTopology_iff'` and
  `locallyConstantSieve_opensGrothendieckTopology_iff'`: the same, with the constant sheaf on the
  smaller open in place of the restriction of the constant sheaf on `X`.

The isomorphism is built, like Tau Ceti's `TopologicalSpace.Opens.sheafRestrictionCompositionIso`,
from Mathlib's `CategoryTheory.Functor.sheafPushforwardContinuousComp'`, applied to
`functorCompMapIso`; Tau Ceti's `Topology.IsOpenEmbedding.overPullbackSheafCongrIso` follows
the same pattern. The components of `functorCompMapIso` are those of the counit of Tau Ceti's
`Topology.IsOpenEmbedding.overEquivalence`, given by Mathlib's
`TopologicalSpace.Opens.map_functor_eq'`.

The two lemmas on local constancy are the counterparts, for the site of opens, of Tau Ceti's
`CategoryTheory.Sheaf.locallyConstantSieve_smallEtaleTopology_iff` and
`CategoryTheory.Sheaf.isLocallyConstantIn_smallEtaleTopology_iff`, and their proofs follow the
same steps: Mathlib's `TopologicalSpace.Opens.sheafRestrictSheafEquivOver` takes the place of the
equivalence between sheaves over an étale `V` and étale sheaves on `V`.
The primed forms pass through `constantSheafCompSheafRestrictIso`, which plays the part of Tau
Ceti's `AlgebraicGeometry.Scheme.Hom.smallEtalePullbackConstantSheafIso` there. Unlike that
isomorphism, which Tau Ceti obtains from `CategoryTheory.Functor.sheafPullbackConstantSheafIso`,
it is built directly by the uniqueness of left adjoints: the constant sheaf functor on `X`
followed by restriction to `U`, and the constant sheaf functor on `U`, are both left adjoint to
taking sections over `U`.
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

section RestrictPreimage

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (U : Opens Y) (A : Type v) [Category.{w} A]

/-- For a continuous map `f : X ⟶ Y` and an open `U ⊆ Y`, pushing a sheaf forward along `f` and
restricting it to `U` is the same as restricting it to `f⁻¹(U)` and pushing it forward along the
restriction `f⁻¹(U) → U` of `f`, naturally in the sheaf: both give the sections over the preimage
in `X` of an open of `U`. -/
noncomputable def pushforwardCompSheafRestrictIsoRestrictPreimage :
    TopCat.Sheaf.pushforward A f ⋙ U.sheafRestrict ≅
      ((Opens.map f).obj U).sheafRestrict ⋙
        TopCat.Sheaf.pushforward A (TopCat.ofHom (f.hom.restrictPreimage U) :
          TopCat.of ((Opens.map f).obj U) ⟶ TopCat.of U) :=
  haveI HU : IsOpenEmbedding (TopCat.Hom.hom (TopCat.ofHom ⟨_, continuous_subtypeVal⟩ :
    TopCat.of U ⟶ Y)) := U.isOpenEmbedding
  haveI HV : IsOpenEmbedding (TopCat.Hom.hom (TopCat.ofHom ⟨_, continuous_subtypeVal⟩ :
    TopCat.of ((Opens.map f).obj U) ⟶ X)) := ((Opens.map f).obj U).isOpenEmbedding
  haveI := HU.functor_isContinuous
  haveI := HV.functor_isContinuous
  haveI : (Opens.map (TopCat.ofHom (f.hom.restrictPreimage U) :
      TopCat.of ((Opens.map f).obj U) ⟶ TopCat.of U)).IsContinuous
      (Opens.grothendieckTopology (TopCat.of U))
      (Opens.grothendieckTopology (TopCat.of ((Opens.map f).obj U))) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map _)
      (coverPreserving_opens_map _)
  haveI := Functor.isContinuous_comp
    (Opens.map (TopCat.ofHom (f.hom.restrictPreimage U) :
      TopCat.of ((Opens.map f).obj U) ⟶ TopCat.of U)) HV.isOpenMap.functor
    (Opens.grothendieckTopology (TopCat.of U))
    (Opens.grothendieckTopology (TopCat.of ((Opens.map f).obj U)))
    (Opens.grothendieckTopology X)
  -- both composites of functors on opens send `V ⊆ U` to `f⁻¹(V)`
  Functor.sheafPushforwardContinuousComp' (F := HU.isOpenMap.functor) (G := Opens.map f)
    (NatIso.ofComponents (fun V ↦ eqToIso (by
      ext x
      simp only [Functor.comp_obj, IsOpenMap.coe_functor_obj, Opens.map_coe]
      constructor
      · rintro ⟨v, hv, hvx⟩
        refine ⟨⟨x, ?_⟩, ?_, rfl⟩
        · exact (congrArg (· ∈ U) hvx).mp v.property
        · convert hv using 0
          exact iff_of_eq (congrArg (· ∈ V) (Subtype.ext hvx.symm))
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, hy, rfl⟩)) (by intros; rfl)) A _ _ _ ≪≫
    (Functor.sheafPushforwardContinuousComp _ _ A _ _ _).symm

/-- On an open `V` of `U`, the isomorphism `pushforwardCompSheafRestrictIsoRestrictPreimage` at a
sheaf `G` on `X` is the restriction map of `G` along the equality of the two descriptions of the
preimage of `V` in `X`. -/
@[simp]
lemma pushforwardCompSheafRestrictIsoRestrictPreimage_hom_app_hom_app (G : X.Sheaf A)
    (V : Opens U) :
    ((pushforwardCompSheafRestrictIsoRestrictPreimage f U A).hom.app G).hom.app (op V) =
      G.obj.map (homOfLE (by
        rintro x ⟨y, hy, rfl⟩
        exact ⟨_, hy, rfl⟩) :
          (((Opens.map f).obj U).isOpenEmbedding.isOpenMap.functor.obj
            ((Opens.map (TopCat.ofHom (f.hom.restrictPreimage U) :
              TopCat.of ((Opens.map f).obj U) ⟶ TopCat.of U)).obj V)) ⟶
          (Opens.map f).obj (U.isOpenEmbedding.isOpenMap.functor.obj V)).op := by
  rw [pushforwardCompSheafRestrictIsoRestrictPreimage]
  -- `erw`: the instances of continuity in the statement are those of `Opens.sheafRestrict`, which
  -- agree with those of the definition only up to unfolding
  erw [Iso.trans_hom, NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    Category.comp_id, Functor.sheafPushforwardContinuousComp_hom_app_hom_app, Category.id_comp,
    Functor.sheafPushforwardContinuousIso_hom, Functor.sheafPushforwardContinuousNatTrans_app_hom]
  -- `homOfLE` and `eqToHom` of the same inclusion of opens agree by definition
  rfl

end RestrictPreimage

section ConstantSheaf

variable {X : TopCat.{u}} (U : Opens X) (A : Type v) [Category.{w} A]

/-- Restriction of sheaves to an open subset `U` is left adjoint to the pushforward along the
inclusion `U.inclusion'` of `U`. This is Mathlib's `Adjunction.sheafPushforwardContinuous` applied
to the adjunction `IsOpenMap.adjunction` between taking images and taking preimages of opens. -/
noncomputable def sheafRestrictPushforwardAdjunction :
    U.sheafRestrict ⊣ TopCat.Sheaf.pushforward A U.inclusion' :=
  haveI H : IsOpenEmbedding (TopCat.Hom.hom
    (TopCat.ofHom ⟨_, continuous_subtypeVal⟩ : TopCat.of U ⟶ X)) := U.isOpenEmbedding
  haveI := H.functor_isContinuous
  haveI : (Opens.map (TopCat.ofHom ⟨_, continuous_subtypeVal⟩ : TopCat.of U ⟶ X)).IsContinuous
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology (TopCat.of U)) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map _)
      (coverPreserving_opens_map _)
  H.isOpenMap.adjunction.sheafPushforwardContinuous (E := A) _ _

variable {A}

/-- On an open `W` of `X`, the unit of `sheafRestrictPushforwardAdjunction` at a sheaf `F` is the
restriction map of `F` from `W` to `W ∩ U`, the image of the preimage of `W` in `U`. -/
@[simp]
lemma sheafRestrictPushforwardAdjunction_unit_app_hom_app
    (F : Sheaf (Opens.grothendieckTopology X) A) (W : Opens X) :
    ((U.sheafRestrictPushforwardAdjunction A).unit.app F).hom.app (op W) =
      F.obj.map (homOfLE (Set.image_preimage_subset _ _) :
        U.isOpenEmbedding.isOpenMap.functor.obj ((Opens.map U.inclusion').obj W) ⟶ W).op := by
  have H : IsOpenEmbedding (TopCat.Hom.hom
    (TopCat.ofHom ⟨_, continuous_subtypeVal⟩ : TopCat.of U ⟶ X)) := U.isOpenEmbedding
  have := H.functor_isContinuous
  have : (Opens.map (TopCat.ofHom ⟨_, continuous_subtypeVal⟩ : TopCat.of U ⟶ X)).IsContinuous
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology (TopCat.of U)) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map _)
      (coverPreserving_opens_map _)
  exact Adjunction.sheafPushforwardContinuous_unit_app_hom_app H.isOpenMap.adjunction _ _ F (op W)

variable (A) in
/-- The counit of `sheafRestrictPushforwardAdjunction` is the isomorphism
`pushforwardCompSheafRestrictIso`: restricting to `U` the pushforward of a sheaf on `U` gives back
that sheaf. -/
lemma sheafRestrictPushforwardAdjunction_counit :
    (U.sheafRestrictPushforwardAdjunction A).counit =
      (U.pushforwardCompSheafRestrictIso A).hom := by
  have H : IsOpenEmbedding (TopCat.Hom.hom
    (TopCat.ofHom ⟨_, continuous_subtypeVal⟩ : TopCat.of U ⟶ X)) := U.isOpenEmbedding
  have := H.functor_isContinuous
  have : (Opens.map (TopCat.ofHom ⟨_, continuous_subtypeVal⟩ : TopCat.of U ⟶ X)).IsContinuous
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology (TopCat.of U)) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map _)
      (coverPreserving_opens_map _)
  ext G V
  rw [sheafRestrictPushforwardAdjunction]
  -- `exact` rather than `rw`: the counit lives on sheaves on `(toTopCat X).obj U`, the lemma on
  -- sheaves on `TopCat.of U`, whose category instances agree only up to unfolding
  exact (Adjunction.sheafPushforwardContinuous_counit_app_hom_app H.isOpenMap.adjunction _ _ G
    V).trans
    (U.isOpenEmbedding.pushforwardCompSheafPushforwardIso_hom_app_hom_app G (unop V)).symm

/-- At a sheaf `G` on `U`, the counit of `sheafRestrictPushforwardAdjunction` is the isomorphism
`sheafRestrictPushforwardIso G`. -/
@[simp]
lemma sheafRestrictPushforwardAdjunction_counit_app (G : (TopCat.of U).Sheaf A) :
    (U.sheafRestrictPushforwardAdjunction A).counit.app G =
      (U.sheafRestrictPushforwardIso G).hom := by
  rw [sheafRestrictPushforwardAdjunction_counit, sheafRestrictPushforwardIso]
  -- `exact` rather than `rw`: `Iso.app` is typed with sheaves on `(toTopCat X).obj U`, the
  -- statement with sheaves on `TopCat.of U`, whose category instances agree only up to unfolding
  exact (Iso.app_hom _ _).symm

/-- The counit of `sheafRestrictPushforwardAdjunction` is an isomorphism, so the pushforward of
sheaves along the inclusion of `U` is fully faithful. -/
instance : IsIso (U.sheafRestrictPushforwardAdjunction A).counit := by
  rw [sheafRestrictPushforwardAdjunction_counit]
  exact (U.pushforwardCompSheafRestrictIso A).isIso_hom

variable (A) [HasWeakSheafify (Opens.grothendieckTopology X) A]
  [HasWeakSheafify (Opens.grothendieckTopology U) A]

/-- Restricting to an open subset `U` the constant sheaf on `X` with value `M` gives the constant
sheaf on `U` with value `M`, naturally in `M`. Both functors are left adjoint to taking sections
over `U` (`constantSheafAdj` and `sheafRestrictPushforwardAdjunction`), so they agree by the
uniqueness of left adjoints. -/
noncomputable def constantSheafCompSheafRestrictIso :
    constantSheaf (Opens.grothendieckTopology X) A ⋙ U.sheafRestrict ≅
      constantSheaf (Opens.grothendieckTopology U) A :=
  ((constantSheafAdj _ A Limits.isTerminalTop).comp
      (U.sheafRestrictPushforwardAdjunction A)).leftAdjointUniq
    (constantSheafAdj _ A (Limits.isTerminalTop : Limits.IsTerminal (⊤ : Opens U)))

variable {A}

/-- On global sections, `constantSheafCompSheafRestrictIso` sends the restriction to `U` of the
global section of the constant sheaf on `X` given by `M` to the global section of the constant
sheaf on `U` given by `M`, both being the units of the adjunctions `constantSheafAdj`. -/
@[reassoc]
lemma constantSheafAdj_unit_app_comp_map_comp_constantSheafCompSheafRestrictIso_hom (M : A) :
    (constantSheafAdj _ A Limits.isTerminalTop).unit.app M ≫
      ((constantSheaf (Opens.grothendieckTopology X) A).obj M).obj.map
        (homOfLE le_top : U.isOpenEmbedding.isOpenMap.functor.obj ⊤ ⟶ ⊤).op ≫
      ((U.constantSheafCompSheafRestrictIso A).hom.app M).hom.app (op ⊤) =
    (constantSheafAdj _ A (Limits.isTerminalTop : Limits.IsTerminal (⊤ : Opens U))).unit.app M := by
  have := Adjunction.unit_leftAdjointUniq_hom_app
    ((constantSheafAdj _ A Limits.isTerminalTop).comp (U.sheafRestrictPushforwardAdjunction A))
    (constantSheafAdj _ A (Limits.isTerminalTop : Limits.IsTerminal (⊤ : Opens U))) M
  rw [Adjunction.comp_unit_app (constantSheafAdj _ A Limits.isTerminalTop)
    (U.sheafRestrictPushforwardAdjunction A), Category.assoc] at this
  simp only [Functor.flip_obj_map, ObjectProperty.ι_map,
    sheafRestrictPushforwardAdjunction_unit_app_hom_app] at this
  rw [constantSheafCompSheafRestrictIso]
  exact this

end ConstantSheaf

section Adjunction

variable {X : TopCat.{u}} (U : Opens X) {A : Type v} [Category.{w} A]

/-- The restriction to `U` of the morphism `F ⟶ ι_* G` that `sheafRestrictPushforwardAdjunction`
attaches to the composite of a morphism `f : F|_U ⟶ (ι_* G)|_U` with the isomorphism
`(ι_* G)|_U ≅ G` is `f`. -/
lemma sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIso_hom (F : X.Sheaf A)
    (G : (TopCat.of U).Sheaf A)
    (f : U.sheafRestrict.obj F ⟶
      U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A U.inclusion').obj G)) :
    U.sheafRestrict.map ((U.sheafRestrictPushforwardAdjunction A).homEquiv F G
      (f ≫ (U.sheafRestrictPushforwardIso G).hom)) = f := by
  have h := ((U.sheafRestrictPushforwardAdjunction A).homEquiv_counit
    (g := (U.sheafRestrictPushforwardAdjunction A).homEquiv F G
      (f ≫ (U.sheafRestrictPushforwardIso G).hom))).symm
  rw [Equiv.symm_apply_apply, sheafRestrictPushforwardAdjunction_counit_app] at h
  exact (cancel_mono _).1 h

variable {U} {V : Opens X} (h : U ≤ V)

/-- For opens `U ≤ V` of `X`, restricting to `V` the pushforward of a sheaf `G` on `U` along the
inclusion `U → X` gives the pushforward of `G` along the inclusion `U → V`. -/
noncomputable def sheafRestrictPushforwardIsoPushforwardInclusion (G : (TopCat.of U).Sheaf A) :
    V.sheafRestrict.obj ((TopCat.Sheaf.pushforward A U.inclusion').obj G) ≅
      (TopCat.Sheaf.pushforward A (TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩ :
        TopCat.of U ⟶ TopCat.of V)).obj G :=
  -- the pushforward along `U → X` is the pushforward along `U → V` followed by that along
  -- `V → X`, by definition, since preimages under a composite are preimages of preimages
  V.sheafRestrictPushforwardIso ((TopCat.Sheaf.pushforward A
    (TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩ : TopCat.of U ⟶ TopCat.of V)).obj G)

/-- The isomorphism `sheafRestrictPushforwardIsoPushforwardInclusion` is the isomorphism
`sheafRestrictPushforwardIso` of `V`, at the pushforward of `G` along `U → V`. -/
lemma sheafRestrictPushforwardIsoPushforwardInclusion_def (G : (TopCat.of U).Sheaf A) :
    sheafRestrictPushforwardIsoPushforwardInclusion h G =
      V.sheafRestrictPushforwardIso ((TopCat.Sheaf.pushforward A
        (TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩ :
          TopCat.of U ⟶ TopCat.of V)).obj G) :=
  (rfl)

/-- The isomorphism `sheafRestrictPushforwardIsoPushforwardInclusion` is natural in the sheaf on
`U`. -/
@[reassoc]
lemma sheafRestrictPushforwardIsoPushforwardInclusion_hom_naturality
    {G G' : (TopCat.of U).Sheaf A} (g : G ⟶ G') :
    V.sheafRestrict.map ((TopCat.Sheaf.pushforward A U.inclusion').map g) ≫
        (sheafRestrictPushforwardIsoPushforwardInclusion h G').hom =
      (sheafRestrictPushforwardIsoPushforwardInclusion h G).hom ≫
        (TopCat.Sheaf.pushforward A
          (TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩ :
            TopCat.of U ⟶ TopCat.of V)).map g :=
  (V.pushforwardCompSheafRestrictIso A).hom.naturality
    ((TopCat.Sheaf.pushforward A
      (TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩ :
        TopCat.of U ⟶ TopCat.of V)).map g)

/-- For opens `U ≤ V` of `X`, the restriction to `V` of the morphism `F ⟶ ι_* G` that
`sheafRestrictPushforwardAdjunction` attaches to a morphism `g : F|_U ⟶ G`, read on `V` as a
morphism to the pushforward of `G` along `κ : U → V`, is the restriction to `V` of the unit at `F`,
read in the same way, followed by the pushforward of `g` along `κ`. -/
@[reassoc]
lemma sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIsoPushforwardInclusion_hom
    (F : X.Sheaf A) (G : (TopCat.of U).Sheaf A) (g : U.sheafRestrict.obj F ⟶ G) :
    V.sheafRestrict.map ((U.sheafRestrictPushforwardAdjunction A).homEquiv F G g) ≫
        (sheafRestrictPushforwardIsoPushforwardInclusion h G).hom =
      V.sheafRestrict.map ((U.sheafRestrictPushforwardAdjunction A).unit.app F) ≫
        (sheafRestrictPushforwardIsoPushforwardInclusion h (U.sheafRestrict.obj F)).hom ≫
        (TopCat.Sheaf.pushforward A
          (TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩ :
            TopCat.of U ⟶ TopCat.of V)).map g := by
  refine (congrArg (fun f ↦ V.sheafRestrict.map f ≫ _)
    ((U.sheafRestrictPushforwardAdjunction A).homEquiv_unit F G g)).trans ?_
  refine (congrArg (· ≫ _) (V.sheafRestrict.map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
  exact congrArg (_ ≫ ·) (sheafRestrictPushforwardIsoPushforwardInclusion_hom_naturality h g)

end Adjunction

section Stalks

variable {C : Type u} [Category.{v} C] [Limits.HasColimits C] {X : TopCat.{v}} (U : Opens X)

/-- If a morphism of sheaves `φ` restricts to an isomorphism on an open subset `U`, then it induces
an isomorphism on the stalk at every point of `U`. -/
theorem isIso_stalkFunctor_map_of_isIso_sheafRestrict_map {F G : TopCat.Sheaf C X} (φ : F ⟶ G)
    [IsIso (U.sheafRestrict.map φ)] {x : X} (hx : x ∈ U) :
    IsIso ((TopCat.Presheaf.stalkFunctor C x).map φ.hom) := by
  let eF := (AlgebraicGeometry.PresheafedSpace.mk X F.presheaf).restrictStalkIso
    U.isOpenEmbedding ⟨x, hx⟩
  let eG := (AlgebraicGeometry.PresheafedSpace.mk X G.presheaf).restrictStalkIso
    U.isOpenEmbedding ⟨x, hx⟩
  have e : eF.hom ≫ (TopCat.Presheaf.stalkFunctor C x).map φ.hom =
      (TopCat.Presheaf.stalkFunctor C _).map (U.sheafRestrict.map φ).hom ≫ eG.hom := by
    refine TopCat.Presheaf.stalk_hom_ext _ fun V hxV ↦ ?_
    -- `erw`: the point is typed in `U`, the lemma in the carrier of `PresheafedSpace.restrict`
    erw [AlgebraicGeometry.PresheafedSpace.restrictStalkIso_hom_eq_germ_assoc,
      TopCat.Presheaf.stalkFunctor_map_germ_assoc, TopCat.Presheaf.stalkFunctor_map_germ]
    exact congrArg (_ ≫ ·) (AlgebraicGeometry.PresheafedSpace.restrictStalkIso_hom_eq_germ
      (AlgebraicGeometry.PresheafedSpace.mk X G.presheaf) _ V _ hxV).symm
  have hφ : IsIso (U.sheafRestrict.map φ).hom :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map (U.sheafRestrict.map φ)))
  have : IsIso (eF.hom ≫ (TopCat.Presheaf.stalkFunctor C x).map φ.hom) := by
    rw [e]; exact IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ _ _ hφ) (Iso.isIso_hom eG)
  exact IsIso.of_isIso_comp_left eF.hom _

/-- Let `F` be a sheaf on `X` and `x` a point of `X`, not necessarily in `U`. If every open
neighbourhood of `x` contains an open neighbourhood `V` of `x` on which the restriction map of `F`
from `V` to `V ⊓ U` is an isomorphism, then the unit `F ⟶ ι_* ι^* F` of
`sheafRestrictPushforwardAdjunction` induces an isomorphism on the stalks at `x`. -/
theorem isIso_stalkFunctor_map_sheafRestrictPushforwardAdjunction_unit_app (F : TopCat.Sheaf C X)
    {x : X} (h : ∀ W : Opens X, x ∈ W → ∃ V ≤ W, x ∈ V ∧
      IsIso (F.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op)) :
    IsIso ((TopCat.Presheaf.stalkFunctor C x).map
      ((U.sheafRestrictPushforwardAdjunction C).unit.app F).hom) := by
  refine TopCat.Presheaf.isIso_stalkFunctor_map_of_forall_exists_isIso_app _ fun W hxW ↦ ?_
  obtain ⟨V, hVW, hxV, hV⟩ := h W hxW
  refine ⟨V, hVW, hxV, ?_⟩
  have e : F.presheaf.map (homOfLE (Set.image_preimage_subset _ _) :
      U.isOpenEmbedding.isOpenMap.functor.obj ((Opens.map U.inclusion').obj V) ⟶ V).op =
        F.presheaf.map (homOfLE inf_le_left).op ≫
          F.presheaf.map (eqToHom (functor_map_eq_inf U V)).op := by
    rw [← Functor.map_comp, ← op_comp]
    congr 2
  have : IsIso (F.presheaf.map (eqToHom (functor_map_eq_inf U V)).op) := inferInstance
  rw [sheafRestrictPushforwardAdjunction_unit_app_hom_app]
  exact e ▸ IsIso.comp_isIso' hV this

end Stalks

end TopologicalSpace.Opens

namespace CategoryTheory.Sheaf

variable {X : TopCat.{u}} {A : Type v} [Category.{w} A]
  [HasWeakSheafify (Opens.grothendieckTopology X) A]

/-- On the site of opens of `X`, an inclusion `V ⟶ U` belongs to `F.locallyConstantSieve P U`
if and only if the restriction of `F` to `V` is isomorphic to the restriction to `V` of the
constant sheaf with value some `M` satisfying `P`. -/
lemma locallyConstantSieve_opensGrothendieckTopology_iff
    (F : Sheaf (Opens.grothendieckTopology X) A) (P : ObjectProperty A) {U V : Opens X}
    (g : V ⟶ U) :
    F.locallyConstantSieve P U g ↔ ∃ M, P M ∧ Nonempty (V.sheafRestrict.obj F ≅
      V.sheafRestrict.obj ((constantSheaf (Opens.grothendieckTopology X) A).obj M)) := by
  rw [locallyConstantSieve_apply]
  refine exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
  let e := Opens.sheafRestrictSheafEquivOver (A := A) V
  exact ⟨fun ⟨i⟩ ↦ ⟨V.sheafEquivOver.inverse.preimageIso (e.app F ≪≫ i ≪≫ (e.app _).symm)⟩,
    fun ⟨i⟩ ↦ ⟨(e.app F).symm ≪≫ V.sheafEquivOver.inverse.mapIso i ≪≫ e.app _⟩⟩

/-- **Local constancy on the site of opens.** A sheaf `F` on a topological space `X` is locally
constant with values in `P` if and only if every point of `X` has an open neighbourhood `U` on
which `F` is isomorphic to the restriction of the constant sheaf with value some `M` satisfying
`P`. -/
lemma isLocallyConstantIn_opensGrothendieckTopology_iff
    (F : Sheaf (Opens.grothendieckTopology X) A) (P : ObjectProperty A) :
    F.IsLocallyConstantIn (Opens.grothendieckTopology X) P ↔
      ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ M, P M ∧ Nonempty (U.sheafRestrict.obj F ≅
        U.sheafRestrict.obj ((constantSheaf (Opens.grothendieckTopology X) A).obj M)) := by
  rw [isLocallyConstantIn_iff_of_isTerminal _ _ Limits.isTerminalTop,
    Opens.mem_grothendieckTopology]
  simp only [locallyConstantSieve_opensGrothendieckTopology_iff]
  exact ⟨fun h x ↦ (h x trivial).elim fun U ⟨_, hU, hx⟩ ↦ ⟨U, hx, hU⟩,
    fun h x _ ↦ (h x).elim fun U ⟨hx, hU⟩ ↦ ⟨U, homOfLE le_top, hU, hx⟩⟩

/-- On the site of opens of `X`, an inclusion `V ⟶ U` belongs to `F.locallyConstantSieve P U`
if and only if the restriction of `F` to `V` is isomorphic to the constant sheaf on `V` with value
some `M` satisfying `P`. This is `locallyConstantSieve_opensGrothendieckTopology_iff` with the
constant sheaf on `V` in place of the restriction of the constant sheaf on `X`. -/
lemma locallyConstantSieve_opensGrothendieckTopology_iff'
    (F : Sheaf (Opens.grothendieckTopology X) A) (P : ObjectProperty A) {U V : Opens X}
    (g : V ⟶ U) [HasWeakSheafify (Opens.grothendieckTopology V) A] :
    F.locallyConstantSieve P U g ↔ ∃ M, P M ∧ Nonempty (V.sheafRestrict.obj F ≅
      (constantSheaf (Opens.grothendieckTopology V) A).obj M) := by
  rw [locallyConstantSieve_opensGrothendieckTopology_iff]
  exact exists_congr fun M ↦ and_congr_right fun _ ↦
    ⟨fun ⟨i⟩ ↦ ⟨i ≪≫ (V.constantSheafCompSheafRestrictIso A).app M⟩,
      fun ⟨i⟩ ↦ ⟨i ≪≫ ((V.constantSheafCompSheafRestrictIso A).app M).symm⟩⟩

/-- A sheaf `F` on a topological space `X` is locally constant with values in `P` if and only if
every point of `X` has an open neighbourhood `U` such that the restriction of `F` to `U` is
isomorphic to the constant sheaf on `U` with value some `M` satisfying `P`. This is
`isLocallyConstantIn_opensGrothendieckTopology_iff` with the constant sheaf on `U` in place of the
restriction of the constant sheaf on `X`. -/
lemma isLocallyConstantIn_opensGrothendieckTopology_iff'
    (F : Sheaf (Opens.grothendieckTopology X) A) (P : ObjectProperty A)
    [∀ U : Opens X, HasWeakSheafify (Opens.grothendieckTopology U) A] :
    F.IsLocallyConstantIn (Opens.grothendieckTopology X) P ↔
      ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ M, P M ∧ Nonempty (U.sheafRestrict.obj F ≅
        (constantSheaf (Opens.grothendieckTopology U) A).obj M) := by
  rw [isLocallyConstantIn_opensGrothendieckTopology_iff]
  exact forall_congr' fun x ↦ exists_congr fun U ↦ and_congr_right fun _ ↦
    exists_congr fun M ↦ and_congr_right fun _ ↦
      ⟨fun ⟨i⟩ ↦ ⟨i ≪≫ (U.constantSheafCompSheafRestrictIso A).app M⟩,
        fun ⟨i⟩ ↦ ⟨i ≪≫ ((U.constantSheafCompSheafRestrictIso A).app M).symm⟩⟩

end CategoryTheory.Sheaf
