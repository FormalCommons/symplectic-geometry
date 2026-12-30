/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.Topology.Sheaves.Stalks
public import SymplecticGeometry.CategoryTheory.Sites.Continuous
public import SymplecticGeometry.CategoryTheory.Sites.Whiskering
public import SymplecticGeometry.Topology.Sheaves.Pushforward
public import SymplecticGeometry.Topology.Sheaves.Restrict.Stalks
public import SymplecticGeometry.Topology.Sheaves.Stalks
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom
import SymplecticGeometry.CategoryTheory.Limits.Preserves.Limits

/-!
# Stalks, pushforwards and pullbacks of a sheaf composed with a functor

For a functor `G : A ⥤ B` and a presheaf `F` on a space `X` with values in `A`, the presheaf
`F ⋙ G` has the stalk `G(F_x)` at `x` whenever `G` preserves the colimits that define stalks at
`x`, for instance when `G` preserves filtered colimits: the stalk of `F ⋙ G` is the colimit of
`G` applied to the diagram whose colimit is `F_x`, and the isomorphism is Mathlib's
`CategoryTheory.Limits.preservesColimitIso`. This file names it, with its germ lemma, its
naturality in the presheaf and in the functor, and its form for a composite functor. For a sheaf
`F`, the underlying presheaf of Mathlib's composite `(CategoryTheory.sheafCompose _ G).obj F` is
`F.obj ⋙ G`, so the same isomorphism gives its stalks.

The main example is the twist `Hom(L, F)` of a sheaf `F` of modules over a commutative ring `k`
by a `k`-module `L`, the sheaf `(sheafCompose _ (ihom (ModuleCat.of k L))).obj F` whose sections
over `U` are the linear maps `L ⟶ F(U)`. When `L` is finitely presented, for instance finite and
free, `ihom L` preserves filtered colimits (`ModuleCat.preservesFilteredColimits_ihom`), so the
stalk of `Hom(L, F)` at `x` is `Hom(L, F_x)`, the germ of `φ : L ⟶ F(U)` going to the map
`l ↦ germ_x (φ l)`.

Composing a sheaf with `G` also commutes with the pushforward along a continuous map `f` and with
the restriction to an open set `U` of `X`. Both are cases of
`CategoryTheory.Functor.sheafPushforwardContinuousCompSheafComposeIso`, from
`SymplecticGeometry.CategoryTheory.Sites.Continuous`: Mathlib's pushforward along `f` is the
`sheafPushforwardContinuous` of `Opens.map f`, and its restriction to `U` is that of the functor
`IsOpenMap.functor` of the inclusion of `U`. This file reads that isomorphism through the
identifications of sections and stalks that Mathlib and this library give for these functors.
Both `G ∘ f_* F` and `f_* (G ∘ F)` have the sections `G(F(f⁻¹ U))` over `U`, read through
`TopCat.Sheaf.pushforwardObjObjIso`, and the isomorphism, named
`TopCat.Sheaf.pushforwardSheafComposeIso` at a sheaf `F`, is the identity on them. So it is
natural in `G` (`TopCat.Sheaf.sheafCompose_map_app_comp_pushforwardSheafComposeIso_hom`) and
compatible with the currying `CategoryTheory.Sheaf.sheafComposeIhomTensorIso`
(`TopCat.Sheaf.sheafComposeIhomTensorIso_hom_app_comp_pushforwardSheafComposeIso_hom`) and with
the swap of twists `CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso`
(`TopCat.Sheaf.sheafComposeIhomCompIhomIso_hom_app_comp_pushforwardSheafComposeIso_hom`). The
isomorphism for a restriction is read on stalks in
`SymplecticGeometry.Topology.Sheaves.Restrict.Compose`.

Composing with `G` is also compared with the sheaf pullback `f^*` along `f : X ⟶ Y`, for sheaves
with values in concrete categories as Mathlib's `TopCat.Sheaf.pullback` requires. The comparison
morphism `f^* (G ∘ F) ⟶ G ∘ f^* F`, natural in `F`, is the mate, in the sense of Mathlib's
`CategoryTheory.mateEquiv`, of the isomorphism `G ∘ f_* ≅ f_* ∘ G` above, through the
adjunctions `f^* ⊣ f_*` for both categories of values. On stalks at `x`, read through Tau Ceti's
`TopCat.Sheaf.stalkPullbackIso` and `stalkCompIso`, both sides are `G(F_(f x))` and the
comparison is the identity there; so it is an isomorphism when `G` preserves the colimits that
define the stalks at every point of `X` and of `Y`, by Mathlib's
`TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso`. This holds when `G` preserves filtered
colimits; so for the twist by a finitely presented module `L`, the pullback of `Hom(L, F)` is
`Hom(L, f^* F)`.

The comparison is natural in the functor `G`, and for a composite `G ⋙ G'` it is the comparison
for `G'` followed by `G'` applied to the comparison for `G`; both are checked on sections against
the unit of `f^* ⊣ f_*`, by `TopCat.Sheaf.pullback_hom_ext`. Together they show that the
comparison for the twist `Hom(L₁ ⊗ L₂, -)` matches those for `Hom(L₁, -)` and `Hom(L₂, -)` under
the currying isomorphism `CategoryTheory.Sheaf.sheafComposeIhomTensorIso`, which is the image of
`MonoidalClosed.ihomCurryNatIso` followed by `CategoryTheory.sheafComposeCompIso`. The comparison
is also compatible with composing continuous maps: along `h = f ≫ g` it is the comparison along
`g` pulled back by `f`, followed by the comparison along `f`, read through Tau Ceti's
`TopCat.Sheaf.pullbackCompIsoOfEq`; this is checked the same way, with the unit for a composite
map from `TopCat.Sheaf.pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app`.
Along the identity of `X`, the comparison followed by `G` applied to Tau Ceti's
`TopCat.Sheaf.pullbackIdIso` is `TopCat.Sheaf.pullbackIdIso` for `G ∘ F`, checked the same way
with `TopCat.Sheaf.pullbackPushforwardUnit_id_app_comp_pullbackIdIso_hom_app_hom_app`.

## Main declarations

* `TopCat.Presheaf.stalkCompIso`: the isomorphism `(F ⋙ G)_x ≅ G(F_x)`, with its germ lemma
  `TopCat.Presheaf.germ_stalkCompIso_hom` and its naturality in the presheaf and in the functor
  (`TopCat.Presheaf.stalkFunctor_map_whiskerLeft_comp_stalkCompIso_hom`, with its form for
  `CategoryTheory.sheafCompose_map`). So composing with `G` keeps a morphism of sheaves an
  isomorphism on a stalk (`TopCat.Presheaf.isIso_stalkFunctor_map_sheafCompose_map`).
* `TopCat.Presheaf.stalkCompIso_hom_stalkFunctor_map_sheafCompose_map_pre_app_hom_apply`: its form
  for precomposition `MonoidalClosed.pre u` with a morphism of modules.
* `TopCat.Presheaf.stalkCompIso_comp`: `stalkCompIso` for a composite functor `G ⋙ G'` is
  `stalkCompIso G'` followed by `G'` applied to `stalkCompIso G`, the case for stalks of
  `CategoryTheory.preservesColimitIso_comp`.
* `TopCat.Presheaf.stalkFunctor_map_sheafComposeIhomTensorIso_hom_app_hom_comp`: on stalks, the
  isomorphism `Hom(L ⊗ L', F) ≅ Hom(L', Hom(L, F))` of
  `CategoryTheory.Sheaf.sheafComposeIhomTensorIso` is internal currying at the stalk `F_x`.
* `TopCat.Presheaf.stalkCompIso_hom_stalkFunctor_map_sheafComposeIhomTensorIso_hom_apply_pre`: for
  a morphism `u : L ⊗ L' ⟶ N` out of the monoidal product, the precomposition
  `Hom(N, F) ⟶ Hom(L ⊗ L', F)` with `u` followed by that currying sends, on stalks, a linear map
  `g : N ⟶ F_x` to `l' ↦ (l ↦ g (u (l ⊗ l')))`.
* `TopCat.Presheaf.stalkCompIso_ihom_hom_germ_apply`: the isomorphism on germs for the twist
  `F ⋙ ihom L` of a presheaf of modules by a module.
* `TopCat.Sheaf.pushforwardSheafComposeIso`: the isomorphism `G ∘ f_* F ≅ f_* (G ∘ F)` at a sheaf
  `F`, with its source and target in the forms these sheaves occur in, so that the lemmas below
  can be rewritten with and reassociated.
* `TopCat.Sheaf.pushforwardSheafComposeIso_hom_hom_app`: that isomorphism on sections is the
  identity, as is its inverse (`TopCat.Sheaf.pushforwardSheafComposeIso_inv_hom_app`); read
  through the identifications of the sections of a pushforward, this is
  `TopCat.Sheaf.pushforwardSheafComposeIso_hom_hom_app_comp_pushforwardObjObjIso_hom`, with its
  form for the inverse.
* `TopCat.Sheaf.stalkFunctor_map_pushforwardSheafComposeIso_hom_hom_comp`: the same isomorphism on
  stalks, read through `TopCat.Presheaf.stalkPushforward`.
* `TopCat.Sheaf.stalkFunctor_map_sheafCompose_map_comp_pushforwardSheafComposeIso_hom_hom`: after
  the composite with `G` of a morphism `α : P ⟶ f_* F`, that isomorphism on stalks is `G` applied
  to the stalk map of `α` and to the comparison map; for the twist by a module, on germs,
  `TopCat.Sheaf.stalkCompIso_ihom_stalkPushforward_pushforwardSheafComposeIso_hom_apply`.
* `TopCat.Sheaf.pullbackSheafComposeComparison`: the comparison `f^* (G ∘ F) ⟶ G ∘ f^* F`, with
  its form on sections against the unit of `f^* ⊣ f_*`
  (`Sheaf.pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app`)
  and on stalks
  (`Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackSheafComposeComparison_app_hom`).
* `TopCat.Sheaf.pullbackSheafComposeIso`: the comparison as an isomorphism, for a functor `G`
  that preserves the colimits defining the stalks at every point of `X` and of `Y`, for instance
  one that preserves filtered colimits. Its inverse on stalks is
  `TopCat.Sheaf.stalkFunctor_map_pullbackSheafComposeIso_inv_app_hom_comp_stalkPullbackIso_inv`,
  and the isomorphism itself on stalks
  `TopCat.Sheaf.stalkFunctor_map_pullbackSheafComposeIso_hom_app_hom_comp_stalkCompIso_hom`.
  Their forms on germs for the twist by a module are in
  `SymplecticGeometry.Topology.Sheaves.Pullback.Ihom.Basic`.
* `TopCat.Sheaf.pullbackSheafComposeIso_hom_naturality`: the isomorphism is natural in the sheaf,
  with the composite functors unfolded.
* `TopCat.Sheaf.pullbackSheafComposeComparison_naturality`: the comparison is natural in `G`,
  with its form at a sheaf, `TopCat.Sheaf.pullbackSheafComposeComparison_naturality_app`.
* `TopCat.Sheaf.pullbackSheafComposeComparison_comp_app`: the comparison for `G ⋙ G'`, read
  through `CategoryTheory.sheafComposeCompIso`.
* `TopCat.Sheaf.pullbackSheafComposeComparison_ihom_tensor_app`: the comparison is compatible
  with currying the twists, `CategoryTheory.Sheaf.sheafComposeIhomTensorIso`.
* `TopCat.Sheaf.pullbackSheafComposeIso_sheafComposeIhomTensorIso_trans`: for sheaves of
  modules, composites of a twist moved past a pullback, a precomposition followed by currying, a
  morphism under the twist and a twist moved back compose along two steps, given that the
  precompositions and the morphisms do.
* `TopCat.Sheaf.pullbackSheafComposeComparison_app_of_comp_eq`: the comparison along a composite
  `f ≫ g = h`, read through `TopCat.Sheaf.pullbackCompIsoOfEq`, with its form for the isomorphism,
  `TopCat.Sheaf.pullbackSheafComposeIso_hom_app_of_comp_eq`, and that form solved for the
  isomorphism along `h`,
  `TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp_pullbackSheafComposeIso_hom_app`, and solved for
  the pullback by `f` of the isomorphism along `g`,
  `TopCat.Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullback_map_pullbackSheafComposeIso_hom_app`.
* `TopCat.Sheaf.pullback_map_comp_pullbackSheafComposeIso_hom_app_comp_of_comp_eq`: pulling
  back a morphism into `G ∘ j^* F` along a composite `a ≫ b` in two steps.
* `TopCat.Sheaf.pullbackSheafComposeComparison_app_id`: the comparison along `𝟙 X`, read through
  `TopCat.Sheaf.pullbackIdIso`, with its form for the isomorphism,
  `TopCat.Sheaf.pullbackSheafComposeIso_hom_app_id`.
* `TopCat.Sheaf.pullbackSheafComposeIso_app_trans_sheafCompose_mapIso_comp`: along `f ≫ g = h`,
  it moves `G` past a composite of isomorphisms `f^* F₁ ≅ F₀`, `g^* F₂ ≅ F₁` one step at a time.
* `TopCat.Sheaf.pullbackSheafComposeComparison_app_comp_sheafComposeIhomIsoOfIsoUnit_hom`: the
  comparison for a twist `Hom(L, -)` by `L ≅ 𝟙_ A` commutes with removing the twist
  (`CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit`), with its form for the inverse of the
  isomorphism,
  `TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_map_sheafComposeIhomIsoOfIsoUnit_hom`.
* The same coherences for the inverse of `TopCat.Sheaf.pullbackSheafComposeIso`, the form used
  by composites that move a twist from outside a pullback to inside it: its naturality in `G`,
  `TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullback_map_sheafCompose_map_app`, and in
  the sheaf, `TopCat.Sheaf.pullbackSheafComposeIso_inv_naturality`; its compatibility with the
  currying of twists after a natural transformation `G ⟶ Hom(L₁ ⊗ L₂, -)`,
  `TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_sheafComposeIhomTensorIso_hom_app`; and its
  form along a composite `f ≫ g = h`,
  `TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app`, with that
  form solved for its first two morphisms,
  `TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullback_map_inv_app`, and along a
  commutative square,
  `TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullback_map_inv_app_of_comm`.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe v w w' u

namespace TopCat

section Stalk

variable {X : TopCat.{u}} {A : Type v} {B : Type w} [Category.{u} A] [Category.{u} B]
  [HasColimits A] [HasColimits B] (G : A ⥤ B) (x : X)
  [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]

namespace Presheaf

/-- For a functor `G` that preserves the colimits defining stalks at `x`, the stalk at `x` of the
composite presheaf `F ⋙ G` is `G` applied to the stalk of `F`. -/
noncomputable def stalkCompIso (F : X.Presheaf A) : stalk (F ⋙ G) x ≅ G.obj (F.stalk x) :=
  (preservesColimitIso G ((OpenNhds.inclusion x).op ⋙ F)).symm

/-- The isomorphism `stalkCompIso` is the inverse of Mathlib's `preservesColimitIso` for the
diagram whose colimit is the stalk of `F` at `x`. -/
theorem stalkCompIso_def (F : X.Presheaf A) :
    stalkCompIso G x F = (preservesColimitIso G ((OpenNhds.inclusion x).op ⋙ F)).symm :=
  (rfl)

/-- The germ map of `F ⋙ G` over `U`, followed by `stalkCompIso`, is `G` applied to the germ map
of `F` over `U`. -/
@[reassoc (attr := simp)]
theorem germ_stalkCompIso_hom (F : X.Presheaf A) (U : Opens X) (hx : x ∈ U) :
    germ (F ⋙ G) U x hx ≫ (stalkCompIso G x F).hom = G.map (F.germ U x hx) := by
  rw [stalkCompIso_def, Iso.symm_hom]
  exact ι_preservesColimitIso_inv G ((OpenNhds.inclusion x).op ⋙ F) (op ⟨U, hx⟩)

/-- `G` applied to the germ map of `F` over `U`, followed by the inverse of `stalkCompIso`, is
the germ map of `F ⋙ G` over `U`. -/
@[reassoc (attr := simp)]
theorem germ_stalkCompIso_inv (F : X.Presheaf A) (U : Opens X) (hx : x ∈ U) :
    G.map (F.germ U x hx) ≫ (stalkCompIso G x F).inv = germ (F ⋙ G) U x hx := by
  rw [Iso.comp_inv_eq, germ_stalkCompIso_hom]

/-- The isomorphism `stalkCompIso` is natural in the presheaf. -/
@[reassoc]
theorem stalkCompIso_hom_naturality {F F' : X.Presheaf A} (α : F ⟶ F') :
    (stalkFunctor B x).map (Functor.whiskerRight α G) ≫ (stalkCompIso G x F').hom =
      (stalkCompIso G x F).hom ≫ G.map ((stalkFunctor A x).map α) := by
  refine stalk_hom_ext (F ⋙ G) fun U hx ↦ ?_
  rw [stalkFunctor_map_germ_assoc, Functor.whiskerRight_app, germ_stalkCompIso_hom,
    germ_stalkCompIso_hom_assoc, ← G.map_comp, ← G.map_comp, stalkFunctor_map_germ]

/-- `stalkCompIso_hom_naturality` for sheaves composed with `G` through Mathlib's
`CategoryTheory.sheafCompose`: the stalk map of `(sheafCompose _ G).map α` comes first. Its two
sides meet the stalk maps of morphisms of sheaves, so that its `_assoc` form rewrites next to
them. -/
@[reassoc]
theorem stalkFunctor_map_sheafCompose_map_hom_comp_stalkCompIso_hom
    [(Opens.grothendieckTopology X).HasSheafCompose G] {F F' : X.Sheaf A} (α : F ⟶ F') :
    (stalkFunctor B x).map ((sheafCompose _ G).map α).hom ≫ (stalkCompIso G x F'.presheaf).hom =
      (stalkCompIso G x F.presheaf).hom ≫ G.map ((stalkFunctor A x).map α.hom) := by
  rw [sheafCompose_map_hom]
  -- the presheaf of `(sheafCompose _ G).obj F` is `F.presheaf ⋙ G` (`sheafCompose_obj_obj`)
  exact stalkCompIso_hom_naturality G x α.hom

/-- For a functor `G` that preserves the colimits defining the stalks at `x`, the composite
`(sheafCompose _ G).map α` of a morphism `α` of sheaves with `G` is an isomorphism on the stalk at
`x` when `α` is one, since `stalkCompIso` identifies its stalk map with `G` applied to that of `α`
(`stalkFunctor_map_sheafCompose_map_hom_comp_stalkCompIso_hom`). -/
theorem isIso_stalkFunctor_map_sheafCompose_map
    [(Opens.grothendieckTopology X).HasSheafCompose G] {F F' : X.Sheaf A} (α : F ⟶ F')
    [IsIso ((stalkFunctor A x).map α.hom)] :
    IsIso ((stalkFunctor B x).map ((sheafCompose _ G).map α).hom) :=
  IsIso.of_isIso_fac_right (stalkFunctor_map_sheafCompose_map_hom_comp_stalkCompIso_hom G x α)

/-- For a specialization `x ⤳ y`, read through `stalkCompIso` at `y` and at `x`, Mathlib's map
`TopCat.Presheaf.stalkSpecializes` from the stalk at `y` to the stalk at `x` of `F ⋙ G` is `G`
applied to that of `F`. -/
@[reassoc]
theorem stalkSpecializes_comp_stalkCompIso_hom (F : X.Presheaf A) {y : X}
    [PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G] (h : x ⤳ y) :
    stalkSpecializes (F ⋙ G) h ≫ (stalkCompIso G x F).hom =
      (stalkCompIso G y F).hom ≫ G.map (F.stalkSpecializes h) := by
  refine stalk_hom_ext _ fun U hy ↦ ?_
  rw [germ_stalkSpecializes_assoc, germ_stalkCompIso_hom, germ_stalkCompIso_hom_assoc,
    ← G.map_comp, germ_stalkSpecializes]

variable {G} in
/-- The isomorphism `stalkCompIso` is natural in the functor: for a natural transformation
`η : G ⟶ G'`, the stalk map at `x` of the whiskered morphism `F ⋙ G ⟶ F ⋙ G'` is `η` at the stalk
of `F`. -/
@[reassoc]
theorem stalkFunctor_map_whiskerLeft_comp_stalkCompIso_hom {G' : A ⥤ B}
    [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G'] (η : G ⟶ G') (F : X.Presheaf A) :
    (stalkFunctor B x).map (Functor.whiskerLeft F η) ≫ (stalkCompIso G' x F).hom =
      (stalkCompIso G x F).hom ≫ η.app (F.stalk x) := by
  refine stalk_hom_ext (F ⋙ G) fun U hx ↦ ?_
  rw [stalkFunctor_map_germ_assoc, Functor.whiskerLeft_app, germ_stalkCompIso_hom,
    germ_stalkCompIso_hom_assoc, η.naturality]

variable {G} in
/-- `stalkFunctor_map_whiskerLeft_comp_stalkCompIso_hom` for sheaves composed with `G` and `G'`
through Mathlib's `CategoryTheory.sheafCompose`: read through `stalkCompIso` for `G` and for `G'`,
the stalk map at `x` of `(sheafCompose_map _ η).app F` is `η` at the stalk of `F`. -/
@[reassoc]
theorem stalkFunctor_map_sheafCompose_map_app_hom_comp_stalkCompIso_hom {G' : A ⥤ B}
    [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G']
    [(Opens.grothendieckTopology X).HasSheafCompose G]
    [(Opens.grothendieckTopology X).HasSheafCompose G'] (η : G ⟶ G') (F : X.Sheaf A) :
    (stalkFunctor B x).map ((sheafCompose_map _ η).app F).hom ≫
        (stalkCompIso G' x F.presheaf).hom =
      (stalkCompIso G x F.presheaf).hom ≫ η.app (F.presheaf.stalk x) := by
  rw [sheafCompose_map_app_hom]
  exact stalkFunctor_map_whiskerLeft_comp_stalkCompIso_hom x η F.presheaf

/-- For functors `G : A ⥤ B` and `G' : B ⥤ D` that both preserve the colimits defining stalks at
`x`, the isomorphism `stalkCompIso` for the composite `G ⋙ G'` is `stalkCompIso G'` for the
presheaf `F ⋙ G`, followed by `G'` applied to `stalkCompIso G` for `F`. -/
theorem stalkCompIso_comp {D : Type w'} [Category.{u} D] [HasColimits D] (G' : B ⥤ D)
    [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G'] (F : X.Presheaf A) :
    stalkCompIso (G ⋙ G') x F = stalkCompIso G' x (F ⋙ G) ≪≫ G'.mapIso (stalkCompIso G x F) := by
  rw [stalkCompIso_def, preservesColimitIso_comp, Iso.trans_symm, ← Functor.mapIso_symm,
    ← stalkCompIso_def G x F]
  -- the diagrams `((OpenNhds.inclusion x).op ⋙ F) ⋙ G` and `(OpenNhds.inclusion x).op ⋙ F ⋙ G`
  -- of `stalkCompIso G' x (F ⋙ G)` agree up to `Functor.assoc`, by definition
  exact congrArg (· ≪≫ _) (stalkCompIso_def G' x (F ⋙ G)).symm

section IhomTensor

open MonoidalCategory

variable [MonoidalCategory A] [MonoidalClosed A] (L L' : A)
  [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L)]
  [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L')]
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom L)]
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom L')]
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom (L ⊗ L'))]

/-- Read the stalk at `x` of the twist `Hom(L ⊗ L', F)` of a sheaf `F` as `Hom(L ⊗ L', F_x)`, and
that of `Hom(L', Hom(L, F))` as `Hom(L', Hom(L, F_x))`, through `stalkCompIso` applied twice. Then
the stalk map at `x` of the isomorphism `Sheaf.sheafComposeIhomTensorIso L L'` at `F` is internal
currying `MonoidalClosed.ihomCurryIso L L'` at the stalk `F_x`. For sheaves of modules over a
commutative ring, the hypotheses on `ihom` hold when `L` and `L'` are finitely presented, by
`ModuleCat.preservesFilteredColimits_ihom`. -/
@[reassoc]
theorem stalkFunctor_map_sheafComposeIhomTensorIso_hom_app_hom_comp (F : X.Sheaf A) :
    (stalkFunctor A x).map ((CategoryTheory.Sheaf.sheafComposeIhomTensorIso L L').hom.app F).hom ≫
        (stalkCompIso (ihom L') x ((sheafCompose _ (ihom L)).obj F).obj).hom ≫
        (ihom L').map (stalkCompIso (ihom L) x F.presheaf).hom =
      (stalkCompIso (ihom (L ⊗ L')) x F.presheaf).hom ≫
        (MonoidalClosed.ihomCurryIso L L' (F.presheaf.stalk x)).hom := by
  have h := stalkFunctor_map_whiskerLeft_comp_stalkCompIso_hom x
    (MonoidalClosed.ihomCurryNatIso L L').hom F.presheaf
  rw [stalkCompIso_comp, Iso.trans_hom, Functor.mapIso_hom,
    MonoidalClosed.ihomCurryNatIso_hom_app] at h
  have e : ((CategoryTheory.Sheaf.sheafComposeIhomTensorIso L L').hom.app F).hom =
      Functor.whiskerLeft F.presheaf (MonoidalClosed.ihomCurryNatIso L L').hom := by
    ext U; simp
  rw [e, MonoidalClosed.ihomCurryIso_hom]
  -- the presheaf of `(sheafCompose _ (ihom L)).obj F` is `F.presheaf ⋙ ihom L`
  -- (`sheafCompose_obj_obj`), and `stalkCompIso_comp` is stated for the latter
  exact h

end IhomTensor

section Ihom

variable {k : Type u} [CommRing k] (L : ModuleCat.{u} k)
  [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L)]

/-- For the presheaf `Hom(L, F) = F ⋙ ihom L` of a presheaf `F` of `k`-modules and a `k`-module
`L`, the isomorphism `stalkCompIso` maps the germ at `x` of a section `φ : L ⟶ F(U)` to the
linear map `L ⟶ F_x`, `l ↦ germ_x (φ l)`. Its hypothesis holds for every finitely presented `L`,
by `ModuleCat.preservesFilteredColimits_ihom`. -/
theorem stalkCompIso_ihom_hom_germ_apply (F : X.Presheaf (ModuleCat.{u} k)) (U : Opens X)
    (hx : x ∈ U) (φ : (F ⋙ ihom L).obj (op U)) (l : L) :
    ((stalkCompIso (ihom L) x F).hom (germ (F ⋙ ihom L) U x hx φ)).hom l =
      F.germ U x hx ((φ : L ⟶ F.obj (op U)).hom l) := by
  rw [← ConcreteCategory.comp_apply, germ_stalkCompIso_hom]
  exact ModuleCat.ihom_map_hom_apply _ φ l

/-- For a morphism `u : L ⟶ L'` of `k`-modules and a sheaf `F` of `k`-modules, read the stalks of
the twists `Hom(L', F)` and `Hom(L, F)` at `x` as `Hom(L', F_x)` and `Hom(L, F_x)` through
`stalkCompIso`: then the stalk map at `x` of `(sheafCompose_map _ (MonoidalClosed.pre u)).app F`
sends a linear map `g : L' ⟶ F_x` to `g ∘ u`. -/
theorem stalkCompIso_hom_stalkFunctor_map_sheafCompose_map_pre_app_hom_apply
    {L' : ModuleCat.{u} k} [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L')]
    (u : L ⟶ L') (F : X.Sheaf (ModuleCat.{u} k)) (s : ↑(stalk (F.presheaf ⋙ ihom L') x))
    (l : L) :
    ((stalkCompIso (ihom L) x F.presheaf).hom
        ((stalkFunctor _ x).map ((sheafCompose_map _ (MonoidalClosed.pre u)).app F).hom s)).hom l =
      ((stalkCompIso (ihom L') x F.presheaf).hom s).hom (u l) := by
  rw [← ConcreteCategory.comp_apply,
    stalkFunctor_map_sheafCompose_map_app_hom_comp_stalkCompIso_hom, ConcreteCategory.comp_apply]
  exact ModuleCat.pre_app_hom_apply u _ _ l

open MonoidalCategory in
/-- Read the stalk at `x` of `Hom(L, F)` as `Hom(L, F_x)` through `stalkCompIso`. For an
isomorphism `e : L ≅ k`, the stalk map at `x` of
`CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e F : Hom(L, F) ≅ F` evaluates at `e⁻¹ 1`. -/
theorem stalkFunctor_map_sheafComposeIhomIsoOfIsoUnit_hom_hom_apply (e : L ≅ 𝟙_ (ModuleCat.{u} k))
    [(Opens.grothendieckTopology X).HasSheafCompose (ihom L)] (F : X.Sheaf (ModuleCat.{u} k))
    (s : ↑(stalk (F.presheaf ⋙ ihom L) x)) :
    (stalkFunctor _ x).map (CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e F).hom.hom s =
      ((stalkCompIso (ihom L) x F.presheaf).hom s).hom (e.inv.hom 1) := by
  obtain ⟨U, hx, φ, rfl⟩ := exists_germ_eq ((sheafCompose _ (ihom L)).obj F).obj s
  rw [stalkFunctor_map_germ_apply,
    CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit_hom_hom_app_apply]
  exact (stalkCompIso_ihom_hom_germ_apply x L F.presheaf U hx φ _).symm

end Ihom

section IhomTensorPre

open MonoidalCategory

variable {k : Type u} [CommRing k] {L L' : Type u} [AddCommGroup L] [Module k L]
  [AddCommGroup L'] [Module k L']
  [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom (ModuleCat.of k L))]
  [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom (ModuleCat.of k L'))]

/-- For a morphism `u : L ⊗ L' ⟶ N` out of the monoidal product of `k`-modules and a sheaf `F` of
`k`-modules, take the precomposition `Hom(N, F) ⟶ Hom(L ⊗ L', F)` with `u`, followed by the
currying `Hom(L ⊗ L', F) ≅ Hom(L', Hom(L, F))` of `CategoryTheory.Sheaf.sheafComposeIhomTensorIso`.
Read the stalks of `Hom(N, F)` and of `Hom(L', Hom(L, F))` at `x` as `Hom(N, F_x)` and
`Hom(L', Hom(L, F_x))` through `stalkCompIso`. Then the stalk map at `x` of the composite sends a
linear map `g : N ⟶ F_x` to the map `l' ↦ (l ↦ g (u (l ⊗ l')))`. -/
theorem stalkCompIso_hom_stalkFunctor_map_sheafComposeIhomTensorIso_hom_apply_pre
    {N : ModuleCat.{u} k} [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom N)]
    (u : ModuleCat.of k L ⊗ ModuleCat.of k L' ⟶ N) (F : X.Sheaf (ModuleCat.{u} k))
    (s : ↑(stalk (F.presheaf ⋙ ihom N) x)) (l : L) (l' : L') :
    ((stalkCompIso (ihom (ModuleCat.of k L)) x F.presheaf).hom
        (((stalkCompIso (ihom (ModuleCat.of k L')) x
            ((sheafCompose _ (ihom (ModuleCat.of k L))).obj F).obj).hom
          ((stalkFunctor _ x).map
            ((CategoryTheory.Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k L)
              (ModuleCat.of k L')).hom.app F).hom
            ((stalkFunctor _ x).map
              ((sheafCompose_map _ (MonoidalClosed.pre u)).app F).hom s))).hom l')).hom l =
      ((stalkCompIso (ihom N) x F.presheaf).hom s).hom (u.hom (l ⊗ₜ l')) := by
  have hB := fun z ↦ ConcreteCategory.congr_hom
    (stalkFunctor_map_sheafComposeIhomTensorIso_hom_app_hom_comp (ModuleCat.of k L)
      (ModuleCat.of k L') F (x := x)) z
  simp only [ConcreteCategory.comp_apply] at hB
  refine (congrArg (fun φ ↦ ModuleCat.Hom.hom (ModuleCat.Hom.hom φ l') l) (hB _)).trans ?_
  rw [MonoidalClosed.ihomCurryIso_hom, ModuleCat.ihomCurry_hom_apply_hom_apply]
  exact stalkCompIso_hom_stalkFunctor_map_sheafCompose_map_pre_app_hom_apply x _ u F s (l ⊗ₜ l')

end IhomTensorPre

end Presheaf

end Stalk

namespace Sheaf

section Pushforward

variable {A : Type v} {B : Type w} [Category* A] [Category* B] (G : A ⥤ B)
  {X Y : TopCat.{u}} (f : X ⟶ Y)
  [(Opens.grothendieckTopology X).HasSheafCompose G]
  [(Opens.grothendieckTopology Y).HasSheafCompose G]

/-- The isomorphism `G ∘ f_* F ≅ f_* (G ∘ F)` at a sheaf `F` on `X`: the component at `F` of
`Functor.sheafPushforwardContinuousCompSheafComposeIso` for the functor `Opens.map f`, with
source `(sheafCompose _ G).obj ((pushforward A f).obj F)` and target
`(pushforward B f).obj ((sheafCompose _ G).obj F)`, the forms in which these sheaves occur, so
that composites with it can be rewritten and reassociated. -/
noncomputable def pushforwardSheafComposeIso (F : X.Sheaf A) :
    (sheafCompose _ G).obj ((pushforward A f).obj F) ≅
      (pushforward B f).obj ((sheafCompose _ G).obj F) :=
  ((Opens.map f).sheafPushforwardContinuousCompSheafComposeIso G _ _).app F

theorem pushforwardSheafComposeIso_hom (F : X.Sheaf A) :
    (pushforwardSheafComposeIso G f F).hom =
      ((Opens.map f).sheafPushforwardContinuousCompSheafComposeIso G _ _).hom.app F :=
  (rfl)

theorem pushforwardSheafComposeIso_inv (F : X.Sheaf A) :
    (pushforwardSheafComposeIso G f F).inv =
      ((Opens.map f).sheafPushforwardContinuousCompSheafComposeIso G _ _).inv.app F :=
  (rfl)

/-- On sections over `U`, the isomorphism `pushforwardSheafComposeIso` `G ∘ f_* F ≅ f_* (G ∘ F)`
is the identity of `G(F(f⁻¹ U))`. -/
@[simp]
theorem pushforwardSheafComposeIso_hom_hom_app (F : X.Sheaf A) (U : Opens Y) :
    (pushforwardSheafComposeIso G f F).hom.hom.app (op U) =
      𝟙 (G.obj (F.obj.obj (op ((Opens.map f).obj U)))) := by
  rw [pushforwardSheafComposeIso_hom]
  exact Functor.sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom_app _ _ _ _ F (op U)

/-- On sections over `U`, the inverse of the isomorphism `pushforwardSheafComposeIso`
`G ∘ f_* F ≅ f_* (G ∘ F)` is the identity of `G(F(f⁻¹ U))`. -/
@[simp]
theorem pushforwardSheafComposeIso_inv_hom_app (F : X.Sheaf A) (U : Opens Y) :
    (pushforwardSheafComposeIso G f F).inv.hom.app (op U) =
      𝟙 (G.obj (F.obj.obj (op ((Opens.map f).obj U)))) := by
  rw [pushforwardSheafComposeIso_inv]
  exact Functor.sheafPushforwardContinuousCompSheafComposeIso_inv_app_hom_app _ _ _ _ F (op U)

/-- On sections over `U`, read through the identifications `pushforwardObjObjIso` of the
sections of a pushforward, the isomorphism `pushforwardSheafComposeIso` `G ∘ f_* F ≅ f_* (G ∘ F)`
is the identity of `G(F(f⁻¹ U))`. -/
@[reassoc]
theorem pushforwardSheafComposeIso_hom_hom_app_comp_pushforwardObjObjIso_hom
    (F : X.Sheaf A) (U : Opens Y) :
    (pushforwardSheafComposeIso G f F).hom.hom.app (op U) ≫
        (pushforwardObjObjIso f ((sheafCompose _ G).obj F) U).hom =
      G.map (pushforwardObjObjIso f F U).hom := by
  rw [pushforwardSheafComposeIso_hom]
  refine
    (Functor.sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom_app_comp _ _ _ _ F (op U)
      _).trans ?_
  rw [pushforwardObjObjIso_hom_def, pushforwardObjObjIso_hom_def]
  -- `G.map_id` holds here only up to unfolding: the identity inside `G.map` is stated on the
  -- sections of `f_* F`, which `simp` and `rw` do not see as the sections of `F` over `f⁻¹ U`.
  exact (G.map_id _).symm

/-- On sections over `U`, read through the identifications `pushforwardObjObjIso` of the
sections of a pushforward, the inverse of the isomorphism `pushforwardSheafComposeIso`
`G ∘ f_* F ≅ f_* (G ∘ F)` is the identity of `G(F(f⁻¹ U))`. -/
@[reassoc]
theorem pushforwardSheafComposeIso_inv_hom_app_comp_map_pushforwardObjObjIso_hom
    (F : X.Sheaf A) (U : Opens Y) :
    (pushforwardSheafComposeIso G f F).inv.hom.app (op U) ≫ G.map (pushforwardObjObjIso f F U).hom =
      (pushforwardObjObjIso f ((sheafCompose _ G).obj F) U).hom := by
  rw [pushforwardSheafComposeIso_inv]
  refine
    (Functor.sheafPushforwardContinuousCompSheafComposeIso_inv_app_hom_app_comp _ _ _ _ F (op U)
      _).trans ?_
  rw [pushforwardObjObjIso_hom_def, pushforwardObjObjIso_hom_def]
  -- `G.map_id`: as in
  -- `pushforwardSheafComposeIso_hom_hom_app_comp_pushforwardObjObjIso_hom`.
  exact G.map_id _

/-- The isomorphism `pushforwardSheafComposeIso` `G ∘ f_* F ≅ f_* (G ∘ F)` is natural in the sheaf
`F`, written with the two functors unfolded, the form in which `rw` finds it. -/
@[reassoc]
theorem pushforwardSheafComposeIso_hom_naturality {F F' : X.Sheaf A} (α : F ⟶ F') :
    (sheafCompose _ G).map ((pushforward A f).map α) ≫ (pushforwardSheafComposeIso G f F').hom =
      (pushforwardSheafComposeIso G f F).hom ≫ (pushforward B f).map ((sheafCompose _ G).map α) :=
  ((Opens.map f).sheafPushforwardContinuousCompSheafComposeIso G _ _).hom.naturality α

/-- The isomorphism `pushforwardSheafComposeIso` `G ∘ f_* F ≅ f_* (G ∘ F)` is the identity: both
sheaves have the sections `G(F(f⁻¹ U))` over `U`. -/
theorem pushforwardSheafComposeIso_hom_eq_id (F : X.Sheaf A) :
    (pushforwardSheafComposeIso G f F).hom = 𝟙 _ := by
  ext U : 3
  exact pushforwardSheafComposeIso_hom_hom_app G f F U.unop

/-- The isomorphism `pushforwardSheafComposeIso` `G ∘ f_* F ≅ f_* (G ∘ F)` is natural in the
functor `G`: for a natural transformation `η : G₁ ⟶ G₂`, composing `f_* F` with `η` and then
moving `G₂` past `f_*` is moving `G₁` past `f_*` and then pushing forward `F` composed with `η`. -/
@[reassoc]
theorem sheafCompose_map_app_comp_pushforwardSheafComposeIso_hom {G₁ G₂ : A ⥤ B} (η : G₁ ⟶ G₂)
    [(Opens.grothendieckTopology X).HasSheafCompose G₁]
    [(Opens.grothendieckTopology Y).HasSheafCompose G₁]
    [(Opens.grothendieckTopology X).HasSheafCompose G₂]
    [(Opens.grothendieckTopology Y).HasSheafCompose G₂] (F : X.Sheaf A) :
    (sheafCompose_map _ η).app ((pushforward A f).obj F) ≫
        (pushforwardSheafComposeIso G₂ f F).hom =
      (pushforwardSheafComposeIso G₁ f F).hom ≫
        (pushforward B f).map ((sheafCompose_map _ η).app F) := by
  ext ⟨U⟩ : 3
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    pushforwardSheafComposeIso_hom_hom_app]
  simp

end Pushforward

section PushforwardIhomTensor

open MonoidalCategory

variable {A : Type v} [Category* A] [MonoidalCategory A] [MonoidalClosed A]
  {X Y : TopCat.{u}} (f : X ⟶ Y) (L₁ L₂ : A)
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom L₁)]
  [(Opens.grothendieckTopology Y).HasSheafCompose (ihom L₁)]
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom L₂)]
  [(Opens.grothendieckTopology Y).HasSheafCompose (ihom L₂)]
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom (L₁ ⊗ L₂))]
  [(Opens.grothendieckTopology Y).HasSheafCompose (ihom (L₁ ⊗ L₂))]

/-- The isomorphism `pushforwardSheafComposeIso` is compatible with currying the twists: at
`f_* F`, the currying isomorphism `Hom(L₁ ⊗ L₂, -) ≅ Hom(L₂, Hom(L₁, -))` of
`CategoryTheory.Sheaf.sheafComposeIhomTensorIso`, followed by moving `Hom(L₁, -)` and then
`Hom(L₂, -)` past `f_*`, is moving `Hom(L₁ ⊗ L₂, -)` past `f_*` followed by the pushforward of
the currying isomorphism at `F`. -/
@[reassoc]
theorem sheafComposeIhomTensorIso_hom_app_comp_pushforwardSheafComposeIso_hom (F : X.Sheaf A) :
    (CategoryTheory.Sheaf.sheafComposeIhomTensorIso L₁ L₂).hom.app ((pushforward A f).obj F) ≫
        (sheafCompose _ (ihom L₂)).map (pushforwardSheafComposeIso (ihom L₁) f F).hom ≫
        (pushforwardSheafComposeIso (ihom L₂) f ((sheafCompose _ (ihom L₁)).obj F)).hom =
      (pushforwardSheafComposeIso (ihom (L₁ ⊗ L₂)) f F).hom ≫
        (pushforward A f).map
          ((CategoryTheory.Sheaf.sheafComposeIhomTensorIso L₁ L₂).hom.app F) := by
  ext ⟨U⟩ : 3
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, sheafCompose_map_hom,
    Functor.whiskerRight_app, pushforwardSheafComposeIso_hom_hom_app]
  simp

end PushforwardIhomTensor

section PushforwardIhomSwap

variable {A : Type v} [Category* A] [MonoidalCategory A] [MonoidalClosed A] [BraidedCategory A]
  {X Y : TopCat.{u}} (f : X ⟶ Y) (x y : A)
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom x)]
  [(Opens.grothendieckTopology Y).HasSheafCompose (ihom x)]
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom y)]
  [(Opens.grothendieckTopology Y).HasSheafCompose (ihom y)]

/-- The isomorphism `pushforwardSheafComposeIso` is compatible with the swap of twists
`CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso x y`: at `f_* F`, the swap
`Hom(y, Hom(x, f_* F)) ≅ Hom(x, Hom(y, f_* F))`, followed by moving `Hom(y, -)` and then
`Hom(x, -)` past `f_*`, is moving `Hom(x, -)` and then `Hom(y, -)` past `f_*`, followed by the
pushforward of the swap at `F`. -/
@[reassoc]
theorem sheafComposeIhomCompIhomIso_hom_app_comp_pushforwardSheafComposeIso_hom (F : X.Sheaf A) :
    (CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso x y).hom.app ((pushforward A f).obj F) ≫
        (sheafCompose _ (ihom x)).map (pushforwardSheafComposeIso (ihom y) f F).hom ≫
          (pushforwardSheafComposeIso (ihom x) f ((sheafCompose _ (ihom y)).obj F)).hom =
      (sheafCompose _ (ihom y)).map (pushforwardSheafComposeIso (ihom x) f F).hom ≫
        (pushforwardSheafComposeIso (ihom y) f ((sheafCompose _ (ihom x)).obj F)).hom ≫
          (pushforward A f).map
            ((CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso x y).hom.app F) := by
  ext ⟨U⟩ : 3
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, sheafCompose_map_hom,
    Functor.whiskerRight_app, pushforwardSheafComposeIso_hom_hom_app]
  simp

end PushforwardIhomSwap

section PushforwardComp

variable {A : Type v} {B : Type w} [Category* A] [Category* B] (G : A ⥤ B)
  {X₁ X₂ X₃ X₄ : TopCat.{u}}
  [(Opens.grothendieckTopology X₁).HasSheafCompose G]
  [(Opens.grothendieckTopology X₃).HasSheafCompose G]
  [(Opens.grothendieckTopology X₄).HasSheafCompose G]

/-- For continuous maps `a : X₁ ⟶ X₂`, `b : X₂ ⟶ X₃`, `θ : X₂ ⟶ X₄`, `ι : X₄ ⟶ X₃` and
`φ : X₁ ⟶ X₄` with `θ ≫ ι = b` and `a ≫ θ = φ`, so that `φ ≫ ι = a ≫ b`, and a sheaf `F` on
`X₁`, the two identifications of `G ∘ (a ≫ b)_* F` with `ι_* θ_* a_* (G ∘ F)` agree: one moves
`G` past `(a ≫ b)_*` (`pushforwardSheafComposeIso`) and then splits the pushforward
(`pushforwardComp`, `pushforwardCompIsoOfEq`); the other splits the pushforward inside `G` as
`ι_* φ_*`, moves `G` past `ι_*` and then past `φ_*`, and splits `φ_*` as `θ_* a_*`. -/
theorem
pushforwardSheafComposeIso_hom_comp_pushforwardComp_hom_app_comp_pushforwardCompIsoOfEq_inv_app
    {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₃} {θ : X₂ ⟶ X₄} {ι : X₄ ⟶ X₃} {φ : X₁ ⟶ X₄}
    (h₁ : θ ≫ ι = b) (h₂ : a ≫ θ = φ) (F : X₁.Sheaf A) :
    (pushforwardSheafComposeIso G (a ≫ b) F).hom ≫
        (pushforwardComp B a b).hom.app ((sheafCompose _ G).obj F) ≫
        (pushforwardCompIsoOfEq B h₁).inv.app ((pushforward B a).obj ((sheafCompose _ G).obj F)) =
      (sheafCompose _ G).map
        ((pushforwardCompIsoOfEq A (by rw [← h₂, ← h₁, Category.assoc])).inv.app F) ≫
        (pushforwardSheafComposeIso G ι ((pushforward A φ).obj F)).hom ≫
        (pushforward B ι).map (pushforwardSheafComposeIso G φ F).hom ≫
        (pushforward B ι).map
          ((pushforwardCompIsoOfEq B h₂).inv.app ((sheafCompose _ G).obj F)) := by
  subst h₁ h₂
  simp only [pushforwardSheafComposeIso_hom_eq_id, pushforwardCompIsoOfEq_inv_app,
    pushforwardComp_hom_app, eqToHom_map]
  -- `erw`: the identities and the `eqToHom`s are between sheaves that agree only by unfolding
  erw [Category.id_comp, Category.id_comp, Category.id_comp]

end PushforwardComp

section PushforwardStalk

variable {A : Type v} {B : Type w} [Category.{u} A] [Category.{u} B] [HasColimits A]
  [HasColimits B] (G : A ⥤ B) {X Y : TopCat.{u}} (f : X ⟶ Y)
  [(Opens.grothendieckTopology X).HasSheafCompose G]
  [(Opens.grothendieckTopology Y).HasSheafCompose G]

/-- On stalks, read through the comparison maps `TopCat.Presheaf.stalkPushforward` of `f` and the
identifications `TopCat.Presheaf.stalkCompIso`, the isomorphism `pushforwardSheafComposeIso`
`G ∘ f_* F ≅ f_* (G ∘ F)` is `G` applied to the comparison map of `F`: both sides go from the
stalk of `G ∘ f_* F` at `f x` to `G(F_x)`. -/
@[reassoc]
theorem stalkFunctor_map_pushforwardSheafComposeIso_hom_hom_comp
    (F : X.Sheaf A) (x : X)
    [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G] [PreservesColimitsOfShape (OpenNhds (f x))ᵒᵖ G] :
    (TopCat.Presheaf.stalkFunctor B (f x)).map (pushforwardSheafComposeIso G f F).hom.hom ≫
        TopCat.Presheaf.stalkPushforward B f
          ((sheafCompose (Opens.grothendieckTopology X) G).obj F).obj x ≫
          (TopCat.Presheaf.stalkCompIso G x F.presheaf).hom =
      (TopCat.Presheaf.stalkCompIso G (f x) ((pushforward A f).obj F).presheaf).hom ≫
        G.map (TopCat.Presheaf.stalkPushforward A f F.presheaf x) := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
  rw [TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  -- a term, not `rw [pushforwardSheafComposeIso_hom, …]`: after that rewrite the composite is of
  -- morphisms whose types agree only up to unfolding `Functor.comp_obj`, and `rw` with the next
  -- lemma fails
  refine (Functor.sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom_app_comp _ _ _ _ F
    (op U) _).trans ?_
  refine ((TopCat.Presheaf.stalkPushforward_germ_assoc B f _ U x hx _).trans
    (TopCat.Presheaf.germ_stalkCompIso_hom G x F.presheaf _ _)).trans ?_
  refine
    (congrArg G.map (TopCat.Presheaf.stalkPushforward_germ A f F.presheaf U x hx)).symm.trans ?_
  rw [G.map_comp]
  exact (TopCat.Presheaf.germ_stalkCompIso_hom_assoc G (f x) ((pushforward A f).obj F).presheaf U hx
    _).symm

/-- `stalkFunctor_map_pushforwardSheafComposeIso_hom_hom_comp` after the composite with `G` of a
morphism `α : P ⟶ f_* F` of sheaves on `Y`: on the stalks at `f x`, read through
`TopCat.Presheaf.stalkCompIso` and the comparison map `TopCat.Presheaf.stalkPushforward` of `f`
at `x`, the morphism `G ∘ α` followed by the isomorphism `pushforwardSheafComposeIso`
`G ∘ f_* F ≅ f_* (G ∘ F)` is `G` applied to the stalk map of `α` and to the comparison map of
`F`. -/
@[reassoc]
theorem stalkFunctor_map_sheafCompose_map_comp_pushforwardSheafComposeIso_hom_hom
    {P : Y.Sheaf A} {F : X.Sheaf A} (α : P ⟶ (pushforward A f).obj F) (x : X)
    [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G] [PreservesColimitsOfShape (OpenNhds (f x))ᵒᵖ G] :
    (TopCat.Presheaf.stalkFunctor B (f x)).map ((sheafCompose _ G).map α).hom ≫
        (TopCat.Presheaf.stalkFunctor B (f x)).map (pushforwardSheafComposeIso G f F).hom.hom ≫
        TopCat.Presheaf.stalkPushforward B f
          ((sheafCompose (Opens.grothendieckTopology X) G).obj F).obj x ≫
          (TopCat.Presheaf.stalkCompIso G x F.presheaf).hom =
      (TopCat.Presheaf.stalkCompIso G (f x) P.presheaf).hom ≫
        G.map ((TopCat.Presheaf.stalkFunctor A (f x)).map α.hom) ≫
          G.map (TopCat.Presheaf.stalkPushforward A f F.presheaf x) := by
  -- a term, not `rw`: the composite on the left is of morphisms whose types agree only up to
  -- unfolding `Functor.comp_obj`
  exact (whisker_eq _
    (stalkFunctor_map_pushforwardSheafComposeIso_hom_hom_comp G f F x)).trans
    (TopCat.Presheaf.stalkFunctor_map_sheafCompose_map_hom_comp_stalkCompIso_hom_assoc G (f x) α _)

end PushforwardStalk

section PushforwardIhom

variable {k : Type u} [CommRing k] (L : ModuleCat.{u} k) {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The form of `stalkFunctor_map_sheafCompose_map_comp_pushforwardSheafComposeIso_hom_hom` on
germs for the twist `Hom(L, -)` of sheaves of modules by a module `L`, with germs of `Hom(L, -)`
read as linear maps through `TopCat.Presheaf.stalkCompIso`: for a morphism `α : P ⟶ f_* F` and a
germ `t` of `Hom(L, P)` at `f x`, the twist of `α`, the identification
`pushforwardSheafComposeIso` `Hom(L, f_* F) ≅ f_* Hom(L, F)` and the comparison map of `f` at `x`
send `t` to the linear map of `t` followed by the stalk map of `α` and the comparison map of `F`. -/
theorem stalkCompIso_ihom_stalkPushforward_pushforwardSheafComposeIso_hom_apply
    {P : Y.Sheaf (ModuleCat.{u} k)} {F : X.Sheaf (ModuleCat.{u} k)}
    (α : P ⟶ (pushforward _ f).obj F) (x : X)
    [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L)]
    [PreservesColimitsOfShape (OpenNhds (f x))ᵒᵖ (ihom L)]
    (t : TopCat.Presheaf.stalk (C := ModuleCat.{u} k) ((sheafCompose _ (ihom L)).obj P).obj
      (f x)) :
    (TopCat.Presheaf.stalkCompIso (ihom L) x F.presheaf).hom
        (TopCat.Presheaf.stalkPushforward _ f ((sheafCompose _ (ihom L)).obj F).obj x
          ((TopCat.Presheaf.stalkFunctor _ (f x)).map
            (pushforwardSheafComposeIso (ihom L) f F).hom.hom
            ((TopCat.Presheaf.stalkFunctor _ (f x)).map ((sheafCompose _ (ihom L)).map α).hom
              t))) =
      (TopCat.Presheaf.stalkCompIso (ihom L) (f x) P.presheaf).hom t ≫
        (TopCat.Presheaf.stalkFunctor _ (f x)).map α.hom ≫
          TopCat.Presheaf.stalkPushforward _ f F.presheaf x := by
  -- the left side is the composite of the lemma applied to `t`, written out as nested
  -- applications, which is `ConcreteCategory.comp_apply` read backwards
  refine (ConcreteCategory.congr_hom
    (stalkFunctor_map_sheafCompose_map_comp_pushforwardSheafComposeIso_hom_hom (ihom L) f α x)
      t).trans ?_
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  -- terms, not `rw`: the target of the stalk map of `α` and the source of the comparison map
  -- of `F` agree only up to unfolding `TopCat.Sheaf.pushforward`
  exact (ModuleCat.ihom_map_apply _ _).trans
    ((congrArg (· ≫ _) (ModuleCat.ihom_map_apply _ _)).trans (Category.assoc _ _ _))

end PushforwardIhom

section Pullback

variable {A : Type v} {B : Type w} [Category.{u} A] [Category.{u} B]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {FB : B → B → Type*} {CB : B → Type u} [∀ X Y, FunLike (FB X Y) (CB X) (CB Y)]
  [ConcreteCategory.{u} B FB] [HasColimits B] [HasLimits B]
  [PreservesLimits (CategoryTheory.forget B)] [PreservesFilteredColimits (CategoryTheory.forget B)]
  [(CategoryTheory.forget B).ReflectsIsomorphisms]
  (G : A ⥤ B) {X Y : TopCat.{u}} (f : X ⟶ Y)
  [(Opens.grothendieckTopology X).HasSheafCompose G]
  [(Opens.grothendieckTopology Y).HasSheafCompose G]

/-- The comparison morphism `f^* (G ∘ F) ⟶ G ∘ f^* F` between the sheaf pullback along `f` of a
sheaf composed with `G` and the composite with `G` of the sheaf pullback, natural in the sheaf
`F`. It is the mate, through the adjunctions `f^* ⊣ f_*` for `A` and for `B`, of the isomorphism
`G ∘ f_* ≅ f_* ∘ G`, which is `Functor.sheafPushforwardContinuousCompSheafComposeIso` for the
functor `Opens.map f`. -/
noncomputable def pullbackSheafComposeComparison :
    sheafCompose (Opens.grothendieckTopology Y) G ⋙ pullback B f ⟶
      pullback A f ⋙ sheafCompose (Opens.grothendieckTopology X) G :=
  (mateEquiv (pullbackPushforwardAdjunction A f) (pullbackPushforwardAdjunction B f)).symm
    ((Opens.map f).sheafPushforwardContinuousCompSheafComposeIso G _ _).hom

theorem pullbackSheafComposeComparison_def :
    pullbackSheafComposeComparison G f =
      (mateEquiv (pullbackPushforwardAdjunction A f) (pullbackPushforwardAdjunction B f)).symm
        ((Opens.map f).sheafPushforwardContinuousCompSheafComposeIso G _ _).hom :=
  (rfl)

/-- On sections over an open `U` of `Y`, the unit `G ∘ F ⟶ f_* f^* (G ∘ F)` followed by the
comparison morphism `f^* (G ∘ F) ⟶ G ∘ f^* F` over `f⁻¹ U` is `G` applied to the unit
`F ⟶ f_* f^* F` over `U`. -/
@[reassoc]
theorem pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app
    (F : Y.Sheaf A) (U : Opens Y) :
    (pullbackPushforwardUnit f ((sheafCompose _ G).obj F)).app (op U) ≫
        ((pullbackSheafComposeComparison G f).app F).hom.app (op ((Opens.map f).obj U)) =
      G.map ((pullbackPushforwardUnit f F).app (op U)) := by
  have h := NatTrans.congr_app (congrArg (fun φ ↦ φ.hom)
    (unit_mateEquiv_symm (pullbackPushforwardAdjunction A f) (pullbackPushforwardAdjunction B f)
      ((Opens.map f).sheafPushforwardContinuousCompSheafComposeIso G _ _).hom F)) (op U)
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app] at h
  rw [pullbackPushforwardUnit_def, pullbackPushforwardUnit_def, pullbackSheafComposeComparison_def]
  refine h.symm.trans ?_
  -- The component of the isomorphism is the identity of `G(f^* F (f⁻¹ U))`, whose type is that
  -- of the sections of `f_* (G ∘ f^* F)` only by unfolding the pushforward, so the steps are
  -- chained as terms.
  exact (congrArg _ (Functor.sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom_app
    (Opens.map f) G _ _ _ (op U))).trans (Category.comp_id _)

/-- On stalks at `x`, read through Tau Ceti's `stalkPullbackIso` and through
`TopCat.Presheaf.stalkCompIso`, the comparison morphism `f^* (G ∘ F) ⟶ G ∘ f^* F` is `G`
applied to `stalkPullbackIso`: both sides go from the stalk of `G ∘ F` at `f x` to `G` of the
stalk of `f^* F` at `x`, and identify both with `G(F_(f x))`. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackSheafComposeComparison_app_hom
    (F : Y.Sheaf A) (x : X) [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [PreservesColimitsOfShape (OpenNhds (f x))ᵒᵖ G] :
    (stalkPullbackIso B f ((sheafCompose _ G).obj F) x).hom ≫
        (Presheaf.stalkFunctor B x).map ((pullbackSheafComposeComparison G f).app F).hom ≫
          (Presheaf.stalkCompIso G x ((pullback A f).obj F).presheaf).hom =
      (Presheaf.stalkCompIso G (f x) F.presheaf).hom ≫ G.map (stalkPullbackIso A f F x).hom := by
  refine Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
  rw [germ_stalkPullbackIso_hom_assoc, Presheaf.stalkFunctor_map_germ_assoc,
    pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app_assoc]
  refine ((congrArg _ (Presheaf.germ_stalkCompIso_hom G x ((pullback A f).obj F).presheaf _
    (Opens.mem_map.2 hx))).trans ?_)
  rw [← G.map_comp, ← germ_stalkPullbackIso_hom, G.map_comp]
  exact (Presheaf.germ_stalkCompIso_hom_assoc G (f x) F.presheaf U hx _).symm

/-- For a functor `G` that preserves the colimits of shape `(OpenNhds x)ᵒᵖ` that define the
stalks at every point `x` of `X` and of `Y`, the comparison morphism `f^* (G ∘ F) ⟶ G ∘ f^* F` is
an isomorphism: by
`stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackSheafComposeComparison_app_hom`, it is one on
every stalk. The main example is a functor that preserves filtered colimits, such as the twist
`ihom L` by a finitely presented module `L` (`ModuleCat.preservesFilteredColimits_ihom`). -/
instance isIso_pullbackSheafComposeComparison_app
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G] (F : Y.Sheaf A) :
    IsIso ((pullbackSheafComposeComparison G f).app F) := by
  refine (Presheaf.isIso_iff_stalkFunctor_map_iso _).2 fun x ↦ ?_
  have h :=
    stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackSheafComposeComparison_app_hom G f F x
  rw [← isIso_comp_left_iff (stalkPullbackIso B f _ x).hom, ← isIso_comp_right_iff _
    (Presheaf.stalkCompIso G x ((pullback A f).obj F).presheaf).hom, Category.assoc, h]
  infer_instance

instance isIso_pullbackSheafComposeComparison
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G] :
    IsIso (pullbackSheafComposeComparison G f) :=
  NatIso.isIso_of_isIso_app _

/-- For a functor `G` that preserves the colimits that define the stalks at every point of `X`
and of `Y`, the isomorphism `f^* (G ∘ F) ≅ G ∘ f^* F`, natural in the sheaf `F`, given by the
comparison morphism `pullbackSheafComposeComparison`. Its main example is the twist
`Hom(L, -) = ihom L` of sheaves of modules by a finitely presented module `L`, which preserves
filtered colimits: the pullback of `Hom(L, F)` is `Hom(L, f^* F)`. -/
noncomputable def pullbackSheafComposeIso
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G] :
    sheafCompose (Opens.grothendieckTopology Y) G ⋙ pullback B f ≅
      pullback A f ⋙ sheafCompose (Opens.grothendieckTopology X) G :=
  asIso (pullbackSheafComposeComparison G f)

@[simp]
theorem pullbackSheafComposeIso_hom
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G] :
    (pullbackSheafComposeIso G f).hom = pullbackSheafComposeComparison G f :=
  (rfl)

/-- On stalks at `x`, read through Tau Ceti's `stalkPullbackIso` and through
`TopCat.Presheaf.stalkCompIso`, the inverse `G ∘ f^* F ⟶ f^* (G ∘ F)` of
`pullbackSheafComposeIso` is `G` applied to the inverse of `stalkPullbackIso`: both sides go from
the stalk of `G ∘ f^* F` at `x` to `G` of the stalk of `F` at `f x`. -/
@[reassoc]
theorem stalkFunctor_map_pullbackSheafComposeIso_inv_app_hom_comp_stalkPullbackIso_inv
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G] (F : Y.Sheaf A) (x : X) :
    (Presheaf.stalkFunctor B x).map ((pullbackSheafComposeIso G f).inv.app F).hom ≫
        (stalkPullbackIso B f ((sheafCompose _ G).obj F) x).inv ≫
          (Presheaf.stalkCompIso G (f x) F.presheaf).hom =
      (Presheaf.stalkCompIso G x ((pullback A f).obj F).presheaf).hom ≫
        G.map (stalkPullbackIso A f F x).inv := by
  have h := (Iso.eq_inv_comp _).2
    (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackSheafComposeComparison_app_hom G f F x)
  rw [← cancel_epi ((Presheaf.stalkFunctor B x).map ((pullbackSheafComposeIso G f).hom.app F).hom),
    ← Functor.map_comp_assoc, ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id_app,
    ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id, Category.id_comp,
    pullbackSheafComposeIso_hom, reassoc_of% h, ← G.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The forward form of
`stalkFunctor_map_pullbackSheafComposeIso_inv_app_hom_comp_stalkPullbackIso_inv`: on stalks at
`x`, read through Tau Ceti's `stalkPullbackIso` and through `TopCat.Presheaf.stalkCompIso`, the
isomorphism `f^* (G ∘ F) ⟶ G ∘ f^* F` of `pullbackSheafComposeIso` is the inverse of
`stalkPullbackIso` for `G ∘ F`, followed by `stalkCompIso`. -/
@[reassoc]
theorem stalkFunctor_map_pullbackSheafComposeIso_hom_app_hom_comp_stalkCompIso_hom
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G] (F : Y.Sheaf A) (x : X) :
    (Presheaf.stalkFunctor B x).map ((pullbackSheafComposeIso G f).hom.app F).hom ≫
        (Presheaf.stalkCompIso G x ((pullback A f).obj F).presheaf).hom ≫
          G.map (stalkPullbackIso A f F x).inv =
      (stalkPullbackIso B f ((sheafCompose _ G).obj F) x).inv ≫
        (Presheaf.stalkCompIso G (f x) F.presheaf).hom := by
  rw [← stalkFunctor_map_pullbackSheafComposeIso_inv_app_hom_comp_stalkPullbackIso_inv,
    ← Functor.map_comp_assoc, ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id_app,
    ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id, Category.id_comp]

end Pullback

section PullbackFunctor

variable {A : Type v} {B : Type w} {D : Type w'} [Category.{u} A] [Category.{u} B]
  [Category.{u} D]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {FB : B → B → Type*} {CB : B → Type u} [∀ X Y, FunLike (FB X Y) (CB X) (CB Y)]
  [ConcreteCategory.{u} B FB] [HasColimits B] [HasLimits B]
  [PreservesLimits (CategoryTheory.forget B)] [PreservesFilteredColimits (CategoryTheory.forget B)]
  [(CategoryTheory.forget B).ReflectsIsomorphisms]
  {FD : D → D → Type*} {CD : D → Type u} [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)]
  [ConcreteCategory.{u} D FD] [HasColimits D] [HasLimits D]
  [PreservesLimits (CategoryTheory.forget D)] [PreservesFilteredColimits (CategoryTheory.forget D)]
  [(CategoryTheory.forget D).ReflectsIsomorphisms]
  {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The comparison morphism `f^* (G ∘ F) ⟶ G ∘ f^* F` is natural in the functor `G`: for a
natural transformation `η : G ⟶ G'`, the pullback of `η` at `F` followed by the comparison for
`G'` is the comparison for `G` followed by `η` at `f^* F`. -/
@[reassoc]
theorem pullbackSheafComposeComparison_naturality_app {G G' : A ⥤ B} (η : G ⟶ G')
    [(Opens.grothendieckTopology X).HasSheafCompose G]
    [(Opens.grothendieckTopology Y).HasSheafCompose G]
    [(Opens.grothendieckTopology X).HasSheafCompose G']
    [(Opens.grothendieckTopology Y).HasSheafCompose G'] (F : Y.Sheaf A) :
    (pullback B f).map ((sheafCompose_map _ η).app F) ≫
        (pullbackSheafComposeComparison G' f).app F =
      (pullbackSheafComposeComparison G f).app F ≫
        (sheafCompose_map _ η).app ((pullback A f).obj F) := by
  refine pullback_hom_ext' (NatTrans.ext (funext fun ⟨U⟩ ↦ ?_))
  simp [← pullbackPushforwardUnit_naturality_app_assoc,
    pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app,
    pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app_assoc]

/-- The comparison morphism `f^* (G ∘ F) ⟶ G ∘ f^* F` is natural in the functor `G`, as an
equality of natural transformations: `pullbackSheafComposeComparison_naturality_app` at every
sheaf. -/
@[reassoc]
theorem pullbackSheafComposeComparison_naturality {G G' : A ⥤ B} (η : G ⟶ G')
    [(Opens.grothendieckTopology X).HasSheafCompose G]
    [(Opens.grothendieckTopology Y).HasSheafCompose G]
    [(Opens.grothendieckTopology X).HasSheafCompose G']
    [(Opens.grothendieckTopology Y).HasSheafCompose G'] :
    Functor.whiskerRight (sheafCompose_map _ η) (pullback B f) ≫
        pullbackSheafComposeComparison G' f =
      pullbackSheafComposeComparison G f ≫
        Functor.whiskerLeft (pullback A f) (sheafCompose_map _ η) :=
  NatTrans.ext (funext fun F ↦ pullbackSheafComposeComparison_naturality_app f η F)

/-- The inverse `G ∘ f^* F ≅ f^* (G ∘ F)` of `pullbackSheafComposeIso` is natural in the functor
`G`: for `η : G ⟶ G'`, the inverse for `G` followed by the pullback of `η` at `F` is `η` at
`f^* F` followed by the inverse for `G'`. -/
@[reassoc]
theorem pullbackSheafComposeIso_inv_app_comp_pullback_map_sheafCompose_map_app {G G' : A ⥤ B}
    (η : G ⟶ G') [(Opens.grothendieckTopology X).HasSheafCompose G]
    [(Opens.grothendieckTopology Y).HasSheafCompose G]
    [(Opens.grothendieckTopology X).HasSheafCompose G']
    [(Opens.grothendieckTopology Y).HasSheafCompose G']
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G']
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G'] (F : Y.Sheaf A) :
    (pullbackSheafComposeIso G f).inv.app F ≫ (pullback B f).map ((sheafCompose_map _ η).app F) =
      (sheafCompose_map _ η).app ((pullback A f).obj F) ≫
        (pullbackSheafComposeIso G' f).inv.app F := by
  rw [← cancel_epi ((pullbackSheafComposeIso G f).hom.app F), Iso.hom_inv_id_app_assoc,
    pullbackSheafComposeIso_hom, ← pullbackSheafComposeComparison_naturality_app_assoc f η F,
    ← pullbackSheafComposeIso_hom, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

/-- The identification `f^* (G ∘ F) ≅ G ∘ f^* F` of `pullbackSheafComposeIso` is natural in the
sheaf `F`, written with the composite functors unfolded, the form in which `rw` finds it in
composites of pullbacks. -/
@[reassoc]
theorem pullbackSheafComposeIso_hom_naturality (G : A ⥤ B)
    [(Opens.grothendieckTopology X).HasSheafCompose G]
    [(Opens.grothendieckTopology Y).HasSheafCompose G]
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G] {F F' : Y.Sheaf A} (φ : F ⟶ F') :
    (pullback B f).map ((sheafCompose _ G).map φ) ≫ (pullbackSheafComposeIso G f).hom.app F' =
      (pullbackSheafComposeIso G f).hom.app F ≫ (sheafCompose _ G).map ((pullback A f).map φ) :=
  (pullbackSheafComposeIso G f).hom.naturality φ

/-- The inverse `G ∘ f^* F ≅ f^* (G ∘ F)` of `pullbackSheafComposeIso` is natural in the sheaf
`F`, written with the composite functors unfolded, the form in which `rw` finds it in composites
of pullbacks. -/
@[reassoc]
theorem pullbackSheafComposeIso_inv_naturality (G : A ⥤ B)
    [(Opens.grothendieckTopology X).HasSheafCompose G]
    [(Opens.grothendieckTopology Y).HasSheafCompose G]
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G] {F F' : Y.Sheaf A} (φ : F ⟶ F') :
    (pullbackSheafComposeIso G f).inv.app F ≫ (pullback B f).map ((sheafCompose _ G).map φ) =
      (sheafCompose _ G).map ((pullback A f).map φ) ≫ (pullbackSheafComposeIso G f).inv.app F' :=
  ((pullbackSheafComposeIso G f).inv.naturality φ).symm

/-- The comparison morphism for a composite functor `G ⋙ G'` is the comparison for `G'` at `G ∘ F`
followed by `G'` applied to the comparison for `G`, once both ends are read through
`CategoryTheory.sheafComposeCompIso`, which identifies `(G ⋙ G') ∘ F` with `G' ∘ (G ∘ F)`. -/
@[reassoc]
theorem pullbackSheafComposeComparison_comp_app (G : A ⥤ B) (G' : B ⥤ D)
    [(Opens.grothendieckTopology X).HasSheafCompose G]
    [(Opens.grothendieckTopology Y).HasSheafCompose G]
    [(Opens.grothendieckTopology X).HasSheafCompose G']
    [(Opens.grothendieckTopology Y).HasSheafCompose G']
    [(Opens.grothendieckTopology X).HasSheafCompose (G ⋙ G')]
    [(Opens.grothendieckTopology Y).HasSheafCompose (G ⋙ G')] (F : Y.Sheaf A) :
    (pullbackSheafComposeComparison (G ⋙ G') f).app F ≫
        (sheafComposeCompIso _ G G').hom.app ((pullback A f).obj F) =
      (pullback D f).map ((sheafComposeCompIso _ G G').hom.app F) ≫
        (pullbackSheafComposeComparison G' f).app ((sheafCompose _ G).obj F) ≫
          (sheafCompose _ G').map ((pullbackSheafComposeComparison G f).app F) := by
  refine pullback_hom_ext' (NatTrans.ext (funext fun ⟨U⟩ ↦ ?_))
  simp [← pullbackPushforwardUnit_naturality_app_assoc, ← Functor.map_comp,
    pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app,
    pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app_assoc]

end PullbackFunctor

section PullbackComp

variable {A : Type v} {B : Type w} [Category.{u} A] [Category.{u} B]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {FB : B → B → Type*} {CB : B → Type u} [∀ X Y, FunLike (FB X Y) (CB X) (CB Y)]
  [ConcreteCategory.{u} B FB] [HasColimits B] [HasLimits B]
  [PreservesLimits (CategoryTheory.forget B)] [PreservesFilteredColimits (CategoryTheory.forget B)]
  [(CategoryTheory.forget B).ReflectsIsomorphisms]
  (G : A ⥤ B) {X Y Z : TopCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
  [(Opens.grothendieckTopology X).HasSheafCompose G]
  [(Opens.grothendieckTopology Y).HasSheafCompose G]
  [(Opens.grothendieckTopology Z).HasSheafCompose G]

/-- The comparison morphism `h^* (G ∘ F) ⟶ G ∘ h^* F` along a composite `h = f ≫ g` is the
comparison along `g`, pulled back by `f`, followed by the comparison along `f` at `g^* F`, once
both ends are read through the isomorphisms `f^* g^* ≅ h^*` of Tau Ceti's
`TopCat.Sheaf.pullbackCompIsoOfEq`, for `B` and for `A`. -/
@[reassoc]
theorem pullbackSheafComposeComparison_app_of_comp_eq (F : Z.Sheaf A) :
    (pullbackCompIsoOfEq B e).inv.app ((sheafCompose _ G).obj F) ≫
        (pullback B f).map ((pullbackSheafComposeComparison G g).app F) ≫
          (pullbackSheafComposeComparison G f).app ((pullback A g).obj F) =
      (pullbackSheafComposeComparison G h).app F ≫
        (sheafCompose _ G).map ((pullbackCompIsoOfEq A e).inv.app F) := by
  subst e
  refine pullback_hom_ext' (NatTrans.ext (funext fun ⟨U⟩ ↦ ?_))
  simp only [NatTrans.comp_app, Presheaf.pushforward_map_app',
    ObjectProperty.FullSubcategory.comp_hom]
  rw [pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app_assoc]
  -- The sections over `(f ≫ g)⁻¹ U` and over `f⁻¹ (g⁻¹ U)` agree only by unfolding `Opens.map`,
  -- so `rw` does not see the units for `f ≫ g` in the goal, and both ends are chained as terms.
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app f g _ U)).trans ?_)
  simp only [sheafCompose_obj_obj, Functor.comp_obj, Presheaf.pushforward_obj_obj,
    Opens.map_comp_obj, Category.assoc, ← pullbackPushforwardUnit_naturality_app_assoc,
    pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app,
    pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app_assoc,
    ← Functor.map_comp, sheafCompose_map_hom, Functor.whiskerRight_app]
  exact (congrArg G.map
    (pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app f g F U).symm).trans
    (G.map_comp _ _)

/-- The form of `pullbackSheafComposeComparison_app_of_comp_eq` for the isomorphism
`h^* (G ∘ F) ≅ G ∘ h^* F` of `pullbackSheafComposeIso`, for a functor `G` that preserves the
colimits that define the stalks at every point of `X`, `Y` and `Z`. -/
@[reassoc]
theorem pullbackSheafComposeIso_hom_app_of_comp_eq
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]
    [∀ z : Z, PreservesColimitsOfShape (OpenNhds z)ᵒᵖ G] (F : Z.Sheaf A) :
    (pullbackCompIsoOfEq B e).inv.app ((sheafCompose _ G).obj F) ≫
        (pullback B f).map ((pullbackSheafComposeIso G g).hom.app F) ≫
          (pullbackSheafComposeIso G f).hom.app ((pullback A g).obj F) =
      (pullbackSheafComposeIso G h).hom.app F ≫
        (sheafCompose _ G).map ((pullbackCompIsoOfEq A e).inv.app F) := by
  simpa only [pullbackSheafComposeIso_hom] using pullbackSheafComposeComparison_app_of_comp_eq G e F

/-- `pullbackSheafComposeIso_hom_app_of_comp_eq` solved for the isomorphism along `h`: the
identification `f^* g^* (G ∘ F) ≅ h^* (G ∘ F)` followed by `h^* (G ∘ F) ≅ G ∘ h^* F` is the
isomorphism along `g` pulled back by `f`, then the one along `f` at `g^* F`, then `G` applied to
the identification `f^* g^* F ≅ h^* F`. -/
@[reassoc]
theorem pullbackCompIsoOfEq_hom_app_comp_pullbackSheafComposeIso_hom_app
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]
    [∀ z : Z, PreservesColimitsOfShape (OpenNhds z)ᵒᵖ G] (F : Z.Sheaf A) :
    (pullbackCompIsoOfEq B e).hom.app ((sheafCompose _ G).obj F) ≫
        (pullbackSheafComposeIso G h).hom.app F =
      (pullback B f).map ((pullbackSheafComposeIso G g).hom.app F) ≫
        (pullbackSheafComposeIso G f).hom.app ((pullback A g).obj F) ≫
          (sheafCompose _ G).map ((pullbackCompIsoOfEq A e).hom.app F) := by
  rw [← cancel_epi ((pullbackCompIsoOfEq _ e).inv.app _), Iso.inv_hom_id_app_assoc,
    pullbackSheafComposeIso_hom_app_of_comp_eq_assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The inverse `G ∘ h^* F ≅ h^* (G ∘ F)` of `pullbackSheafComposeIso` along a composite
`h = f ≫ g`: the inverse along `f` at `g^* F`, then the pullback by `f` of the inverse along `g`,
then the identification `f^* g^* (G ∘ F) ≅ h^* (G ∘ F)`, is `G` applied to the identification
`f^* g^* F ≅ h^* F` followed by the inverse along `h`. -/
@[reassoc]
theorem pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]
    [∀ z : Z, PreservesColimitsOfShape (OpenNhds z)ᵒᵖ G] (F : Z.Sheaf A) :
    (pullbackSheafComposeIso G f).inv.app ((pullback A g).obj F) ≫
        (pullback B f).map ((pullbackSheafComposeIso G g).inv.app F) ≫
          (pullbackCompIsoOfEq B e).hom.app ((sheafCompose _ G).obj F) =
      (sheafCompose _ G).map ((pullbackCompIsoOfEq A e).hom.app F) ≫
        (pullbackSheafComposeIso G h).inv.app F := by
  rw [← cancel_mono ((pullbackSheafComposeIso G h).hom.app F), Category.assoc, Category.assoc,
    pullbackCompIsoOfEq_hom_app_comp_pullbackSheafComposeIso_hom_app, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app]
  simp [-pullbackSheafComposeIso_hom]

/-- `pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app` solved for its first two
morphisms: the inverse along `f` at `g^* F` followed by the pullback by `f` of the inverse along
`g` is `G` applied to the identification `f^* g^* F ≅ h^* F`, then the inverse along `h`, then the
identification `h^* (G ∘ F) ≅ f^* g^* (G ∘ F)`. -/
@[reassoc]
theorem pullbackSheafComposeIso_inv_app_comp_pullback_map_inv_app
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]
    [∀ z : Z, PreservesColimitsOfShape (OpenNhds z)ᵒᵖ G] (F : Z.Sheaf A) :
    (pullbackSheafComposeIso G f).inv.app ((pullback A g).obj F) ≫
        (pullback B f).map ((pullbackSheafComposeIso G g).inv.app F) =
      (sheafCompose _ G).map ((pullbackCompIsoOfEq A e).hom.app F) ≫
        (pullbackSheafComposeIso G h).inv.app F ≫
          (pullbackCompIsoOfEq B e).inv.app ((sheafCompose _ G).obj F) := by
  rw [← pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app_assoc G e,
    Iso.hom_inv_id_app]
  simp [-pullbackSheafComposeIso_hom]

/-- The square form of `pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app`: for a
commutative square `f ≫ g = f' ≫ g'`, the inverse along `f` at `g^* F` followed by the pullback by
`f` of the inverse along `g` is `G` applied to the identification `f^* g^* F ≅ f'^* g'^* F`, then
the inverse along `f'` at `g'^* F`, then the pullback by `f'` of the inverse along `g'`, then the
identification `f'^* g'^* (G ∘ F) ≅ f^* g^* (G ∘ F)`. -/
@[reassoc]
theorem pullbackSheafComposeIso_inv_app_comp_pullback_map_inv_app_of_comm {Y' : TopCat.{u}}
    {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (sq : f ≫ g = f' ≫ g')
    [(Opens.grothendieckTopology Y').HasSheafCompose G]
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]
    [∀ y : Y', PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]
    [∀ z : Z, PreservesColimitsOfShape (OpenNhds z)ᵒᵖ G] (F : Z.Sheaf A) :
    (pullbackSheafComposeIso G f).inv.app ((pullback A g).obj F) ≫
        (pullback B f).map ((pullbackSheafComposeIso G g).inv.app F) =
      (sheafCompose _ G).map ((pullbackCompIsoOfEq A sq).hom.app F) ≫
        (sheafCompose _ G).map ((pullbackCompIsoOfEq A (f := f') (g := g') rfl).inv.app F) ≫
        (pullbackSheafComposeIso G f').inv.app ((pullback A g').obj F) ≫
        (pullback B f').map ((pullbackSheafComposeIso G g').inv.app F) ≫
        (pullbackCompIsoOfEq B (f := f') (g := g') rfl).hom.app ((sheafCompose _ G).obj F) ≫
        (pullbackCompIsoOfEq B sq).inv.app ((sheafCompose _ G).obj F) := by
  rw [← cancel_mono ((pullbackCompIsoOfEq B sq).hom.app ((sheafCompose _ G).obj F))]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app,
    pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app G (f := f') (g := g') rfl]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- `pullbackSheafComposeIso_hom_app_of_comp_eq` solved for the pullback by `f` of the
isomorphism along `g`: the identification `h^* (G ∘ F) ≅ f^* g^* (G ∘ F)` for `h = f ≫ g`,
followed by the pullback by `f` of the isomorphism `g^* (G ∘ F) ≅ G ∘ g^* F`, is the isomorphism
along `h`, then `G` applied to the identification `h^* F ≅ f^* g^* F`, then the inverse
`G ∘ f^* g^* F ≅ f^* (G ∘ g^* F)` along `f`. -/
@[reassoc]
theorem pullbackCompIsoOfEq_inv_app_comp_pullback_map_pullbackSheafComposeIso_hom_app
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]
    [∀ z : Z, PreservesColimitsOfShape (OpenNhds z)ᵒᵖ G] (F : Z.Sheaf A) :
    (pullbackCompIsoOfEq B e).inv.app ((sheafCompose _ G).obj F) ≫
        (pullback B f).map ((pullbackSheafComposeIso G g).hom.app F) =
      (pullbackSheafComposeIso G h).hom.app F ≫
        (sheafCompose _ G).map ((pullbackCompIsoOfEq A e).inv.app F) ≫
          (pullbackSheafComposeIso G f).inv.app ((pullback A g).obj F) := by
  rw [← cancel_mono ((pullbackSheafComposeIso G f).hom.app _), Category.assoc, Category.assoc,
    Category.assoc, Iso.inv_hom_id_app, pullbackSheafComposeIso_hom_app_of_comp_eq]
  simp [-pullbackSheafComposeIso_hom]

/-- The comparison morphism `(𝟙 X)^* (G ∘ F) ⟶ G ∘ (𝟙 X)^* F` along the identity of `X`, followed
by `G` applied to the isomorphism `(𝟙 X)^* F ≅ F` of Tau Ceti's `TopCat.Sheaf.pullbackIdIso`, is
that isomorphism for `B` at `G ∘ F`. -/
@[reassoc]
theorem pullbackSheafComposeComparison_app_id (F : X.Sheaf A) :
    (pullbackSheafComposeComparison G (𝟙 X)).app F ≫
        (sheafCompose _ G).map ((pullbackIdIso A X).hom.app F) =
      (pullbackIdIso B X).hom.app ((sheafCompose _ G).obj F) := by
  refine pullback_hom_ext' (NatTrans.ext (funext fun ⟨U⟩ ↦ ?_))
  simp only [NatTrans.comp_app, Presheaf.pushforward_map_app',
    ObjectProperty.FullSubcategory.comp_hom, sheafCompose_map_hom, Functor.whiskerRight_app]
  rw [pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app_assoc,
    ← G.map_comp, pullbackPushforwardUnit_id_app_comp_pullbackIdIso_hom_app_hom_app,
    pullbackPushforwardUnit_id_app_comp_pullbackIdIso_hom_app_hom_app]
  simp only [sheafCompose_obj_obj, Functor.comp_map]

/-- The form of `pullbackSheafComposeComparison_app_id` for the isomorphism
`(𝟙 X)^* (G ∘ F) ≅ G ∘ (𝟙 X)^* F` of `pullbackSheafComposeIso`, for a functor `G` that preserves
the colimits that define the stalks at every point of `X`. -/
@[reassoc]
theorem pullbackSheafComposeIso_hom_app_id [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    (F : X.Sheaf A) :
    (pullbackSheafComposeIso G (𝟙 X)).hom.app F ≫
        (sheafCompose _ G).map ((pullbackIdIso A X).hom.app F) =
      (pullbackIdIso B X).hom.app ((sheafCompose _ G).obj F) := by
  simpa only [pullbackSheafComposeIso_hom] using pullbackSheafComposeComparison_app_id G F

/-- **Moving a functor past a composite of isomorphisms along a composite of maps.** For
`f ≫ g = h` and isomorphisms `R₀ : f^* F₁ ≅ F₀`, `R₁ : g^* F₂ ≅ F₁`, two isomorphisms
`h^* (G ∘ F₂) ≅ G ∘ F₀` agree:

* the isomorphism `h^* (G ∘ F₂) ≅ G ∘ h^* F₂` of `pullbackSheafComposeIso`, followed by `G`
  applied to the composite `h^* F₂ ≅ f^* g^* F₂ ≅ f^* F₁ ≅ F₀`;
* the identification `h^* ≅ f^* g^*` of Tau Ceti's `TopCat.Sheaf.pullbackCompIsoOfEq`, then `f^*`
  of `g^* (G ∘ F₂) ≅ G ∘ g^* F₂ ≅ G ∘ F₁`, then `f^* (G ∘ F₁) ≅ G ∘ f^* F₁ ≅ G ∘ F₀`. -/
theorem pullbackSheafComposeIso_app_trans_sheafCompose_mapIso_comp
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]
    [∀ z : Z, PreservesColimitsOfShape (OpenNhds z)ᵒᵖ G] {F₀ : X.Sheaf A} {F₁ : Y.Sheaf A}
    {F₂ : Z.Sheaf A} (R₀ : (pullback A f).obj F₁ ≅ F₀) (R₁ : (pullback A g).obj F₂ ≅ F₁) :
    (pullbackSheafComposeIso G h).app F₂ ≪≫
        (sheafCompose _ G).mapIso ((pullbackCompIsoOfEq A e).symm.app F₂ ≪≫
          (pullback A f).mapIso R₁ ≪≫ R₀) =
      (pullbackCompIsoOfEq B e).symm.app ((sheafCompose _ G).obj F₂) ≪≫
        (pullback B f).mapIso ((pullbackSheafComposeIso G g).app F₂ ≪≫
          (sheafCompose _ G).mapIso R₁) ≪≫
        (pullbackSheafComposeIso G f).app F₁ ≪≫ (sheafCompose _ G).mapIso R₀ := by
  ext : 1
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  rw [pullbackSheafComposeIso_hom_naturality_assoc,
    pullbackCompIsoOfEq_inv_app_comp_pullback_map_pullbackSheafComposeIso_hom_app_assoc,
    Iso.inv_hom_id_app_assoc]

end PullbackComp

section Paste

variable {A : Type v} {B : Type w} [Category.{u} A] [Category.{u} B]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {FB : B → B → Type*} {CB : B → Type u} [∀ X Y, FunLike (FB X Y) (CB X) (CB Y)]
  [ConcreteCategory.{u} B FB] [HasColimits B] [HasLimits B]
  [PreservesLimits (CategoryTheory.forget B)] [PreservesFilteredColimits (CategoryTheory.forget B)]
  [(CategoryTheory.forget B).ReflectsIsomorphisms]
  (G : A ⥤ B) {W V U Z : TopCat.{u}} {a : W ⟶ V} {b : V ⟶ U} {c : W ⟶ U} (e : a ≫ b = c)
  {j : U ⟶ Z} {jV : V ⟶ Z} {jW : W ⟶ Z} (hV : b ≫ j = jV) (hW : c ≫ j = jW) (hW' : a ≫ jV = jW)
  [(Opens.grothendieckTopology W).HasSheafCompose G]
  [(Opens.grothendieckTopology V).HasSheafCompose G]
  [(Opens.grothendieckTopology U).HasSheafCompose G]
  [∀ x : W, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
  [∀ y : V, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]
  [∀ z : U, PreservesColimitsOfShape (OpenNhds z)ᵒᵖ G]

/-- Pulling back a morphism `θ : H ⟶ G ∘ j^* F` along a composite `c = a ≫ b` and transporting it
to `G ∘ a^* jV^* F`, for factorizations `b ≫ j = jV`, `c ≫ j = jW` and `a ≫ jV = jW`, is the
identification `c^* H ≅ a^* b^* H` followed by the pullback along `a` of `b^* θ` transported to
`G ∘ jV^* F`. -/
theorem pullback_map_comp_pullbackSheafComposeIso_hom_app_comp_of_comp_eq (F : Z.Sheaf A)
    {H : U.Sheaf B} (θ : H ⟶ (sheafCompose _ G).obj ((pullback A j).obj F)) :
    (pullback B c).map θ ≫ (pullbackSheafComposeIso G c).hom.app ((pullback A j).obj F) ≫
      (sheafCompose _ G).map ((pullbackCompIsoOfEq A hW).hom.app F) ≫
      (sheafCompose _ G).map ((pullbackCompIsoOfEq A hW').inv.app F) ≫
      (pullbackSheafComposeIso G a).inv.app ((pullback A jV).obj F) =
    (pullbackCompIsoOfEq B e).inv.app H ≫ (pullback B a).map ((pullback B b).map θ ≫
      (pullbackSheafComposeIso G b).hom.app ((pullback A j).obj F) ≫
      (sheafCompose _ G).map ((pullbackCompIsoOfEq A hV).hom.app F)) := by
  rw [← cancel_epi ((pullbackCompIsoOfEq B e).hom.app H), Iso.hom_inv_id_app_assoc,
    ← pullbackCompIsoOfEq_hom_naturality_assoc]
  simp only [Functor.map_comp]
  congr 1
  rw [pullbackCompIsoOfEq_hom_app_comp_pullbackSheafComposeIso_hom_app_assoc G e]
  congr 1
  rw [← cancel_mono ((pullbackSheafComposeIso G a).hom.app _)]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  rw [pullbackSheafComposeIso_hom_naturality]
  congr 1
  -- `erw`: the identities sit at objects written through composite functors, `(F ⋙ G).obj X`,
  -- which `rw` does not unfold
  erw [Category.comp_id]
  simp only [← Functor.map_comp]
  rw [← pullbackCompIsoOfEq_hom_app_comp_assoc hV hW' e hW, Iso.hom_inv_id_app]
  erw [Category.comp_id]

end Paste

section PullbackIhomTensor

open MonoidalCategory

variable {A : Type v} [Category.{u} A] [MonoidalCategory A] [MonoidalClosed A]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {X Y : TopCat.{u}} (f : X ⟶ Y) (L₁ L₂ : A)
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom L₁)]
  [(Opens.grothendieckTopology Y).HasSheafCompose (ihom L₁)]
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom L₂)]
  [(Opens.grothendieckTopology Y).HasSheafCompose (ihom L₂)]
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom (L₁ ⊗ L₂))]
  [(Opens.grothendieckTopology Y).HasSheafCompose (ihom (L₁ ⊗ L₂))]

/-- The comparison morphism `f^* (G ∘ F) ⟶ G ∘ f^* F` is compatible with currying the twists:
for the twist `Hom(L₁ ⊗ L₂, -)`, the comparison followed by the currying isomorphism
`Hom(L₁ ⊗ L₂, f^* F) ≅ Hom(L₂, Hom(L₁, f^* F))` of `CategoryTheory.Sheaf.sheafComposeIhomTensorIso`
is the pullback of the currying isomorphism for `F`, followed by the comparison for `Hom(L₂, -)`
at `Hom(L₁, F)` and by `Hom(L₂, -)` applied to the comparison for `Hom(L₁, -)` at `F`. When the
three twists preserve the colimits that define stalks, for instance for finitely presented modules
`L₁` and `L₂`, the comparisons are the isomorphisms `pullbackSheafComposeIso`
(`pullbackSheafComposeIso_hom`). -/
@[reassoc]
theorem pullbackSheafComposeComparison_ihom_tensor_app (F : Y.Sheaf A) :
    (pullbackSheafComposeComparison (ihom (L₁ ⊗ L₂)) f).app F ≫
        (CategoryTheory.Sheaf.sheafComposeIhomTensorIso L₁ L₂).hom.app ((pullback A f).obj F) =
      (pullback A f).map ((CategoryTheory.Sheaf.sheafComposeIhomTensorIso L₁ L₂).hom.app F) ≫
        (pullbackSheafComposeComparison (ihom L₂) f).app ((sheafCompose _ (ihom L₁)).obj F) ≫
          (sheafCompose _ (ihom L₂)).map ((pullbackSheafComposeComparison (ihom L₁) f).app F) := by
  simp only [CategoryTheory.Sheaf.sheafComposeIhomTensorIso_def, Iso.trans_hom,
    NatTrans.comp_app, sheafComposeMapIso_hom]
  rw [← pullbackSheafComposeComparison_naturality_app_assoc,
    pullbackSheafComposeComparison_comp_app, Functor.map_comp, Category.assoc]

/-- The form of `pullbackSheafComposeComparison_ihom_tensor_app` for the inverses of
`pullbackSheafComposeIso`, with a natural transformation `η : G ⟶ Hom(L₁ ⊗ L₂, -)` into the twist
in front: at `F`, the inverse for `G`, then the pullback of `η` and of the currying
`Hom(L₁ ⊗ L₂, -) ≅ Hom(L₂, Hom(L₁, -))` of `CategoryTheory.Sheaf.sheafComposeIhomTensorIso`, is
`η` and the currying at `f^* F`, then `Hom(L₂, -)` of the inverse for `Hom(L₁, -)`, then the
inverse for `Hom(L₂, -)`. The twist `Hom(L₁ ⊗ L₂, -)` itself need not preserve the colimits that
define stalks. -/
@[reassoc]
theorem pullbackSheafComposeIso_inv_app_comp_sheafComposeIhomTensorIso_hom_app
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L₁)]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (ihom L₁)]
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L₂)]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (ihom L₂)]
    {G : A ⥤ A} (η : G ⟶ ihom (L₁ ⊗ L₂)) [(Opens.grothendieckTopology X).HasSheafCompose G]
    [(Opens.grothendieckTopology Y).HasSheafCompose G]
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G] (F : Y.Sheaf A) :
    (pullbackSheafComposeIso G f).inv.app F ≫
        (pullback A f).map ((sheafCompose_map _ η).app F) ≫
          (pullback A f).map ((CategoryTheory.Sheaf.sheafComposeIhomTensorIso L₁ L₂).hom.app F) =
      (sheafCompose_map _ η).app ((pullback A f).obj F) ≫
        (CategoryTheory.Sheaf.sheafComposeIhomTensorIso L₁ L₂).hom.app ((pullback A f).obj F) ≫
          (sheafCompose _ (ihom L₂)).map ((pullbackSheafComposeIso (ihom L₁) f).inv.app F) ≫
            (pullbackSheafComposeIso (ihom L₂) f).inv.app ((sheafCompose _ (ihom L₁)).obj F) := by
  rw [← cancel_epi ((pullbackSheafComposeIso G f).hom.app F), Iso.hom_inv_id_app_assoc]
  simp only [pullbackSheafComposeIso_hom]
  rw [← pullbackSheafComposeComparison_naturality_app_assoc,
    pullbackSheafComposeComparison_ihom_tensor_app_assoc]
  congr 2
  rw [← pullbackSheafComposeIso_hom, ← pullbackSheafComposeIso_hom, ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app]
  simp [-pullbackSheafComposeIso_hom]

end PullbackIhomTensor

section PullbackIhomTensorTrans

variable {k : Type u} [CommRing k]

open MonoidalCategory

/-- **Moving twists past pullbacks is compatible with composing the comparisons of two steps.**
For sheaves `FK`, `FJ`, `FI` of `k`-modules on spaces `ZK`, `ZJ`, `ZI`, maps `ιK : W ⟶ ZK`,
`ιK' : W' ⟶ ZK`, `ιJ : W'' ⟶ ZJ`, `ψ' : W' ⟶ ZJ`, `ψ'' : W'' ⟶ ZI`, `ψ : W ⟶ ZI`,
`j : W ⟶ W'` and `q : W ⟶ W''` with `j ≫ ιK' = ιK`, `q ≫ ιJ = j ≫ ψ'` and `q ≫ ψ'' = ψ`,
consider composites `ιK^* Hom(LK, FK) ⟶ Hom(LI, ψ^* FI)` of four steps: the twist moved past
`ιK^*` (`pullbackSheafComposeIso`), a natural transformation `σIK : ihom LK ⟶ ihom (Λ ⊗ LI)`
followed by the currying `CategoryTheory.Sheaf.sheafComposeIhomTensorIso`, `Hom(LI, ΦIK)` for a
morphism `ΦIK : Hom(Λ, ιK^* FK) ⟶ ψ^* FI`, and the twist moved back past `ψ^*`. Suppose that
`ΦIK` is assembled from `ΦJK` and `ΦIJ` through `κ : ihom Λ ⟶ ihom (Λ₁ ⊗ Λ₂)` and the
identifications of iterated pullbacks (`hΦ`), and that `σIK` and `κ` followed by the curryings
agree with `σJK` and `σIJ` followed by the curryings (`hσ`). Then the composite along `ιK`
and `ψ` is the composite of the same shape along `ιK'` and `ψ'`, pulled back by `j`, followed
by the one along `ιJ` and `ψ''`, pulled back by `q`, up to those identifications. -/
theorem pullbackSheafComposeIso_sheafComposeIhomTensorIso_trans
    {LK LJ LI Λ Λ₁ Λ₂ : ModuleCat.{u} k} [Limits.PreservesFilteredColimits (ihom LK)]
    [Limits.PreservesFilteredColimits (ihom LJ)] [Limits.PreservesFilteredColimits (ihom LI)]
    [Limits.PreservesFilteredColimits (ihom Λ₁)] [Limits.PreservesFilteredColimits (ihom Λ₂)]
    {W W' W'' ZK ZJ ZI : TopCat.{u}} {ιK : W ⟶ ZK} {ιK' : W' ⟶ ZK} {ιJ : W'' ⟶ ZJ}
    {ψ' : W' ⟶ ZJ} {ψ'' : W'' ⟶ ZI} {ψ : W ⟶ ZI} {j : W ⟶ W'} {q : W ⟶ W''}
    (ej : j ≫ ιK' = ιK) (eq : q ≫ ιJ = j ≫ ψ') (eψ : q ≫ ψ'' = ψ)
    (FK : ZK.Sheaf (ModuleCat.{u} k)) (FJ : ZJ.Sheaf (ModuleCat.{u} k))
    (FI : ZI.Sheaf (ModuleCat.{u} k))
    (σIK : ihom LK ⟶ ihom (Λ ⊗ LI)) (σJK : ihom LK ⟶ ihom (Λ₁ ⊗ LJ))
    (σIJ : ihom LJ ⟶ ihom (Λ₂ ⊗ LI)) (κ : ihom Λ ⟶ ihom (Λ₁ ⊗ Λ₂))
    (ΦIK : (sheafCompose _ (ihom Λ)).obj ((Sheaf.pullback (ModuleCat.{u} k) ιK).obj FK) ⟶
      (Sheaf.pullback (ModuleCat.{u} k) ψ).obj FI)
    (ΦJK : (sheafCompose _ (ihom Λ₁)).obj ((Sheaf.pullback (ModuleCat.{u} k) ιK').obj FK) ⟶
      (Sheaf.pullback (ModuleCat.{u} k) ψ').obj FJ)
    (ΦIJ : (sheafCompose _ (ihom Λ₂)).obj ((Sheaf.pullback (ModuleCat.{u} k) ιJ).obj FJ) ⟶
      (Sheaf.pullback (ModuleCat.{u} k) ψ'').obj FI)
    (hΦ : ΦIK = (sheafCompose_map _ κ).app _ ≫
      (CategoryTheory.Sheaf.sheafComposeIhomTensorIso Λ₁ Λ₂).hom.app _ ≫
      (sheafCompose _ (ihom Λ₂)).map
        ((sheafCompose _ (ihom Λ₁)).map
            ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) ej).inv.app FK) ≫
          (Sheaf.pullbackSheafComposeIso (ihom Λ₁) j).inv.app
            ((Sheaf.pullback (ModuleCat.{u} k) ιK').obj FK) ≫
          (Sheaf.pullback (ModuleCat.{u} k) j).map ΦJK ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := j) (g := ψ') rfl).hom.app FJ ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) eq).inv.app FJ) ≫
      (Sheaf.pullbackSheafComposeIso (ihom Λ₂) q).inv.app
        ((Sheaf.pullback (ModuleCat.{u} k) ιJ).obj FJ) ≫
      (Sheaf.pullback (ModuleCat.{u} k) q).map ΦIJ ≫
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) eψ).hom.app FI)
    (hσ : (sheafCompose_map _ σIK).app ((Sheaf.pullback (ModuleCat.{u} k) ιK).obj FK) ≫
        (CategoryTheory.Sheaf.sheafComposeIhomTensorIso Λ LI).hom.app
          ((Sheaf.pullback (ModuleCat.{u} k) ιK).obj FK) ≫
        (sheafCompose _ (ihom LI)).map
          ((sheafCompose_map _ κ).app ((Sheaf.pullback (ModuleCat.{u} k) ιK).obj FK) ≫
            (CategoryTheory.Sheaf.sheafComposeIhomTensorIso Λ₁ Λ₂).hom.app
              ((Sheaf.pullback (ModuleCat.{u} k) ιK).obj FK)) =
      (sheafCompose_map _ σJK).app ((Sheaf.pullback (ModuleCat.{u} k) ιK).obj FK) ≫
        (CategoryTheory.Sheaf.sheafComposeIhomTensorIso Λ₁ LJ).hom.app
          ((Sheaf.pullback (ModuleCat.{u} k) ιK).obj FK) ≫
        (sheafCompose_map _ σIJ).app
          ((sheafCompose _ (ihom Λ₁)).obj ((Sheaf.pullback (ModuleCat.{u} k) ιK).obj FK)) ≫
        (CategoryTheory.Sheaf.sheafComposeIhomTensorIso Λ₂ LI).hom.app
          ((sheafCompose _ (ihom Λ₁)).obj ((Sheaf.pullback (ModuleCat.{u} k) ιK).obj FK))) :
    (Sheaf.pullbackSheafComposeIso (ihom LK) ιK).hom.app FK ≫
        (sheafCompose_map _ σIK).app _ ≫
        (CategoryTheory.Sheaf.sheafComposeIhomTensorIso Λ LI).hom.app _ ≫
        (sheafCompose _ (ihom LI)).map ΦIK ≫
        (Sheaf.pullbackSheafComposeIso (ihom LI) ψ).inv.app FI =
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) ej).inv.app
          ((sheafCompose _ (ihom LK)).obj FK) ≫
        (Sheaf.pullback (ModuleCat.{u} k) j).map
          ((Sheaf.pullbackSheafComposeIso (ihom LK) ιK').hom.app FK ≫
            (sheafCompose_map _ σJK).app _ ≫
            (CategoryTheory.Sheaf.sheafComposeIhomTensorIso Λ₁ LJ).hom.app _ ≫
            (sheafCompose _ (ihom LJ)).map ΦJK ≫
            (Sheaf.pullbackSheafComposeIso (ihom LJ) ψ').inv.app FJ) ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := j) (g := ψ') rfl).hom.app
          ((sheafCompose _ (ihom LJ)).obj FJ) ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) eq).inv.app
          ((sheafCompose _ (ihom LJ)).obj FJ) ≫
        (Sheaf.pullback (ModuleCat.{u} k) q).map
          ((Sheaf.pullbackSheafComposeIso (ihom LJ) ιJ).hom.app FJ ≫
            (sheafCompose_map _ σIJ).app _ ≫
            (CategoryTheory.Sheaf.sheafComposeIhomTensorIso Λ₂ LI).hom.app _ ≫
            (sheafCompose _ (ihom LI)).map ΦIJ ≫
            (Sheaf.pullbackSheafComposeIso (ihom LI) ψ'').inv.app FI) ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) eψ).hom.app
          ((sheafCompose _ (ihom LI)).obj FI) := by
  subst hΦ
  simp only [Functor.map_comp] at hσ
  rw [← cancel_epi ((Sheaf.pullbackSheafComposeIso (ihom LK) ιK).inv.app FK),
    Iso.inv_hom_id_app_assoc]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hσ,
    Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullback_map_pullbackSheafComposeIso_hom_app_assoc,
    Iso.inv_hom_id_app_assoc,
    Sheaf.pullbackSheafComposeIso_inv_app_comp_sheafComposeIhomTensorIso_hom_app_assoc]
  conv_rhs => rw [NatTrans.naturality_assoc, NatTrans.naturality_assoc]
  simp only [Functor.comp_map]
  refine whisker_eq _ (whisker_eq _ ?_)
  conv_rhs => rw [Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app_assoc,
    Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullback_map_pullbackSheafComposeIso_hom_app_assoc,
    Iso.inv_hom_id_app_assoc,
    Sheaf.pullbackSheafComposeIso_inv_app_comp_sheafComposeIhomTensorIso_hom_app_assoc]
  simp only [← Functor.map_comp_assoc]
  conv_rhs => rw [NatTrans.naturality_assoc, NatTrans.naturality_assoc]
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
  refine whisker_eq _ (whisker_eq _ ?_)
  conv_rhs => rw [Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app]

end PullbackIhomTensorTrans

section PullbackIhomIsoUnit

open MonoidalCategory

variable {A : Type v} [Category.{u} A] [MonoidalCategory A] [MonoidalClosed A]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {X Y : TopCat.{u}} (f : X ⟶ Y) {L : A} (e : L ≅ 𝟙_ A)
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom L)]
  [(Opens.grothendieckTopology Y).HasSheafCompose (ihom L)]

/-- The comparison morphism `f^* Hom(L, F) ⟶ Hom(L, f^* F)` followed by the identification
`CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e` of `Hom(L, f^* F)` with `f^* F`, for
`e : L ≅ 𝟙_ A`, is the pullback of that identification at `F`. -/
@[reassoc]
theorem pullbackSheafComposeComparison_app_comp_sheafComposeIhomIsoOfIsoUnit_hom
    (F : Y.Sheaf A) :
    (pullbackSheafComposeComparison (ihom L) f).app F ≫
        (CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e ((pullback A f).obj F)).hom =
      (pullback A f).map (CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e F).hom := by
  refine pullback_hom_ext' (NatTrans.ext (funext fun ⟨U⟩ ↦ ?_))
  simp [← pullbackPushforwardUnit_naturality_app,
    pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app_assoc]

/-- The form of `pullbackSheafComposeComparison_app_comp_sheafComposeIhomIsoOfIsoUnit_hom` for
the inverse `Hom(L, f^* F) ≅ f^* Hom(L, F)` of `pullbackSheafComposeIso`: followed by the pullback
of `CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e` at `F`, it is that identification at
`f^* F`. -/
@[reassoc]
theorem pullbackSheafComposeIso_inv_app_comp_map_sheafComposeIhomIsoOfIsoUnit_hom
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L)]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (ihom L)] (F : Y.Sheaf A) :
    (pullbackSheafComposeIso (ihom L) f).inv.app F ≫
        (pullback A f).map (CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e F).hom =
      (CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e ((pullback A f).obj F)).hom := by
  rw [← cancel_epi ((pullbackSheafComposeIso (ihom L) f).hom.app F), Iso.hom_inv_id_app_assoc,
    pullbackSheafComposeIso_hom,
    pullbackSheafComposeComparison_app_comp_sheafComposeIhomIsoOfIsoUnit_hom]

end PullbackIhomIsoUnit

end Sheaf

end TopCat

end
