/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Homeomorph
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorEq

/-!
# Transport of orientation sheaves between models on vector spaces of the same dimension

`SymplecticGeometry.orientationSheafPushforwardIsoOfIsHomeomorph` transports the orientation sheaf
along a homeomorphism `φ : M → N` when `M` and `N` are charted on models with the same vector
space `E`. This file allows two vector spaces `E₁` and `E₂` of the same finite dimension: for
a homeomorphism `φ : M ≃ₜ N`, with `M` charted with `I₁` on `E₁` and `N` charted with `I₂`
on `E₂`, `SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` identifies
the pushforward along `φ` of `orientationSheaf k M I₁` with `orientationSheaf k N I₂`.

The construction gives `M` the charts of `N` pulled back along `φ`, Mathlib's
`Homeomorph.chartedSpace` for the inverse of `φ`. For them the manifold interior of `M` is
`φ ⁻¹' I₂.interior N` (`IsLocalHomeomorph.preimage_modelWithCorners_interior`), which is also
the interior of `M` for `I₁`, since `E₁` and `E₂` have the same dimension
(`Homeomorph.modelWithCornersInterior_eq_symm_chartedSpace`). So the
orientation sheaf of `M` for `I₁` is that for `I₂` and the pulled-back charts
(`SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`), and for the latter the
transport with one vector space applies.

The construction uses `orientationSheafPushforwardIsoOfHomeomorph`, and its source is written as
the pushforward along `(TopCat.isoOfHomeo φ).hom`, so that it composes on the nose with
`TopCat.Sheaf.pullbackInvIsoPushforwardHom`.

For a homeomorphism `φ : M ≃ₜ N` and a point `x` of `M`, the transport induces the stalk
isomorphism `SymplecticGeometry.orientationSheafStalkIsoOfFinrankEqOfHomeomorph`, with its germ
lemma `germ_orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom`. Its definition lands in the
stalk at `(TopCat.isoOfHomeo φ).hom x`; the passage to the stalk at `φ x` is written as an
`eqToHom` in `orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_eq_comp_eqToHom`, which the
proof of
`stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`
uses in place of unfolding `TopCat.isoOfHomeo`. For a morphism of sheaves
`S : G ⟶ orientationSheaf k M I₁`, the pushforward of `S` along `φ` followed by the transport
acts on stalks as the stalk map of `S` followed by this isomorphism: read through
`TopCat.Presheaf.stalkPushforward` in the theorem
`stalkFunctor_map_pushforward_map_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom`
and, after `TopCat.Sheaf.pullbackInvIsoPushforwardHom`, through `TopCat.Sheaf.stalkPullbackIso`
in the theorem
`stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`.
These are the forms for two vector spaces of
`stalkFunctor_map_pushforward_map_comp_orientationSheafPushforwardIsoOfHomeomorph_hom` and
`stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPushforwardIsoOfHomeomorph`. The
first follows the proof of its form for one vector space; the second, like its form for one
vector space, is a case of the `TopCat.Sheaf` lemma
`stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_comp`.
At a point of the interior of `M`, read in local homology through
`orientationSheafStalkIsoOfMemInterior` on both sides, the stalk isomorphism is the change of
degree from `dim E₁` to `dim E₂` followed by the map of local homology of `φ`, as the theorem
`orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom`
states. From this, for homeomorphisms `φ' : M' ≃ₜ N'`, `a : M ≃ₜ M'` and `b : N ≃ₜ N'` with
`φ' ∘ a = b ∘ φ`, the stalk isomorphisms of `φ` and `φ'` commute with those of `a` and `b` at
points of the interior of `M`, the theorem
`orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_comp_orientationSheafStalkIsoOfHomeomorph_hom`.

When `M` carries charts on models `I₁` and `I₂` on `E₁` and `E₂` with the same manifold interior,
its two orientation sheaves are equal
(`SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`). This identification
commutes with the transport along a homeomorphism `a : M → N`, where `N` too carries two such
charted structures: on stalks at interior points, read in local homology
(`SymplecticGeometry.eqToHom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom_of_finrank_eq`), and
for the transports themselves, by `orientationSheaf_hom_ext`
(`pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom`), also in the
form for a homeomorphism `a : M ≃ₜ N`
(`pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfHomeomorph_hom`, through
`orientationSheafPushforwardIsoOfHomeomorph_hom_eq_pushforwardEq_hom_app_comp`).

From this and the composition rule for one vector space,
`orientationSheafPushforwardIsoOfHomeomorph_hom_trans`, the transport across models respects
composition: for `f : M ≃ₜ N` and `g : N ≃ₜ P`, with `P` charted on a third vector space `E₃` of
the same dimension, the transport along `f.trans g` is the pushforward along `g` of the transport
along `f` followed by the transport along `g`
(`SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom_trans`). For a
homeomorphism `φ : M ≃ₜ P` that is `f.trans g` only up to an equation in `TopCat`, the source of
the transport along `φ` is read as the iterated pushforward through
`TopCat.Sheaf.pushforwardCompIsoOfEq`
(`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom_of_comp_eq`). When `E₁` and `E₂` are
the same space `E`, the transport across models is the transport for one vector space, also when
the models of `M` and `N` differ. This is the last theorem of the file, whose name is too long
to fit in backticks on one line.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Module TauCeti

universe w

variable (k : Type w) [Ring k] {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N]
  {E₁ : Type w} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {E₂ : Type w} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)

namespace SymplecticGeometry

section Transport

variable [ChartedSpace H₁ M] [ChartedSpace H₂ N]

/-- For a homeomorphism `φ : M ≃ₜ N`, with `M` charted on `E₁` and `N` on `E₂` of the same finite
dimension, the pushforward along `(TopCat.isoOfHomeo φ).hom` of the orientation sheaf of `M` is
isomorphic to the orientation sheaf of `N`: through the equality of the orientation sheaf of `M`
with that for the charts of `N` pulled back along `φ`, followed by
`orientationSheafPushforwardIsoOfHomeomorph` for those charts. With its source in this form it
composes on the nose with `TopCat.Sheaf.pullbackInvIsoPushforwardHom` for `TopCat.isoOfHomeo φ`. -/
def orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph (hE : finrank ℝ E₁ = finrank ℝ E₂)
    (φ : M ≃ₜ N) :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).obj
        (orientationSheaf k M I₁) ≅
      orientationSheaf k N I₂ :=
  letI : ChartedSpace H₂ M := φ.symm.chartedSpace
  (TopCat.Sheaf.pushforward _
      (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).mapIso
      (eqToIso (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE
        (φ.modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE))) ≪≫
    orientationSheafPushforwardIsoOfHomeomorph k I₂ I₂ φ

theorem orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_def
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : M ≃ₜ N) :
    orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ =
      letI : ChartedSpace H₂ M := φ.symm.chartedSpace
      (TopCat.Sheaf.pushforward _
          (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).mapIso
          (eqToIso (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE
            (φ.modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE))) ≪≫
        orientationSheafPushforwardIsoOfHomeomorph k I₂ I₂ φ :=
  (rfl)

/-- For a homeomorphism `φ : M ≃ₜ N`, with `M` charted on `E₁` and `N` on `E₂` of the same finite
dimension, and a point `x` of `M`, the stalk at `x` of the orientation sheaf of `M` is isomorphic
to the stalk at `φ x` of the orientation sheaf of `N`: this is
`TopCat.Presheaf.stalkIsoOfPushforwardIso` for
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`. -/
def orientationSheafStalkIsoOfFinrankEqOfHomeomorph (hE : finrank ℝ E₁ = finrank ℝ E₂)
    (φ : M ≃ₜ N) (x : M) :
    (orientationSheaf k M I₁).presheaf.stalk x ≅ (orientationSheaf k N I₂).presheaf.stalk (φ x) :=
  TopCat.Presheaf.stalkIsoOfPushforwardIso φ.isInducing
    ((TopCat.Sheaf.forget _ _).mapIso
      (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ)) x

theorem orientationSheafStalkIsoOfFinrankEqOfHomeomorph_def (hE : finrank ℝ E₁ = finrank ℝ E₂)
    (φ : M ≃ₜ N) (x : M) :
    orientationSheafStalkIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ x =
      TopCat.Presheaf.stalkIsoOfPushforwardIso φ.isInducing
        ((TopCat.Sheaf.forget _ _).mapIso
          (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ)) x :=
  (rfl)

/-- `orientationSheafStalkIsoOfFinrankEqOfHomeomorph` is `TopCat.Presheaf.stalkIsoOfPushforwardIso`
for `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` along `(TopCat.isoOfHomeo φ).hom`,
which lands in the stalk at `(TopCat.isoOfHomeo φ).hom x`, followed by the identification of the
stalks at that point and at `φ x`. Unlike `orientationSheafStalkIsoOfFinrankEqOfHomeomorph_def`,
both sides are morphisms between the same stalks without unfolding `TopCat.isoOfHomeo`. -/
theorem orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_eq_comp_eqToHom
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : M ≃ₜ N) (x : M) :
    (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ x).hom =
      (TopCat.Presheaf.stalkIsoOfPushforwardIso
          (TopCat.isInducing_of_isIso
            (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom)
          ((TopCat.Sheaf.forget _ _).mapIso
            (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ)) x).hom ≫
        eqToHom (congrArg (orientationSheaf k N I₂).presheaf.stalk (by simp)) := by
  rw [orientationSheafStalkIsoOfFinrankEqOfHomeomorph_def]
  -- `exact`: the `eqToHom` is between the stalks at `(TopCat.isoOfHomeo φ).hom x` and `φ x`,
  -- which are equal by unfolding, so it is an identity; this lemma states that equality once,
  -- so that its uses need no unfolding
  exact (Category.comp_id _).symm

/-- `orientationSheafStalkIsoOfFinrankEqOfHomeomorph` sends the germ at `x` of a section over the
preimage `φ⁻¹ V` of an open set `V` of `N` to the germ at `φ x` of its image over `V` under
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`. -/
theorem germ_orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : M ≃ₜ N) (V : Opens N) (x : M) (hx : φ x ∈ V) :
    (orientationSheaf k M I₁).presheaf.germ
          ((Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).obj V) x
          hx ≫
        (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ x).hom =
      (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ).hom.hom.app
          (Opposite.op V) ≫
        (orientationSheaf k N I₂).presheaf.germ V (φ x) hx := by
  rw [orientationSheafStalkIsoOfFinrankEqOfHomeomorph_def]
  -- `exact`: the component of `(TopCat.Sheaf.forget _ _).mapIso` is that of the sheaf morphism
  -- only by unfolding
  exact TopCat.Presheaf.germ_stalkIsoOfPushforwardIso_hom
    (f := (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom) _ _ V x hx

/-- `germ_orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom`
composed on the right with a morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem germ_orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_assoc
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : M ≃ₜ N) (V : Opens N) (x : M) (hx : φ x ∈ V)
    {Z : ModuleCat.{w} k} (h : (orientationSheaf k N I₂).presheaf.stalk (φ x) ⟶ Z) :
    (orientationSheaf k M I₁).presheaf.germ
          ((Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).obj V) x
          hx ≫
        (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ x).hom ≫ h =
      (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ).hom.hom.app
          (Opposite.op V) ≫
        (orientationSheaf k N I₂).presheaf.germ V (φ x) hx ≫ h :=
  ((reassoc_of% germ_orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom
    k I₁ I₂ hE φ V x hx) h).trans
    (Category.assoc _ _ _)

/-- For a homeomorphism `φ : M ≃ₜ N`, with `M` charted on `E₁` and `N` on `E₂` of the same finite
dimension, and a morphism of sheaves `S : G ⟶ orientationSheaf k M I₁` on `M`, the stalk map at
`φ x` of the pushforward of `S` along `(TopCat.isoOfHomeo φ).hom` followed by
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` is the comparison map
`TopCat.Presheaf.stalkPushforward` from the stalk of the pushforward of `G` at `φ x` to that of `G`
at `x`, followed by the stalk map of `S` at `x` and the stalk isomorphism
`orientationSheafStalkIsoOfFinrankEqOfHomeomorph` at `x`. -/
theorem
stalkFunctor_map_pushforward_map_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : M ≃ₜ N)
    {G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M)} (S : G ⟶ orientationSheaf k M I₁) (x : M) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of N) (φ x)).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{w} k)
            (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).map S ≫
          (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ).hom).hom =
      G.presheaf.stalkPushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom x ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x).map S.hom ≫
        (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ x).hom := by
  rw [orientationSheafStalkIsoOfFinrankEqOfHomeomorph_def]
  exact TopCat.Sheaf.stalkFunctor_map_pushforward_map_comp_iso_hom φ.isInducing
    (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ) S x

/-- For a homeomorphism `φ : M ≃ₜ N`, with `M` charted on `E₁` and `N` on `E₂` of the same finite
dimension, a morphism of sheaves `S : G ⟶ orientationSheaf k M I₁` on `M` and a point `y` of `N`,
the identification `TopCat.Sheaf.pullbackInvIsoPushforwardHom` of the inverse image of `G` along
`φ⁻¹` with its pushforward along `φ`, followed by the pushforward of `S` and the transport
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`, acts on the stalks at `y`, read through
`TopCat.Sheaf.stalkPullbackIso`, as the stalk map of `S` at `φ⁻¹ y`, followed by the stalk
isomorphism `orientationSheafStalkIsoOfFinrankEqOfHomeomorph` at `φ⁻¹ y` and the identification
of the stalks at the equal points `φ (φ⁻¹ y)` and `y`. -/
@[reassoc]
theorem
stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : M ≃ₜ N)
    {G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M)} (S : G ⟶ orientationSheaf k M I₁) (y : N) :
    (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).inv G y).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of N) y).map
        ((TopCat.Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{w} k)
            (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ)).hom.app G ≫
          (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
            (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).map S ≫
          (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ).hom).hom =
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
          ((TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).inv y)).map S.hom ≫
        (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ
          ((TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).inv y)).hom ≫
        eqToHom (congrArg (orientationSheaf k N I₂).presheaf.stalk (by simp)) := by
  rw [orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_eq_comp_eqToHom, Category.assoc]
  exact open TopCat.Sheaf in
    (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_comp
      (ModuleCat.{w} k) (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ)
      (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ) S y).trans
      (whisker_eq _ (whisker_eq _ (eqToHom_trans _ _).symm))

/-- The stalk isomorphism `orientationSheafStalkIsoOfFinrankEqOfHomeomorph` is the
identification of the stalks of the two equal orientation sheaves of `M`, for `I₁` and for the
charts of `N` pulled back along `φ`, followed by `orientationSheafStalkIsoOfHomeomorph` for the
pulled-back charts. -/
private theorem orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_eq
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : M ≃ₜ N) (x : M) :
    letI : ChartedSpace H₂ M := φ.symm.chartedSpace
    (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ x).hom =
      eqToHom (congrArg (fun F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M) ↦
          F.presheaf.stalk x) (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE
            (φ.modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE))) ≫
        (orientationSheafStalkIsoOfHomeomorph k I₂ I₂ φ x).hom := by
  rw [orientationSheafStalkIsoOfFinrankEqOfHomeomorph_def,
    orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_def,
    orientationSheafStalkIsoOfHomeomorph_def]
  exact TopCat.Sheaf.stalkIsoOfPushforwardIso_mapIso_eqToIso_trans_hom
    (f := (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom) φ.isInducing _ _ x

/-- At a point `p` of the interior of `M` for `I₁`, and a point `q` of the interior of `N` for
`I₂` equal to `φ p`, the stalk isomorphism `orientationSheafStalkIsoOfFinrankEqOfHomeomorph` at
`p`, followed by the identification of the stalks at `φ p` and `q`, and read in
`H_{dim E₁}(M, M ∖ {p})` and `H_{dim E₂}(N, N ∖ {q})` through
`orientationSheafStalkIsoOfMemInterior`, is the change of degree from `dim E₁` to `dim E₂`
followed by the map of local homology that `φ` induces. -/
@[reassoc]
theorem
orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : M ≃ₜ N) (p : I₁.interior M) (q : N) (hq : φ p = q)
    (hqI : q ∈ I₂.interior N) :
    (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ p).hom ≫
        eqToHom (congrArg (orientationSheaf k N I₂).presheaf.stalk hq) ≫
        (orientationSheafStalkIsoOfMemInterior k N I₂ ⟨q, hqI⟩).hom =
      (orientationSheafStalkIsoOfMemInterior k M I₁ p).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({p.val} : Set M)) hE) ≫
        localHomologyMap (ModuleCat.of k k) φ.toContinuousMap (S := {p.val}) (T := {q})
          (fun _ hx ↦ φ.injective ((Set.mem_singleton_iff.1 hx).trans hq.symm))
          (finrank ℝ E₂) := by
  let : ChartedSpace H₂ M := φ.symm.chartedSpace
  have hint := φ.modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE
  have hp₂ : p.val ∈ I₂.interior M := hint ▸ p.property
  have h1 :=
    orientationSheafStalkIsoOfHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
      k I₂ I₂ φ ⟨p.val, hp₂⟩ q hq hqI
  have h2 := eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k I₁ I₂ hE hint
    p.val p.property hp₂
  rw [orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_eq, Category.assoc]
  exact (whisker_eq _ h1).trans ((Category.assoc _ _ _).symm.trans
    ((eq_whisker h2 _).trans (Category.assoc _ _ _)))

/-- **Naturality of the stalk isomorphism.** Let `M'` be charted with `I₁` and `N'` with `I₂`, as
`M` and `N` are. For homeomorphisms `φ : M ≃ₜ N`, `φ' : M' ≃ₜ N'`, `a : M ≃ₜ M'` and
`b : N ≃ₜ N'` with `φ' ∘ a = b ∘ φ`, and a point `x` of the interior of `M` for `I₁`, the stalk
isomorphism `orientationSheafStalkIsoOfFinrankEqOfHomeomorph` of `φ` at `x` followed by the stalk
isomorphism `orientationSheafStalkIsoOfHomeomorph` of `b` at `φ x` is the stalk isomorphism of `a`
at `x` followed by that of `φ'` at `a x` and the identification of the stalks at
`φ' (a x) = b (φ x)`. -/
@[reassoc]
theorem
orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_comp_orientationSheafStalkIsoOfHomeomorph_hom
    {M' N' : Type w} [TopologicalSpace M'] [T2Space M'] [ChartedSpace H₁ M'] [TopologicalSpace N']
    [T2Space N'] [ChartedSpace H₂ N'] (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : M ≃ₜ N)
    (φ' : M' ≃ₜ N') (a : M ≃ₜ M') (b : N ≃ₜ N')
    (h : ∀ y, φ' (a y) = b (φ y)) (x : M) (hx : x ∈ I₁.interior M) :
    (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ x).hom ≫
        (orientationSheafStalkIsoOfHomeomorph k I₂ I₂ b (φ x)).hom =
      (orientationSheafStalkIsoOfHomeomorph k I₁ I₁ a x).hom ≫
        (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ' (a x)).hom ≫
        eqToHom (congrArg (orientationSheaf k N' I₂).presheaf.stalk (h x)) := by
  have hφx : φ x ∈ I₂.interior N :=
    φ.isOpenEmbedding.isLocalHomeomorph.mapsTo_modelWithCorners_interior I₁ I₂ hE hx
  have hax : a x ∈ I₁.interior M' :=
    a.isOpenEmbedding.isLocalHomeomorph.mapsTo_modelWithCorners_interior I₁ I₁ rfl hx
  have hq : b (φ x) ∈ I₂.interior N' :=
    b.isOpenEmbedding.isLocalHomeomorph.mapsTo_modelWithCorners_interior I₂ I₂ rfl hφx
  have e1 :=
    orientationSheafStalkIsoOfHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
      k I₂ I₂ b ⟨φ x, hφx⟩ (b (φ x)) rfl hq
  have e2 :=
  orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
      k I₁ I₂ hE φ ⟨x, hx⟩ (φ x) rfl hφx
  have e3 :=
    orientationSheafStalkIsoOfHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
      k I₁ I₁ a ⟨x, hx⟩ (a x) rfl hax
  have e4 :=
  orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
      k I₁ I₂ hE φ' ⟨a x, hax⟩ (b (φ x)) (h x) hq
  rw [eqToHom_refl, Category.id_comp] at e1 e2 e3
  -- the change of degree commutes with the map of local homology of `a`
  have e5 := eqToHom_naturality (fun n ↦ localHomologyMap (ModuleCat.of k k) a.toContinuousMap
    (S := {x}) (T := {a x}) (fun _ hy ↦ a.injective (Set.mem_singleton_iff.1 hy)) n) hE
  -- the maps of local homology of `φ' ∘ a` and of `b ∘ φ`
  have e6 : localHomologyMap (ModuleCat.of k k) a.toContinuousMap (S := {x}) (T := {a x})
        (fun _ hy ↦ a.injective (Set.mem_singleton_iff.1 hy)) (finrank ℝ E₂) ≫
      localHomologyMap (ModuleCat.of k k) φ'.toContinuousMap (S := {a x}) (T := {b (φ x)})
        (fun _ hy ↦ φ'.injective ((Set.mem_singleton_iff.1 hy).trans (h x).symm))
        (finrank ℝ E₂) =
      localHomologyMap (ModuleCat.of k k) φ.toContinuousMap (S := {x}) (T := {φ x})
          (fun _ hy ↦ φ.injective (Set.mem_singleton_iff.1 hy)) (finrank ℝ E₂) ≫
        localHomologyMap (ModuleCat.of k k) b.toContinuousMap (S := {φ x}) (T := {b (φ x)})
          (fun _ hy ↦ b.injective (Set.mem_singleton_iff.1 hy)) (finrank ℝ E₂) :=
    (localHomologyMap_comp _ _ _ _ _ _).trans
      ((localHomologyMap_congr _ (ContinuousMap.ext h) _ _).trans
        (localHomologyMap_comp _ _ _ _ _ _).symm)
  rw [← cancel_mono (orientationSheafStalkIsoOfMemInterior k N' I₂ ⟨b (φ x), hq⟩).hom]
  simp only [Category.assoc]
  rw [e4, reassoc_of% e3, reassoc_of% e5, e6, e1, reassoc_of% e2]

end Transport

section ChangeOfModels

variable {H₁' : Type*} [TopologicalSpace H₁'] (I₁' : ModelWithCorners ℝ E₁ H₁')
  {H₂' : Type*} [TopologicalSpace H₂'] (I₂' : ModelWithCorners ℝ E₂ H₂')
  [ChartedSpace H₁ M] [ChartedSpace H₂ M] [ChartedSpace H₁' N] [ChartedSpace H₂' N]

/-- **The stalk isomorphism of a homeomorphism commutes with a change of models.** Let `M` carry
charts on models `I₁` and `I₂` with the same interior, and `N` on models `I₁'` and `I₂'` with the
same interior, `I₁`, `I₁'` on `E₁` and `I₂`, `I₂'` on `E₂` of the same dimension. For a
homeomorphism `a : M → N` and a point `x` of the interior of `M`, the identification of the stalks
at `x` of the two orientation sheaves of `M`, followed by the stalk isomorphism of `a` for `I₂` and
`I₂'`, is the stalk isomorphism of `a` for `I₁` and `I₁'`, followed by the identification of the
stalks at `a x` of the two orientation sheaves of `N`. -/
theorem eqToHom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom_of_finrank_eq
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (hM : I₁.interior M = I₂.interior M)
    (hN : I₁'.interior N = I₂'.interior N) (a : C(M, N)) (ha : IsHomeomorph a) (x : M)
    (hx : x ∈ I₁.interior M) :
    eqToHom (congrArg (fun F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M) ↦ F.presheaf.stalk x)
        (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE hM)) ≫
      (orientationSheafStalkIsoOfIsHomeomorph k I₂ I₂' a ha x).hom =
    (orientationSheafStalkIsoOfIsHomeomorph k I₁ I₁' a ha x).hom ≫
      eqToHom (congrArg (fun F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of N) ↦
        F.presheaf.stalk (a x))
        (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁' I₂' hE hN)) := by
  have hx₂ : x ∈ I₂.interior M := hM ▸ hx
  have hax₁ : a x ∈ I₁'.interior N :=
    ha.isOpenEmbedding.isLocalHomeomorph.mapsTo_modelWithCorners_interior I₁ I₁' rfl hx
  have hax₂ : a x ∈ I₂'.interior N := hN ▸ hax₁
  have e1 :=
    orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
      k I₂ I₂' a ha ⟨x, hx₂⟩ (a x) rfl hax₂
  have e2 :=
    orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
      k I₁ I₁' a ha ⟨x, hx⟩ (a x) rfl hax₁
  have e3 := eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k I₁ I₂ hE hM
    x hx hx₂
  have e4 := eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k I₁' I₂' hE hN
    (a x) hax₁ hax₂
  rw [eqToHom_refl, Category.id_comp] at e1 e2
  -- the change of degree commutes with the map of local homology of `a`
  have e5 := eqToHom_naturality (fun n ↦ localHomologyMap (ModuleCat.of k k) a
    (S := {x}) (T := {a x}) (fun _ hy ↦ ha.injective (Set.mem_singleton_iff.1 hy)) n) hE
  rw [← cancel_mono (orientationSheafStalkIsoOfMemInterior k N I₂' ⟨a x, hax₂⟩).hom]
  simp only [Category.assoc]
  rw [e1, e4, reassoc_of% e2, reassoc_of% e3, e5]

/-- **The transport along a homeomorphism commutes with a change of models.** With the models
of `eqToHom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom_of_finrank_eq`, the pushforward along
a homeomorphism `a : M → N` of the identification of the two orientation sheaves of `M`, followed
by the transport along `a` for `I₂` and `I₂'`, is the transport for `I₁` and `I₁'` followed by the
identification of the two orientation sheaves of `N`. -/
@[reassoc]
theorem pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (hM : I₁.interior M = I₂.interior M)
    (hN : I₁'.interior N = I₂'.interior N) (a : C(M, N)) (ha : IsHomeomorph a) :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom a)).map
        (eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE hM)) ≫
      (orientationSheafPushforwardIsoOfIsHomeomorph k I₂ I₂' a ha).hom =
    (orientationSheafPushforwardIsoOfIsHomeomorph k I₁ I₁' a ha).hom ≫
      eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁' I₂' hE hN) := by
  -- an identification of equal sheaves commutes with the germs
  have hgerm : ∀ {P : Type w} [TopologicalSpace P] {F G : TopCat.Sheaf (ModuleCat.{w} k)
      (TopCat.of P)} (h : F = G) (U : Opens P) (z : P) (hz : z ∈ U),
      (eqToHom h).hom.app (Opposite.op U) ≫ G.presheaf.germ U z hz =
        F.presheaf.germ U z hz ≫ eqToHom (congrArg (fun F ↦ F.presheaf.stalk z) h) :=
    fun h U z hz ↦ (TopCat.Presheaf.stalkFunctor_map_germ _ _ _ _).symm.trans
      (by rw [TopCat.Sheaf.stalkFunctor_map_eqToHom_hom])
  refine orientationSheaf_hom_ext k N I₂' fun ⟨y, hy⟩ ↦ ?_
  obtain ⟨x, rfl⟩ := ha.surjective y
  have hx : x ∈ I₁.interior M :=
    (ha.isOpenEmbedding.isLocalHomeomorph.mem_modelWithCorners_interior_iff I₁ I₁' rfl x).1
      (hN ▸ hy)
  refine TopCat.Presheaf.stalk_hom_ext _ fun V hV ↦ ?_
  rw [TopCat.Presheaf.stalkFunctor_map_germ, TopCat.Presheaf.stalkFunctor_map_germ]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc]
  rw [hgerm]
  -- `erw`: the germs of the target appear as germs of the presheaf `obj` of the orientation sheaf,
  -- which is its `presheaf` only by unfolding
  erw [← germ_orientationSheafStalkIsoOfIsHomeomorph_hom_assoc k I₁ I₁' a ha V x hV,
    ← germ_orientationSheafStalkIsoOfIsHomeomorph_hom k I₂ I₂' a ha V x hV]
  rw [← eqToHom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom_of_finrank_eq k I₁ I₂ I₁' I₂' hE hM
    hN a ha x hx]
  -- the component of the pushforward of the identification is the identification over `a⁻¹ V`
  exact (reassoc_of% (hgerm (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE hM)
    ((Opens.map (TopCat.ofHom a)).obj V) x hV)) _

/-- `pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom` for a
homeomorphism `a : M ≃ₜ N`, with the transports `orientationSheafPushforwardIsoOfHomeomorph`. -/
@[reassoc]
theorem pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfHomeomorph_hom
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (hM : I₁.interior M = I₂.interior M)
    (hN : I₁'.interior N = I₂'.interior N) (a : M ≃ₜ N) :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) a).hom).map
        (eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE hM)) ≫
      (orientationSheafPushforwardIsoOfHomeomorph k I₂ I₂' a).hom =
    (orientationSheafPushforwardIsoOfHomeomorph k I₁ I₁' a).hom ≫
      eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁' I₂' hE hN) := by
  -- move the identification of the pushforwards along `(TopCat.isoOfHomeo a).hom` and
  -- `TopCat.ofHom a.toContinuousMap` to the front on both sides
  rw [orientationSheafPushforwardIsoOfHomeomorph_hom_eq_pushforwardEq_hom_app_comp,
    orientationSheafPushforwardIsoOfHomeomorph_hom_eq_pushforwardEq_hom_app_comp,
    NatTrans.naturality_assoc, Category.assoc]
  exact whisker_eq _
    (pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom k I₁ I₂ I₁'
      I₂' hE hM hN _ _)

end ChangeOfModels

section Composition

variable {P : Type w} [TopologicalSpace P] [T2Space P]
  {E₃ : Type w} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃] (I₃ : ModelWithCorners ℝ E₃ H₃)
  [ChartedSpace H₁ M] [ChartedSpace H₂ N] [ChartedSpace H₃ P]

/-- **The transport across models respects composition.** For homeomorphisms `f : M ≃ₜ N` and
`g : N ≃ₜ P`, with `M`, `N`, `P` charted on `E₁`, `E₂`, `E₃` of the same finite dimension, the
transport `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` along `f.trans g` is the
pushforward along `g` of the transport along `f`, followed by the transport along `g`. -/
theorem orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom_trans
    (hE₁₂ : finrank ℝ E₁ = finrank ℝ E₂) (hE₂₃ : finrank ℝ E₂ = finrank ℝ E₃)
    (f : M ≃ₜ N) (g : N ≃ₜ P) :
    (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₃ (hE₁₂.trans hE₂₃)
        (f.trans g)).hom =
      (TopCat.Sheaf.pushforward _
          (TopCat.isoOfHomeo (X := TopCat.of N) (Y := TopCat.of P) g).hom).map
          (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE₁₂ f).hom ≫
        (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₂ I₃ hE₂₃ g).hom := by
  -- the charts of `N` pulled back to `M` along `f`, those of `P` pulled back to `M` along
  -- `f.trans g`, and those of `P` pulled back to `N` along `g`
  let _ : ChartedSpace H₂ M := f.symm.chartedSpace
  let _ : ChartedSpace H₃ M := (f.trans g).symm.chartedSpace
  let _ : ChartedSpace H₃ N := g.symm.chartedSpace
  have hf' := f.modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE₁₂
  have hgf' := (f.trans g).modelWithCornersInterior_eq_symm_chartedSpace I₁ I₃ (hE₁₂.trans hE₂₃)
  have hg' := g.modelWithCornersInterior_eq_symm_chartedSpace I₂ I₃ hE₂₃
  -- the transport along `f` commutes with the change from the charts pulled back from `N` to
  -- those pulled back from `P`
  have key := congrArg (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
      (TopCat.isoOfHomeo (X := TopCat.of N) (Y := TopCat.of P) g).hom).map
    (pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfHomeomorph_hom k
      I₂ I₃ I₂ I₃ hE₂₃ (hf'.symm.trans hgf') hg' f)
  rw [Functor.map_comp, Functor.map_comp] at key
  simp only [orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_def, Iso.trans_hom,
    Functor.mapIso_hom, eqToIso.hom, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% key, ← Functor.map_comp_assoc]
  simp only [eqToHom_map, eqToHom_trans]
  -- `exact`: no lemma can replace this step, since the statement itself compares morphisms out of
  -- the pushforward along `(TopCat.isoOfHomeo (f.trans g)).hom` and out of the pushforward along
  -- `(TopCat.isoOfHomeo f).hom` followed by the one along `(TopCat.isoOfHomeo g).hom`, which are
  -- the same sheaf only by unfolding; so the two `eqToHom`s agree only up to that. The form that
  -- names the identification, `TopCat.Sheaf.pushforwardCompIsoOfEq`, is
  -- `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom_of_comp_eq` below
  exact congrArg (eqToHom _ ≫ ·)
    (orientationSheafPushforwardIsoOfHomeomorph_hom_trans k I₃ I₃ I₃ f g)

/-- `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom_trans`
composed on the right with a morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom_trans_assoc
    (hE₁₂ : finrank ℝ E₁ = finrank ℝ E₂) (hE₂₃ : finrank ℝ E₂ = finrank ℝ E₃)
    (f : M ≃ₜ N) (g : N ≃ₜ P)
    {Z : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of P)} (h : orientationSheaf k P I₃ ⟶ Z) :
    (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₃ (hE₁₂.trans hE₂₃)
        (f.trans g)).hom ≫ h =
      (TopCat.Sheaf.pushforward _
          (TopCat.isoOfHomeo (X := TopCat.of N) (Y := TopCat.of P) g).hom).map
          (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE₁₂ f).hom ≫
        (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₂ I₃ hE₂₃ g).hom ≫ h :=
  ((reassoc_of% orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom_trans
    k I₁ I₂ I₃ hE₁₂ hE₂₃ f g) h).trans
    (Category.assoc _ _ _)

/-- **The transport across models respects composition**, for homeomorphisms `f : M ≃ₜ N`,
`g : N ≃ₜ P` and `φ : M ≃ₜ P` with `f ≫ g = φ` in `TopCat`: the transport
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` along `φ` is the identification
`TopCat.Sheaf.pushforwardCompIsoOfEq` of the pushforward along `φ` with the pushforward along `f`
followed by the one along `g`, then the pushforward along `g` of the transport along `f`, and the
transport along `g`. This is `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom_trans` for
a homeomorphism `φ` that is `f.trans g` only up to an equation. -/
@[reassoc]
theorem orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom_of_comp_eq
    (hE₁₂ : finrank ℝ E₁ = finrank ℝ E₂) (hE₂₃ : finrank ℝ E₂ = finrank ℝ E₃) (f : M ≃ₜ N)
    (g : N ≃ₜ P) (φ : M ≃ₜ P)
    (h : (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) f).hom ≫
        (TopCat.isoOfHomeo (X := TopCat.of N) (Y := TopCat.of P) g).hom =
      (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of P) φ).hom) :
    (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₃ (hE₁₂.trans hE₂₃) φ).hom =
      (TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k) h).inv.app
          (orientationSheaf k M I₁) ≫
        (TopCat.Sheaf.pushforward _
            (TopCat.isoOfHomeo (X := TopCat.of N) (Y := TopCat.of P) g).hom).map
          (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE₁₂ f).hom ≫
        (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₂ I₃ hE₂₃ g).hom := by
  obtain rfl : f.trans g = φ := Homeomorph.ext fun x ↦ ConcreteCategory.congr_hom h x
  refine (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom_trans k I₁ I₂ I₃ hE₁₂ hE₂₃ f
    g).trans ?_
  rw [TopCat.Sheaf.pushforwardCompIsoOfEq_inv_app]
  -- `exact`: the `eqToHom` is between the pushforward along `f.trans g` and the iterated
  -- pushforward, which agree by unfolding, so it is the identity only up to that unfolding
  exact (Category.id_comp _).symm

end Composition

section SameVectorSpace

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E H')
  [ChartedSpace H M] [ChartedSpace H' N]

/-- When `M` and `N` are charted on models `I` and `I'` with the same vector space `E`, the
transport across models `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` along a
homeomorphism `φ : M ≃ₜ N` is the transport `orientationSheafPushforwardIsoOfHomeomorph`. -/
theorem
orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_eq_orientationSheafPushforwardIsoOfHomeomorph
    (hE : finrank ℝ E = finrank ℝ E) (φ : M ≃ₜ N) :
    orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I I' hE φ =
      orientationSheafPushforwardIsoOfHomeomorph k I I' φ := by
  let _ : ChartedSpace H' M := φ.symm.chartedSpace
  have key := pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfHomeomorph_hom k
    I I' I' I' hE (φ.modelWithCornersInterior_eq_symm_chartedSpace I I' hE) rfl φ
  rw [eqToHom_refl, Category.comp_id] at key
  ext1
  rw [orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_def, Iso.trans_hom, Functor.mapIso_hom,
    eqToIso.hom]
  exact key

end SameVectorSpace

end SymplecticGeometry
