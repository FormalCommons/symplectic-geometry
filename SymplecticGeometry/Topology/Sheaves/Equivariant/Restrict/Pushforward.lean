/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import SymplecticGeometry.Topology.Sheaves.BaseChange.OpenInclusion
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Pushforward
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Restrict.Basic
public import SymplecticGeometry.Topology.Sheaves.Restrict.Basic
import SymplecticGeometry.CategoryTheory.ConcreteCategory.EqToHom
import TauCeti.CategoryTheory.ConcreteCategory.Basic

/-!
# Restricting the pushforward of an equivariant sheaf to the preimage of an open set

Let a group `G` act on spaces `Y₁` and `Y` through `σ` and `ρ`, let `j : Y₁ ⟶ Y` be a map with
`j ∘ σ g = ρ g ∘ j`, let `p : Y ⟶ X` be a map with `p ∘ ρ g = p`, and let `F` be a
`G`-equivariant sheaf of modules on `Y₁`. For an open `U` of `X`, put `W = p⁻¹ U`, an open of `Y`
that the action maps into itself, and let `j_W : j⁻¹ W ⟶ W` be the restriction of `j`.

The restriction to `W` of `j_* F` and the pushforward along `j_W` of the restriction of `F` to
`j⁻¹ W` are identified by the base change morphism of the square of the inclusions of `W` and
`j⁻¹ W` (`TopCat.Sheaf.pullbackPushforwardBaseChange`), which is an isomorphism since `W` is open
(`IsOpen.isIso_pullbackPushforwardBaseChange_app_ofHom_subtypeVal_comp`) and equivariant
(`EquivariantStructure.IsHom.restrict_pushforward_pullbackPushforwardBaseChange_app`). It thus
induces an isomorphism of the sheaves of invariant sections of the pushforwards of both along the
restriction `W ⟶ U` of `p` (`invariantPushforwardRestrictPushforwardIso`). On sections it is the
base change morphism
(`coe_invariantPushforwardObjEquiv_invariantPushforwardRestrictPushforwardIso_hom_app_apply`).
A section of the restriction of `j_* F` of the form that
`coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply` produces,
the unit of the inclusion of `W` applied to a section `t` of `j_* F` and restricted, is sent to
the unit of the inclusion of `j⁻¹ W` applied to `t`, read as a section of `F`, and restricted
(`coe_invariantPushforwardObjEquiv_invariantPushforwardRestrictPushforwardIso_hom_app_eq`).

For a further invariant map `p₁ : Y₁ ⟶ X₁` and a map `i : X₁ ⟶ X` with `p₁ ≫ i = j ≫ p`, the
identification `invariantPushforwardPushforwardIsoOfComm` of `i_* (p₁_* F)^G` with `(p_* j_* F)^G`
restricts to `U` (`sheafRestrict_map_invariantPushforwardPushforwardIsoOfComm_hom_comp`). Put
`S = p₁⁻¹ (i⁻¹ U)`, which `j` maps into `W`
(`TopologicalSpace.Opens.mapsTo_map_obj_map_obj_of_comp_eq`); the square restricts to one over `U`
(`TopologicalSpace.Opens.ofHomRestrictPreimage_comp_ofHomRestrictPreimage_of_comp_eq`). Read
through `sheafRestrictInvariantPushforwardIso` on both sides, the restriction of the
identification for the square, followed by the base change morphism of the square of `j`, its
restriction `S ⟶ W` and the inclusions, is the identification for the restricted square. The set
`S` and the set `j⁻¹ W` of `invariantPushforwardRestrictPushforwardIso` are equal but not by
definition, which is why the statement uses the base change morphism of the square for `S` and not
that isomorphism. As in `sheafRestrict_map_toInvariantPushforwardPullbackComp_comp`, both sides
are compared on sections, where they send an invariant section of `F` to its image under the unit
of the inclusion of `S`, restricted.

The construction follows `invariantPushforwardRestrictPullbackIso`, its counterpart for a
pullback, in `SymplecticGeometry/Topology/Sheaves/Equivariant/Restrict/Pullback.lean`.

## References

* [R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3][Hartshorne1977]
* [The Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace TopologicalSpace.Opens

/-- For a commutative square `p₁ ≫ i = j ≫ p` of continuous maps and an open `U` of `X`, the map `j`
sends `p₁⁻¹ (i⁻¹ U)` into `p⁻¹ U`. -/
theorem mapsTo_map_obj_map_obj_of_comp_eq {Y₁ Y X₁ X : TopCat.{u}} {j : Y₁ ⟶ Y} {p : Y ⟶ X}
    {p₁ : Y₁ ⟶ X₁} {i : X₁ ⟶ X} (h : p₁ ≫ i = j ≫ p) (U : Opens X) :
    Set.MapsTo j ((Opens.map p₁).obj ((Opens.map i).obj U)) ((Opens.map p).obj U) := fun y hy ↦ by
  have hy' : i (p₁ y) = p (j y) := ConcreteCategory.congr_hom h y
  simpa [← hy'] using hy

/-- For a commutative square `p₁ ≫ i = j ≫ p` of continuous maps and an open `U` of `X`, the
restrictions `p₁⁻¹ (i⁻¹ U) ⟶ i⁻¹ U` of `p₁`, `i⁻¹ U ⟶ U` of `i`, `p₁⁻¹ (i⁻¹ U) ⟶ p⁻¹ U` of `j`
and `p⁻¹ U ⟶ U` of `p` form a commutative square. -/
theorem ofHomRestrictPreimage_comp_ofHomRestrictPreimage_of_comp_eq {Y₁ Y X₁ X : TopCat.{u}}
    {j : Y₁ ⟶ Y} {p : Y ⟶ X} {p₁ : Y₁ ⟶ X₁} {i : X₁ ⟶ X} (h : p₁ ≫ i = j ≫ p) (U : Opens X) :
    ((Opens.map i).obj U).ofHomRestrictPreimage p₁ ≫ U.ofHomRestrictPreimage i =
      ofHom ⟨(mapsTo_map_obj_map_obj_of_comp_eq h U).restrict,
        j.hom.continuous.restrict (mapsTo_map_obj_map_obj_of_comp_eq h U)⟩ ≫
        U.ofHomRestrictPreimage p := by
  ext y
  exact ConcreteCategory.congr_hom h y.val

end TopologicalSpace.Opens

namespace SymplecticGeometry

namespace EquivariantStructure

variable {G : Type*} [Group G] {Y₁ Y X : TopCat.{u}} {σ : G →* (Y₁ ≃ₜ Y₁)} {ρ : G →* (Y ≃ₜ Y)}
  {j : Y₁ ⟶ Y} (hj : ∀ g y, j (σ g y) = ρ g (j y)) {p : Y ⟶ X} (hp : ∀ g y, p (ρ g y) = p y)
  (U : Opens X)

variable {k : Type u} [Ring k] {F : Y₁.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure σ F)

/-- The isomorphism of the sheaves of invariant sections on an open `U` of `X` induced by the
equivariant base change isomorphism of the open inclusion of `W = p⁻¹ U`: from the invariant
pushforward along the restriction `W ⟶ U` of `p` of the restriction to `W` of `j_* F`, to that of
the pushforward along the restriction `j⁻¹ W ⟶ W` of `j` of the restriction of `F` to `j⁻¹ W`. -/
noncomputable def invariantPushforwardRestrictPushforwardIso :
    ((e.pushforward j hj).restrict _ (mapsTo_map_obj_of_apply_eq p hp U)).invariantPushforward
        (U.ofHomRestrictPreimage p) (restrictPreimage_restrictAction_apply p hp U) ≅
      ((e.restrict (j ⁻¹' ((Opens.map p).obj U : Set Y)) fun g ↦
          Function.Semiconj.mapsTo_preimage (hj g)
            (mapsTo_map_obj_of_apply_eq p hp U g)).pushforward
          (ofHom (j.hom.restrictPreimage ((Opens.map p).obj U : Set Y)))
          (restrictPreimage_restrictAction_comp_apply (π := MonoidHom.id G) hj _
            (mapsTo_map_obj_of_apply_eq p hp U))).invariantPushforward
        (U.ofHomRestrictPreimage p) (restrictPreimage_restrictAction_apply p hp U) :=
  invariantPushforwardMapIso _ _
    ((IsOpen.pullbackPushforwardBaseChangeIso _ j ((Opens.map p).obj U).isOpen).app F)
    (by
      rw [Iso.app_hom, IsOpen.pullbackPushforwardBaseChangeIso_hom]
      exact IsHom.restrict_pushforward_pullbackPushforwardBaseChange_app e j hj _
        (mapsTo_map_obj_of_apply_eq p hp U))

/-- The forward map of `invariantPushforwardRestrictPushforwardIso` is the map of invariant
pushforwards induced by the equivariant base change morphism
`IsHom.restrict_pushforward_pullbackPushforwardBaseChange_app`. -/
theorem invariantPushforwardRestrictPushforwardIso_hom :
    (invariantPushforwardRestrictPushforwardIso hj hp U e).hom =
      invariantPushforwardMap _ _ _
        (IsHom.restrict_pushforward_pullbackPushforwardBaseChange_app e j hj _
          (mapsTo_map_obj_of_apply_eq p hp U)) := by
  rw [invariantPushforwardRestrictPushforwardIso]
  refine (invariantPushforwardMapIso_hom _ _ _ _).trans ?_
  congr 1
  rw [Iso.app_hom, IsOpen.pullbackPushforwardBaseChangeIso_hom]

/-- On sections over an open `V` of `U`, read through `invariantPushforwardObjEquiv` on both
sides, `invariantPushforwardRestrictPushforwardIso` is the base change morphism from the
restriction of `j_* F` to `W = p⁻¹ U` to the pushforward along `j⁻¹ W ⟶ W` of the restriction of
`F` to `j⁻¹ W`, over the preimage of `V` in `W`. -/
theorem coe_invariantPushforwardObjEquiv_invariantPushforwardRestrictPushforwardIso_hom_app_apply
    (V : Opens U)
    (s : (((e.pushforward j hj).restrict _ (mapsTo_map_obj_of_apply_eq p hp U)).invariantPushforward
        (U.ofHomRestrictPreimage p) (restrictPreimage_restrictAction_apply p hp U)).obj.obj
          (op V)) :
    ((((e.restrict (j ⁻¹' ((Opens.map p).obj U : Set Y)) fun g ↦
          Function.Semiconj.mapsTo_preimage (hj g)
            (mapsTo_map_obj_of_apply_eq p hp U g)).pushforward
          (ofHom (j.hom.restrictPreimage ((Opens.map p).obj U : Set Y)))
          (restrictPreimage_restrictAction_comp_apply (π := MonoidHom.id G) hj _
            (mapsTo_map_obj_of_apply_eq p hp U))).invariantPushforwardObjEquiv
        (U.ofHomRestrictPreimage p) (restrictPreimage_restrictAction_apply p hp U) V)
        ((invariantPushforwardRestrictPushforwardIso hj hp U e).hom.hom.app (op V) s)).val =
      ((Sheaf.pullbackPushforwardBaseChange _
          (ofHom_subtypeVal_comp j (Set.mapsTo_preimage j ((Opens.map p).obj U : Set Y)))).app
          F).hom.app (op ((Opens.map (U.ofHomRestrictPreimage p)).obj V))
        ((((e.pushforward j hj).restrict _
          (mapsTo_map_obj_of_apply_eq p hp U)).invariantPushforwardObjEquiv
          (U.ofHomRestrictPreimage p) (restrictPreimage_restrictAction_apply p hp U) V s).val) := by
  rw [invariantPushforwardRestrictPushforwardIso_hom]
  exact coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply
    (U.ofHomRestrictPreimage p) _
    (IsHom.restrict_pushforward_pullbackPushforwardBaseChange_app e j hj _
      (mapsTo_map_obj_of_apply_eq p hp U)) V _

/-- On sections over an open `V` of `U`, read through `invariantPushforwardObjEquiv` on both
sides: let `W'` be the preimage under `p` of the image of `V` in `X`, and let `s` be an invariant
section whose underlying section of the restriction of `j_* F` to `W = p⁻¹ U` is a section `t` of
`j_* F` over `W'`, taken by the unit of the inclusion `W ⟶ Y` over `W'` and restricted to the
preimage of `V` in `W` (the form of
`coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply`). Then
`invariantPushforwardRestrictPushforwardIso` sends `s` to the section `t` of `F` over `j⁻¹ W'`,
taken by the unit of the inclusion `j⁻¹ W ⟶ Y₁` over `j⁻¹ W'`, restricted to the preimage of `V`
in `j⁻¹ W` and read as a section of the pushforward along `j⁻¹ W ⟶ W`. -/
theorem coe_invariantPushforwardObjEquiv_invariantPushforwardRestrictPushforwardIso_hom_app_eq
    (V : Opens U)
    (s : (((e.pushforward j hj).restrict _ (mapsTo_map_obj_of_apply_eq p hp U)).invariantPushforward
        (U.ofHomRestrictPreimage p) (restrictPreimage_restrictAction_apply p hp U)).obj.obj
          (op V))
    (t : ((Sheaf.pushforward _ j).obj F).obj.obj
      (op ((Opens.map p).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V))))
    (hs : (((e.pushforward j hj).restrict _
        (mapsTo_map_obj_of_apply_eq p hp U)).invariantPushforwardObjEquiv
          (U.ofHomRestrictPreimage p) (restrictPreimage_restrictAction_apply p hp U) V s).val =
      ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal ((Opens.map p).obj U : Set Y)))).obj
          ((Sheaf.pushforward _ j).obj F)).presheaf.map
          (homOfLE (Opens.map_restrictPreimage_obj_le p U V)).op
        ((Sheaf.pullbackPushforwardUnit _ ((Sheaf.pushforward _ j).obj F)).app
          (op ((Opens.map p).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V))) t)) :
    ((((e.restrict (j ⁻¹' ((Opens.map p).obj U : Set Y)) fun g ↦
          Function.Semiconj.mapsTo_preimage (hj g)
            (mapsTo_map_obj_of_apply_eq p hp U g)).pushforward
          (ofHom (j.hom.restrictPreimage ((Opens.map p).obj U : Set Y)))
          (restrictPreimage_restrictAction_comp_apply (π := MonoidHom.id G) hj _
            (mapsTo_map_obj_of_apply_eq p hp U))).invariantPushforwardObjEquiv
        (U.ofHomRestrictPreimage p) (restrictPreimage_restrictAction_apply p hp U) V)
        ((invariantPushforwardRestrictPushforwardIso hj hp U e).hom.hom.app (op V) s)).val =
      (Sheaf.pushforwardObjObjIso (ofHom (j.hom.restrictPreimage ((Opens.map p).obj U : Set Y)))
          ((Sheaf.pullback _
            (ofHom (ContinuousMap.subtypeVal (j ⁻¹' ((Opens.map p).obj U : Set Y))))).obj F)
          ((Opens.map (U.ofHomRestrictPreimage p)).obj V)).inv
        (((Sheaf.pullback _
            (ofHom (ContinuousMap.subtypeVal (j ⁻¹' ((Opens.map p).obj U : Set Y))))).obj
            F).presheaf.map
          (homOfLE fun x hx ↦ Opens.map_restrictPreimage_obj_le p U V hx).op
          ((Sheaf.pullbackPushforwardUnit _ F).app
            (op ((Opens.map j).obj
              ((Opens.map p).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V))))
            ((Sheaf.pushforwardObjObjIso j F
              ((Opens.map p).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V))).hom
              t))) := by
  -- the base change lemma of `BaseChange/Basic.lean`, with the last identification moved to the
  -- right side and applied to `t`
  have H :=
    Sheaf.pullbackPushforwardUnit_app_comp_map_comp_pullbackPushforwardBaseChange_app_hom_app
      (ModuleCat.{u} k)
      (ofHom_subtypeVal_comp j (Set.mapsTo_preimage j ((Opens.map p).obj U : Set Y))) F
      (homOfLE (Opens.map_restrictPreimage_obj_le p U V))
      (homOfLE fun x hx ↦ Opens.map_restrictPreimage_obj_le p U V hx)
  simp only [← Category.assoc] at H
  rw [← Iso.eq_comp_inv] at H
  have h := ConcreteCategory.congr_hom H t
  simp only [ConcreteCategory.comp_apply] at h
  rw [coe_invariantPushforwardObjEquiv_invariantPushforwardRestrictPushforwardIso_hom_app_apply,
    hs]
  exact h

section Square

variable {X₁ : TopCat.{u}} {p₁ : Y₁ ⟶ X₁} (hp₁ : ∀ g y, p₁ (σ g y) = p₁ y) {i : X₁ ⟶ X}
  (h : p₁ ≫ i = j ≫ p)

/-- An invariant section of `F` over `p₁⁻¹ O'` that is heterogeneously equal to one over `p₁⁻¹ O`,
for `O = O'`, is the latter transported along the equality. -/
private theorem coe_invariantPushforwardObjEquiv_eq_eqToHom_of_heq {O O' : Opens X₁}
    (hO : O = O') (x : (e.invariantPushforward p₁ hp₁).obj.obj (op O))
    (x' : (e.invariantPushforward p₁ hp₁).obj.obj (op O')) (hx : x ≍ x') :
    (e.invariantPushforwardObjEquiv p₁ hp₁ O' x' : F.obj.obj (op ((Opens.map p₁).obj O'))) =
      eqToHom (congrArg (fun O ↦ F.obj.obj (op ((Opens.map p₁).obj O))) hO)
        (e.invariantPushforwardObjEquiv p₁ hp₁ O x : F.obj.obj (op ((Opens.map p₁).obj O))) := by
  subst hO
  cases eq_of_heq hx
  rw [eqToHom_apply_self]

/-- For a subset `S` of `Y₁` with inclusion `ι`, and equal opens `P = P₁` and `P = P₂` of `Y₁`: a
section `c` of `F` over `P`, transported to `P₁`, taken by the unit of `ι^* ⊣ ι_*` and restricted
to an open `Q` of `S`, is the same for `P₂` and an open `Q'` of `S` equal to `Q`, up to the
transport along `Q' = Q`. -/
private theorem pullback_map_pullbackPushforwardUnit_app_eqToHom_apply (S : Set Y₁)
    {P P₁ P₂ : Opens Y₁} (h₁ : P = P₁) (h₂ : P = P₂) {Q Q' : Opens (TopCat.of S)} (hQ : Q' = Q)
    (c : F.obj.obj (op P)) (α : Q ⟶ (Opens.map (ofHom (ContinuousMap.subtypeVal S))).obj P₁)
    (γ : Q' ⟶ (Opens.map (ofHom (ContinuousMap.subtypeVal S))).obj P₂) :
    ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal S))).obj F).presheaf.map α.op
        ((Sheaf.pullbackPushforwardUnit _ F).app (op P₁)
          (eqToHom (congrArg (fun P ↦ F.obj.obj (op P)) h₁) c)) =
      eqToHom (congrArg (fun Q ↦ ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal S))).obj
          F).obj.obj (op Q)) hQ)
        (((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal S))).obj F).presheaf.map γ.op
          ((Sheaf.pullbackPushforwardUnit _ F).app (op P₂)
            (eqToHom (congrArg (fun P ↦ F.obj.obj (op P)) h₂) c))) := by
  subst h₁ h₂ hQ
  simp only [eqToHom_apply_self]
  rw [Subsingleton.elim α γ]

/-- **Restricting `invariantPushforwardPushforwardIsoOfComm` to an open `U` of `X`.** Let
`p₁ ≫ i = j ≫ p` be a square with `p₁ : Y₁ ⟶ X₁` and `p : Y ⟶ X` invariant, and let
`S = p₁⁻¹ (i⁻¹ U)` and `W = p⁻¹ U`, so that `j` restricts to `j_S : S ⟶ W` and the square
restricts to the square `p₁_S ≫ i_U = j_S ≫ p_W` over `U`, of the restrictions
`p₁_S : S ⟶ i⁻¹ U`, `i_U : i⁻¹ U ⟶ U` and `p_W : W ⟶ U`
(`TopologicalSpace.Opens.ofHomRestrictPreimage_comp_ofHomRestrictPreimage_of_comp_eq`). Then the
two ways from the restriction to `U` of `i_* (p₁_* F)^G` to `((p_W)_* (j_S)_* (F|_S))^G` agree:

* the restriction to `U` of `invariantPushforwardPushforwardIsoOfComm`, followed by
  `sheafRestrictInvariantPushforwardIso` for `p` and `j_* F`, and by the map of invariant
  pushforwards induced by the equivariant base change morphism `(j_* F)|_W ⟶ (j_S)_* (F|_S)` of
  the square of `j`, `j_S` and the inclusions;
* `TopologicalSpace.Opens.pushforwardCompSheafRestrictIsoRestrictPreimage` for `i`, followed by
  the pushforward along `i_U` of `sheafRestrictInvariantPushforwardIso` for `p₁` and `i⁻¹ U`, and
  by `invariantPushforwardPushforwardIsoOfComm` for the restricted square. -/
theorem sheafRestrict_map_invariantPushforwardPushforwardIsoOfComm_hom_comp :
    U.sheafRestrict.map (e.invariantPushforwardPushforwardIsoOfComm j p p₁ i hj hp₁ hp h).hom ≫
        ((e.pushforward j hj).sheafRestrictInvariantPushforwardIso p hp U).hom ≫
        invariantPushforwardMap (U.ofHomRestrictPreimage p)
          (restrictPreimage_restrictAction_apply p hp U)
          ((Sheaf.pullbackPushforwardBaseChange _
            (ofHom_subtypeVal_comp j (Opens.mapsTo_map_obj_map_obj_of_comp_eq h U))).app F)
          (by
            rw [restrict_def, restrict_def]
            exact IsHom.pullbackPushforwardBaseChange_app e _ _ _ _ _) =
      (Opens.pushforwardCompSheafRestrictIsoRestrictPreimage i U _).hom.app
          (e.invariantPushforward p₁ hp₁) ≫
        (Sheaf.pushforward _ (U.ofHomRestrictPreimage i)).map
          (e.sheafRestrictInvariantPushforwardIso p₁ hp₁ ((Opens.map i).obj U)).hom ≫
        ((e.restrict _ (mapsTo_map_obj_of_apply_eq p₁ hp₁
          ((Opens.map i).obj U))).invariantPushforwardPushforwardIsoOfComm
          (ofHom ⟨(Opens.mapsTo_map_obj_map_obj_of_comp_eq h U).restrict,
            j.hom.continuous.restrict (Opens.mapsTo_map_obj_map_obj_of_comp_eq h U)⟩)
          (U.ofHomRestrictPreimage p) (((Opens.map i).obj U).ofHomRestrictPreimage p₁)
          (U.ofHomRestrictPreimage i)
          (restrictAction_comp_apply_of_comm (π := MonoidHom.id G) hj _
            (mapsTo_map_obj_of_apply_eq p hp U)
            (ofHom_subtypeVal_comp j (Opens.mapsTo_map_obj_map_obj_of_comp_eq h U)))
          (restrictPreimage_restrictAction_apply p₁ hp₁ _)
          (restrictPreimage_restrictAction_apply p hp U)
          (Opens.ofHomRestrictPreimage_comp_ofHomRestrictPreimage_of_comp_eq h U)).hom := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun ⟨V⟩ ↦ ConcreteCategory.ext_apply fun s ↦ ?_))
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  -- the middle objects of the composites agree only up to unfolding, so `rw` cannot split them
  refine (ConcreteCategory.comp_apply _ _ s).trans
    (Eq.trans ?_ (ConcreteCategory.comp_apply _ _ s).symm)
  refine (ConcreteCategory.comp_apply _ _ _).trans
    (Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _).symm)
  -- compare the two sections of `F|_S` over the preimage of `V` in `S`
  apply (((e.restrict _ (mapsTo_map_obj_of_apply_eq p₁ hp₁ ((Opens.map i).obj U))).pushforward
    (ofHom ⟨(Opens.mapsTo_map_obj_map_obj_of_comp_eq h U).restrict,
      j.hom.continuous.restrict (Opens.mapsTo_map_obj_map_obj_of_comp_eq h U)⟩)
    (restrictAction_comp_apply_of_comm (π := MonoidHom.id G) hj _
      (mapsTo_map_obj_of_apply_eq p hp U)
      (ofHom_subtypeVal_comp j
        (Opens.mapsTo_map_obj_map_obj_of_comp_eq h U)))).invariantPushforwardObjEquiv
    (U.ofHomRestrictPreimage p) (restrictPreimage_restrictAction_apply p hp U) V).injective
  refine Subtype.ext ?_
  apply (ConcreteCategory.bijective_of_isIso (Sheaf.pushforwardObjObjIso
    (ofHom ⟨(Opens.mapsTo_map_obj_map_obj_of_comp_eq h U).restrict,
      j.hom.continuous.restrict (Opens.mapsTo_map_obj_map_obj_of_comp_eq h U)⟩) _
    ((Opens.map (U.ofHomRestrictPreimage p)).obj V)).hom).1
  -- the left side: the section lemmas of the three factors, and the base change morphism on the
  -- images of sections under the unit
  rw [coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply,
    coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply,
    Opens.eqToHom_sheafRestrict_obj_obj_obj'_sheafRestrict_map_hom_app_apply]
  have H := fun t ↦ ConcreteCategory.congr_hom
    (Sheaf.pullbackPushforwardUnit_app_comp_map_comp_pullbackPushforwardBaseChange_app_hom_app
      (ModuleCat.{u} k) (ofHom_subtypeVal_comp j (Opens.mapsTo_map_obj_map_obj_of_comp_eq h U)) F
      (homOfLE (Opens.map_restrictPreimage_obj_le p U V))
      (homOfLE fun x hx ↦ ⟨_, hx, rfl⟩)) t
  simp only [ConcreteCategory.comp_apply] at H
  rw [H, ← Iso.hom_inv_id_apply (Sheaf.pushforwardObjObjIso i (e.invariantPushforward p₁ hp₁)
      (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V))
      (eqToHom (U.sheafRestrict_obj_obj_obj' ((Sheaf.pushforward _ i).obj
        (e.invariantPushforward p₁ hp₁)) V) s),
    coe_invariantPushforwardObjEquiv_invariantPushforwardPushforwardIsoOfComm_hom_app_apply]
  -- the right side: the section lemmas of the three factors
  rw [← Iso.hom_inv_id_apply (Sheaf.pushforwardObjObjIso (U.ofHomRestrictPreimage i)
      (((Opens.map i).obj U).sheafRestrict.obj (e.invariantPushforward p₁ hp₁)) V)
      (((Opens.pushforwardCompSheafRestrictIsoRestrictPreimage i U _).hom.app
        (e.invariantPushforward p₁ hp₁)).hom.app (op V) s),
    ← ConcreteCategory.comp_apply _ (((Sheaf.pushforward _ (U.ofHomRestrictPreimage i)).map
          (e.sheafRestrictInvariantPushforwardIso p₁ hp₁ ((Opens.map i).obj U)).hom).hom.app
          (op V)),
    Sheaf.pushforwardObjObjIso_inv_comp_pushforward_map_hom_app, ConcreteCategory.comp_apply,
    coe_invariantPushforwardObjEquiv_invariantPushforwardPushforwardIsoOfComm_hom_app_apply,
    coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply,
    Opens.pushforwardCompSheafRestrictIsoRestrictPreimage_hom_app_hom_app', eqToHom_op,
    eqToHom_map, Sheaf.pushforwardObjObjIso_hom_eq_eqToHom,
    Sheaf.pushforwardObjObjIso_hom_eq_eqToHom]
  simp only [eqToHom_map, eqToHom_eqToHom_apply]
  -- on both sides, an invariant section of `F` over `p₁⁻¹ (i⁻¹ V)`, transported along equalities
  -- of opens, is taken by the unit of the inclusion of `S` and restricted
  rw [coe_invariantPushforwardObjEquiv_eq_eqToHom_of_heq e hp₁
    (O := (Opens.map i).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V))
    (Opens.functor_obj_map_restrictPreimage_obj i U V).symm]
  · refine pullback_map_pullbackPushforwardUnit_app_eqToHom_apply _ ?_ ?_ ?_ _ _ _
    · rw [← Opens.map_comp_obj, ← Opens.map_comp_obj, h]
    · exact congrArg (Opens.map p₁).obj (Opens.functor_obj_map_restrictPreimage_obj i U V).symm
    · ext x
      exact Iff.of_eq (congrArg (· ∈ V) (ConcreteCategory.congr_hom
        (Opens.ofHomRestrictPreimage_comp_ofHomRestrictPreimage_of_comp_eq h U) x))
  · exact (TauCeti.eqToHom_apply_heq _ _).trans ((TauCeti.eqToHom_apply_heq _ _).trans
      (TauCeti.eqToHom_apply_heq _ _)).symm

end Square

end EquivariantStructure

end SymplecticGeometry

end
