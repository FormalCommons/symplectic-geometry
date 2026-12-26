/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Boundary
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom
import SymplecticGeometry.Topology.Sheaves.Compose

/-!
# The boundary map carried to the boundary of a slice, on stalks

Let `ν : T → F` be a normal coordinate of a slice `C ⊆ T`, with `T` and `C` charted on half-space
models, and let the restriction of `ν` to `∂T` be a normal coordinate of the slice
`S = {x : ∂T | ↑x ∈ C}` of `∂T`, as in `Slice/Boundary.lean`. Write `φ : S ≃ₜ ∂C` for
`SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph`, `i : C → T` and `j_C : ∂C → C`
for the inclusions and `Λ = k ⊗ o_F`.

The main result,
`IsNormalCoordinate.stalkPushforwardIso_hom_stalkFunctor_map_boundarySliceOrientationSheafMap`,
reads `SymplecticGeometry.IsNormalCoordinate.boundarySliceOrientationSheafMap` on the stalks at
the points `φ x` of `∂C`, `x : S`, after the identification `TopCat.Presheaf.stalkPushforwardIso`
of the stalk of `(j_C)_* (orientationSheaf k ∂C _)` at `φ x` with the stalk of the orientation
sheaf of `∂C`. Every point of `∂C` is such a point `φ x`. A germ `s` of
`Hom(Λ, i^* (orientationSheaf k T _))` at `φ x` is read as a linear map from `Λ` to the stalk of
the orientation sheaf of `T` at `φ x`, through `TopCat.Presheaf.stalkCompIso` and the inverse of
`TopCat.Sheaf.stalkPullbackIso`, and then, through the identification of the stalks at the equal
points `φ x` and `x` of `T`, to the stalk of the orientation sheaf of `∂T` at `x` by the stalk
isomorphism `SymplecticGeometry.orientationSheafStalkIso` of the boundary map of `T`. The image of
`s` is the image under the stalk isomorphism of `φ` at `x` of the element that
`Module.Invertible.linearMapEquivOfEquivTensor` attaches to that linear map through the normal
factor `SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv` of the boundary slice
at `x`.

The proof composes the steps on stalks as `Slice/Transport.lean` does for
`sheafCompose_map_pullbackPushforwardBaseChange_comp_sliceOrientationSheafIso_hom`: the base change
morphism by `TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app`, the twist moved
past the pushforward by
`TopCat.Sheaf.stalkFunctor_map_sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom_comp`,
the slice isomorphism by `IsNormalCoordinate.stalkFunctor_map_sliceOrientationSheafIso_hom` (the
boundary slice has empty boundary, so every point of it is interior), the boundary map of `T` by
`SymplecticGeometry.stalkFunctor_map_orientationSheafBoundaryMap_comp_stalkSpecializes`, and the
last two steps by `stalkFunctor_map_pushforward_map_comp_pushforwardComp_comp_stalkPushforward`,
which combines
`stalkFunctor_map_pushforward_map_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom` for the
transport along `φ` with the identification of pushforwards along a composite on stalks,
`TopCat.Sheaf.stalkFunctor_map_pushforwardComp_hom_app_hom_comp_stalkPushforward`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  (the orientation sheaf of a manifold and its boundary map).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology Manifold TopologicalSpace Module
  TauCeti Opposite
open scoped TensorProduct

universe w

namespace TopCat.Sheaf

variable {C : Type*} [Category.{w} C] [Limits.HasColimits C] {X Y Z : TopCat.{w}}

/-- The identification `pushforwardComp C f g : (f ≫ g)_* ≅ g_* ∘ f_*` on stalks: its map on the
stalks at `g (f x)`, followed by the comparison maps `TopCat.Presheaf.stalkPushforward` of `g` at
`f x` and of `f` at `x`, is the comparison map of `f ≫ g` at `x`. -/
@[reassoc]
theorem stalkFunctor_map_pushforwardComp_hom_app_hom_comp_stalkPushforward (f : X ⟶ Y)
    (g : Y ⟶ Z) (F : X.Sheaf C) (x : X) :
    (TopCat.Presheaf.stalkFunctor C (g (f x))).map ((pushforwardComp C f g).hom.app F).hom ≫
        ((pushforward C f).obj F).presheaf.stalkPushforward C g (f x) ≫
        F.presheaf.stalkPushforward C f x =
      F.presheaf.stalkPushforward C (f ≫ g) x := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
  have e := pushforwardComp_hom_app_hom_app_comp_pushforwardObjObjIso_hom (C := C) f g F U
  rw [pushforwardObjObjIso_hom_def, pushforwardObjObjIso_hom_def,
    pushforwardObjObjIso_hom_def] at e
  -- `erw`: the identities are those of the sections of the pushforward sheaves, which are the
  -- sections of `F` only after unfolding `TopCat.Sheaf.pushforward`
  erw [Category.comp_id, Category.comp_id, Category.id_comp] at e
  refine (TopCat.Presheaf.stalkFunctor_map_germ_assoc U _ hx _ _).trans ?_
  refine (whisker_eq _ (TopCat.Presheaf.stalkPushforward_germ_assoc C g _ U (f x) hx _)).trans ?_
  refine (whisker_eq _ (TopCat.Presheaf.stalkPushforward_germ C f F.presheaf _ x hx)).trans ?_
  refine Eq.trans ?_ (TopCat.Presheaf.stalkPushforward_germ C (f ≫ g) F.presheaf U x hx).symm
  refine (eq_whisker e _).trans ?_
  exact F.presheaf.germ_res _ _ _

end TopCat.Sheaf

namespace SymplecticGeometry

section Transport

variable (k : Type w) [CommRing k] {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H M] {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E H')
  [ChartedSpace H' N]

/-- For a homeomorphism `φ : M → N`, a continuous map `j : N → Z` and a morphism of sheaves
`S : G ⟶ orientationSheaf k M I`, the stalk map at `j (φ x)` of the pushforward of `S` along
`φ ≫ j`, followed by the identification of `(φ ≫ j)_*` with `j_* φ_*` and the pushforward along
`j` of the transport `orientationSheafPushforwardIsoOfIsHomeomorph`, then by the comparison map
`TopCat.Presheaf.stalkPushforward` of `j` at `φ x`, is the comparison map of `φ ≫ j` at `x`,
followed by the stalk map of `S` at `x` and the stalk isomorphism of `φ` at `x`. -/
theorem stalkFunctor_map_pushforward_map_comp_pushforwardComp_comp_stalkPushforward
    {Z : TopCat.{w}} (φ : C(M, N)) (hφ : IsHomeomorph φ) (j : TopCat.of N ⟶ Z)
    {G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M)} (S : G ⟶ orientationSheaf k M I) (x : M) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (j (φ x))).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom φ ≫ j)).map S ≫
          (TopCat.Sheaf.pushforwardComp (ModuleCat.{w} k) (TopCat.ofHom φ) j).hom.app
            (orientationSheaf k M I) ≫
          (TopCat.Sheaf.pushforward (ModuleCat.{w} k) j).map
            (orientationSheafPushforwardIsoOfIsHomeomorph k I I' φ hφ).hom).hom ≫
        (orientationSheaf k N I').presheaf.stalkPushforward (ModuleCat.{w} k) j (φ x) =
      G.presheaf.stalkPushforward (ModuleCat.{w} k) (TopCat.ofHom φ ≫ j) x ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x).map S.hom ≫
        (orientationSheafStalkIsoOfIsHomeomorph k I I' φ hφ x).hom := by
  rw [TopCat.Sheaf.pushforwardComp_hom_naturality_assoc, ← Functor.map_comp,
    ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp]
  refine (Category.assoc _ _ _).trans ?_
  rw [TopCat.Sheaf.pushforward_map]
  refine (whisker_eq _ (TopCat.Presheaf.stalkPushforward_naturality j _ (φ x))).trans ?_
  have hS := stalkFunctor_map_pushforward_map_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom
    k I I' φ hφ S x
  refine (whisker_eq _ (whisker_eq _ hS)).trans ?_
  exact ((whisker_eq _ (Category.assoc _ _ _)).symm.trans (Category.assoc _ _ _).symm).trans
    (eq_whisker (TopCat.Sheaf.stalkFunctor_map_pushforwardComp_hom_app_hom_comp_stalkPushforward
      (TopCat.ofHom φ) j G x) _)

end Transport

namespace IsNormalCoordinate

variable {n : ℕ} (k : Type w) [CommRing k]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} (hf : f ≠ 0)
  {T : Type w} [TopologicalSpace T] [T2Space T] [ChartedSpace {x : E | 0 ≤ f x} T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {f' : StrongDual ℝ E'} {hf' : f' ≠ 0}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T}

omit [FiniteDimensional ℝ E'] in
/-- The first three steps of `boundarySliceOrientationSheafMap` on stalks, with germs of
`Hom(Λ, -)` read as linear maps through `TopCat.Presheaf.stalkCompIso` and the inverse of
`TopCat.Sheaf.stalkPullbackIso`: for `x : S` and a germ `s` at `φ x`, the twisted pullback of the
boundary map of `T`, the twisted base change morphism and the identification of the twist with
the pushforward along `φ` and `∂C → C`, followed by `TopCat.Presheaf.stalkPushforward` to the
stalk at `x`, send `s` to the linear map of `s`, followed by the identification of the stalks of
the orientation sheaf of `T` at the equal points `φ x` and `x` and by `orientationSheafStalkIso`
at `x`. -/
private theorem stalkCompIso_hom_stalkPushforward_comp_stalkPullbackIso_inv
    (hn : Module.finrank ℝ E = n + 1)
    (h : IsNormalCoordinate (f.halfSpaceModelWithCorners hf) (f'.halfSpaceModelWithCorners hf')
      ν C)
    (x : {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    (s : letI := h.chartedSpace
      ↑(TopCat.Presheaf.stalk (X := TopCat.of C)
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
              (orientationSheaf k T (f.halfSpaceModelWithCorners hf)))).obj
        (h.boundarySliceHomeomorph x : C))) :
    letI := h.chartedSpace
    (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) x
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
          {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}))).obj
          (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
            𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)))).presheaf).hom
      (TopCat.Presheaf.stalkPushforward (ModuleCat.{w} k)
        (TopCat.ofHom h.boundarySliceHomeomorph.toContinuousMap ≫
          TopCat.ofHom (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))
        (TopCat.Sheaf.presheaf
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
            {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}))).obj
            (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
              𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)))))) x
        ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C)
            (h.boundarySliceHomeomorph x : C)).map
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
              ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom (ContinuousMap.subtypeVal C))).map
                (orientationSheafBoundaryMap k T hf hn)) ≫
            (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
              ((TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
                h.subtypeVal_comp_subtypeVal_eq_boundarySliceHomeomorph_comp).app
                  (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
                    𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)))) ≫
            (Functor.sheafPushforwardContinuousCompSheafComposeIso
                (Opens.map (TopCat.ofHom h.boundarySliceHomeomorph.toContinuousMap ≫
                  TopCat.ofHom (ContinuousMap.subtypeVal
                    ((f'.halfSpaceModelWithCorners hf').boundary C))))
                (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) _ _).hom.app
              ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
                {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}))).obj
                (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
                  𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))))).hom s)) ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
          {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}))
        (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))) x).inv =
    (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
        (X := TopCat.of C) (h.boundarySliceHomeomorph x : C)
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
            (orientationSheaf k T (f.halfSpaceModelWithCorners hf))).presheaf).hom s ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal C))
        (orientationSheaf k T (f.halfSpaceModelWithCorners hf))
        (h.boundarySliceHomeomorph x : C)).inv ≫
      (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.stalkSpecializes
        (specializes_of_eq (h.coe_coe_boundarySliceHomeomorph_apply x).symm) ≫
      (orientationSheafStalkIso k T hf hn
        (x : (f.halfSpaceModelWithCorners hf).boundary T)).hom := by
  let := h.chartedSpace
  let Λ := ModuleCat.of k (k ⊗[ℤ] orientationModule F)
  let φ := h.boundarySliceHomeomorph
  let jC := TopCat.ofHom (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C))
  let G := (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
    {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}))).obj
      (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
        𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)))
  let ιC := TopCat.ofHom (ContinuousMap.subtypeVal C)
  let i' := TopCat.ofHom φ.toContinuousMap ≫ jC
  let BC := (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
    h.subtypeVal_comp_subtypeVal_eq_boundarySliceHomeomorph_comp).app
      (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
        𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)))
  let t := (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) (φ x : C)).map
    ((sheafCompose _ (ihom Λ)).map ((TopCat.Sheaf.pullback (ModuleCat.{w} k) ιC).map
      (orientationSheafBoundaryMap k T hf hn))).hom s
  have hs : (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) (φ x : C)).map
      _ s =
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) (φ x : C)).map
        ((Functor.sheafPushforwardContinuousCompSheafComposeIso (Opens.map i') (ihom Λ) _ _).hom.app
          G).hom
        ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) (φ x : C)).map
          ((sheafCompose _ (ihom Λ)).map BC).hom t) :=
    (TopCat.Sheaf.stalkFunctor_map_comp_hom_apply _ _ _ s).trans
      (TopCat.Sheaf.stalkFunctor_map_comp_hom_apply _ _ _ _)
  have hA := ConcreteCategory.congr_hom
    (TopCat.Sheaf.stalkFunctor_map_sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom_comp
      (ihom Λ) i' G x)
    ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) (φ x : C)).map
      ((sheafCompose _ (ihom Λ)).map BC).hom t)
  have hB := ConcreteCategory.congr_hom
    (TopCat.Presheaf.stalkFunctor_map_sheafCompose_map_hom_comp_stalkCompIso_hom (ihom Λ)
      (X := TopCat.of C) (φ x : C) BC) t
  have hBC := TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app (ModuleCat.{w} k)
    h.subtypeVal_comp_subtypeVal_eq_boundarySliceHomeomorph_comp
    (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
      𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))) x
  have hP := TopCat.Sheaf.stalkCompIso_ihom_sheafCompose_pullback_map_comp_stalkPullbackIso_inv
    Λ ιC (orientationSheafBoundaryMap k T hf hn) (φ x : C) s
  have hsp := stalkFunctor_map_orientationSheafBoundaryMap_comp_stalkSpecializes k T hf hn
    (x : (f.halfSpaceModelWithCorners hf).boundary T) (φ x : T)
    (specializes_of_eq (h.coe_coe_boundarySliceHomeomorph_apply x).symm)
  refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
  have hBC' := fun w ↦ ConcreteCategory.congr_hom hBC w
  have hsp' := fun y ↦ ConcreteCategory.congr_hom hsp y
  have hP' := LinearMap.congr_fun hP m
  have hA' := ((ConcreteCategory.comp_apply _ _ _).trans
    (ConcreteCategory.comp_apply _ _ _)).symm.trans
    (hA.trans (ConcreteCategory.comp_apply _ _ _))
  have hB' := (ConcreteCategory.comp_apply _ _ _).symm.trans
    (hB.trans (ConcreteCategory.comp_apply _ _ _))
  -- `erw`: the stalks of the pushforwards and of the twists in these steps agree with those in
  -- the goal only after unfolding the sheaf pushforward and the let-bound names
  erw [hs, hA', hB']
  have hBC'' := fun w ↦ (((ConcreteCategory.comp_apply _ _ _).trans
    (ConcreteCategory.comp_apply _ _ _)).symm.trans (hBC' w)).trans
      ((ConcreteCategory.comp_apply _ _ _).trans (ConcreteCategory.comp_apply _ _ _))
  have hsp'' := fun y ↦ (((ConcreteCategory.comp_apply _ _ _).trans
    (ConcreteCategory.comp_apply _ _ _)).symm.trans (hsp' y)).trans
      (ConcreteCategory.comp_apply _ _ _)
  have hP'' := (ConcreteCategory.comp_apply _ _ _).symm.trans
    (hP'.trans (LinearMap.comp_apply _ _ _))
  -- `erw`: as above, the stalks in the steps agree with those in the goal only after unfolding
  erw [ConcreteCategory.comp_apply, ModuleCat.ihom_map_hom_apply, ModuleCat.ihom_map_hom_apply,
    hBC'', hP'', hsp'']
  exact ((ConcreteCategory.comp_apply _ _ _).trans (ConcreteCategory.comp_apply _ _ _)).symm.trans
    (congrArg (fun q ↦ ModuleCat.Hom.hom q m) (Category.assoc _ _ _))

/-- **The boundary map of `T` carried to the boundary of a slice, on stalks.** With `φ`, `S` and
`Λ = k ⊗ o_F` as in `boundarySliceOrientationSheafMap`, let `x` be a point of `S` and `s` a germ
at `φ x` of `Hom(Λ, i^* (orientationSheaf k T I))`; every point of `∂C` is such a point `φ x`.
The stalk map at `φ x` of `boundarySliceOrientationSheafMap`, followed by the identification
`TopCat.Presheaf.stalkPushforwardIso` along `∂C → C`, sends `s` to the image under the stalk
isomorphism of `φ` at `x` of the element that `Module.Invertible.linearMapEquivOfEquivTensor`,
through the normal factor `orientationSheafStalkEquiv` of the boundary slice at `x`, attaches to
a linear map `Λ → (orientationSheaf k ∂T _)_x`. That linear map is `s` read through
`TopCat.Presheaf.stalkCompIso` and the inverse of `TopCat.Sheaf.stalkPullbackIso`, followed by
the identification of the stalks of `orientationSheaf k T I` at the equal points `φ x` and `x`
(`TopCat.Presheaf.stalkSpecializes`) and the stalk isomorphism `orientationSheafStalkIso` of the
boundary map of `T` at `x`. -/
theorem stalkPushforwardIso_hom_stalkFunctor_map_boundarySliceOrientationSheafMap
    (hn : Module.finrank ℝ E = n + 1)
    (h : IsNormalCoordinate (f.halfSpaceModelWithCorners hf) (f'.halfSpaceModelWithCorners hf')
      ν C)
    (hb : IsNormalCoordinate 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
      𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
      (fun x : (f.halfSpaceModelWithCorners hf).boundary T ↦ ν x)
      {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    (x : {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    (s : letI := h.chartedSpace
      ↑(TopCat.Presheaf.stalk (X := TopCat.of C)
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
              (orientationSheaf k T (f.halfSpaceModelWithCorners hf)))).obj
        (h.boundarySliceHomeomorph x : C))) :
    letI := h.chartedSpace
    letI := hb.chartedSpace
    (TopCat.Presheaf.stalkPushforwardIso
        (f := TopCat.ofHom
          (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))
        Topology.IsInducing.subtypeVal
        (orientationSheaf k ((f'.halfSpaceModelWithCorners hf').boundary C)
          𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))).presheaf (h.boundarySliceHomeomorph x)).hom
      ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C)
          (h.boundarySliceHomeomorph x : C)).map
        (boundarySliceOrientationSheafMap k hf hn h hb).hom s) =
    (orientationSheafStalkIsoOfIsHomeomorph k 𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
        𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) h.boundarySliceHomeomorph.toContinuousMap
        h.boundarySliceHomeomorph.isHomeomorph x).hom
      (Module.Invertible.linearMapEquivOfEquivTensor
        (hb.orientationSheafStalkEquiv k x
          (by rw [ModelWithCorners.interior_eq_univ]; trivial)
          (by rw [ModelWithCorners.interior_eq_univ]; trivial))
        ((TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
            (X := TopCat.of C) (h.boundarySliceHomeomorph x : C)
            ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
                (orientationSheaf k T (f.halfSpaceModelWithCorners hf))).presheaf).hom s ≫
          (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))
            (orientationSheaf k T (f.halfSpaceModelWithCorners hf))
            (h.boundarySliceHomeomorph x : C)).inv ≫
          (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.stalkSpecializes
            (specializes_of_eq (h.coe_coe_boundarySliceHomeomorph_apply x).symm) ≫
          (orientationSheafStalkIso k T hf hn
            (x : (f.halfSpaceModelWithCorners hf).boundary T)).hom).hom) := by
  let := h.chartedSpace
  let := hb.chartedSpace
  let Λ := ModuleCat.of k (k ⊗[ℤ] orientationModule F)
  let φ := h.boundarySliceHomeomorph
  let jC := TopCat.ofHom (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C))
  let G := (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
    {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}))).obj
      (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
        𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)))
  -- the first three steps, into the pushforward along `φ` and `∂C → C` of `Hom(Λ, g^* -)`
  let Φ₁ := (sheafCompose _ (ihom Λ)).map
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).map
        (orientationSheafBoundaryMap k T hf hn)) ≫
    (sheafCompose _ (ihom Λ)).map
      ((TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
        h.subtypeVal_comp_subtypeVal_eq_boundarySliceHomeomorph_comp).app
          (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
            𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)))) ≫
    (Functor.sheafPushforwardContinuousCompSheafComposeIso
        (Opens.map (TopCat.ofHom φ.toContinuousMap ≫ jC)) (ihom Λ) _ _).hom.app G
  have hΦ : boundarySliceOrientationSheafMap k hf hn h hb = Φ₁ ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom φ.toContinuousMap ≫ jC)).map
        (hb.sliceOrientationSheafIso k).hom ≫
      (TopCat.Sheaf.pushforwardComp (ModuleCat.{w} k) (TopCat.ofHom φ.toContinuousMap) jC).hom.app
        (orientationSheaf k {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}
          𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))) ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k) jC).map
        (orientationSheafPushforwardIsoOfIsHomeomorph k 𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
          𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) φ.toContinuousMap φ.isHomeomorph).hom := by
    rw [boundarySliceOrientationSheafMap_def]
    simp only [Φ₁, Category.assoc]
    rfl
  have hT := ConcreteCategory.congr_hom
    (stalkFunctor_map_pushforward_map_comp_pushforwardComp_comp_stalkPushforward k
      𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) 𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
      φ.toContinuousMap φ.isHomeomorph jC (hb.sliceOrientationSheafIso k).hom x)
    ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) (φ x : C)).map Φ₁.hom s)
  have h1 := (congrArg (fun m ↦ (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C)
      (φ x : C)).map m.hom s) hΦ).trans
    (TopCat.Sheaf.stalkFunctor_map_comp_hom_apply Φ₁ _ (φ x : C) s)
  rw [h1]
  refine (ConcreteCategory.congr_hom
    (TopCat.Presheaf.stalkPushforwardIso_hom _ _ _) _).trans ?_
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans (hT.trans ?_)
  refine (ConcreteCategory.comp_apply _ _ _).trans ((ConcreteCategory.comp_apply _ _ _).trans ?_)
  refine congrArg (ConcreteCategory.hom (orientationSheafStalkIsoOfIsHomeomorph k
    𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) 𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
    φ.toContinuousMap φ.isHomeomorph x).hom) ?_
  refine (stalkFunctor_map_sliceOrientationSheafIso_hom hb k
    ⟨x, by rw [ModelWithCorners.interior_eq_univ]; trivial⟩ _).trans ?_
  refine congrArg (Module.Invertible.linearMapEquivOfEquivTensor
    (hb.orientationSheafStalkEquiv k x _ _)) (congrArg ModuleCat.Hom.hom ?_)
  exact stalkCompIso_hom_stalkPushforward_comp_stalkPullbackIso_inv k hf hn h x s

end IsNormalCoordinate

end SymplecticGeometry

end
