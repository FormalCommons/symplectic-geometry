/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Boundary.Basic
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom
import SymplecticGeometry.Topology.Sheaves.Compose.ModuleCat
import SymplecticGeometry.Topology.Sheaves.Pullback.Ihom.Basic

/-!
# The boundary map carried to the boundary of a slice, on stalks

Let `ν : T → F` be a normal coordinate of a slice `C ⊆ T`, with `T` and `C` charted on half-space
models, so that the restriction of `ν` to `∂T` is a normal coordinate of the slice
`S = {x : ∂T | ↑x ∈ C}` of `∂T`, as in `Slice/Boundary/Basic.lean`. Write `φ : S ≃ₜ ∂C` for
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
`TopCat.Sheaf.stalkCompIso_ihom_stalkPushforward_pushforwardSheafComposeIso_hom_apply`,
the slice isomorphism by `IsNormalCoordinate.stalkFunctor_map_sliceOrientationSheafIso_hom` (the
boundary slice has empty boundary, so every point of it is interior), the boundary map of `T` by
`SymplecticGeometry.stalkFunctor_map_orientationSheafBoundaryMap_comp_stalkSpecializes`, and the
last two steps by
`stalkFunctor_map_pushforward_comp_map_comp_orientationSheafPushforwardIsoOfHomeomorph_hom`, the
transport along `φ` on stalks for a pushforward along `φ` followed by `∂C → C`.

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

namespace SymplecticGeometry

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
`TopCat.Sheaf.stalkPullbackIso`: for `x : S` and a germ `s` at the image of `x` under the
composite `(TopCat.isoOfHomeo φ).hom ≫ j_C`, the point of `C` at which
`TopCat.Presheaf.stalkPushforward` along that composite reads stalks, the twisted pullback of the
boundary map of `T`, the twisted base change morphism and the identification of the twist with
the pushforward along that composite, followed by `TopCat.Presheaf.stalkPushforward` to the
stalk at `x`, send `s` to the linear map of `s`, followed by the identification of the stalks of
the orientation sheaf of `T` at that point and at `x`, which are equal in `T`, and by
`orientationSheafStalkIso` at `x`. -/
private theorem stalkCompIso_hom_stalkPushforward_boundaryMap_comp_stalkPullbackIso_inv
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
        (((TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            h.boundarySliceHomeomorph).hom ≫
          TopCat.ofHom (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))
            x))) :
    letI := h.chartedSpace
    (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) x
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
          {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}))).obj
          (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
            𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)))).presheaf).hom
      (TopCat.Presheaf.stalkPushforward (ModuleCat.{w} k)
        ((TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
           h.boundarySliceHomeomorph).hom ≫
          TopCat.ofHom (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))
        (TopCat.Sheaf.presheaf
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
            {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}))).obj
            (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
              𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)))))) x
        ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C)
            (((TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
                h.boundarySliceHomeomorph).hom ≫
              TopCat.ofHom (ContinuousMap.subtypeVal
                ((f'.halfSpaceModelWithCorners hf').boundary C))) x)).map
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
              ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom (ContinuousMap.subtypeVal C))).map
                (orientationSheafBoundaryMap k T hf hn)) ≫
            (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
              ((TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
                h.subtypeVal_comp_subtypeVal_eq_boundarySliceHomeomorph_comp).app
                  (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
                    𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)))) ≫
            (TopCat.Sheaf.pushforwardSheafComposeIso
                (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
                ((TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
                   h.boundarySliceHomeomorph).hom ≫
                  TopCat.ofHom (ContinuousMap.subtypeVal
                    ((f'.halfSpaceModelWithCorners hf').boundary C)))
                ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
                  {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}))).obj
                  (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
                    𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))))).hom).hom s)) ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
          {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}))
        (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))) x).inv =
    (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
        (X := TopCat.of C) (((TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            h.boundarySliceHomeomorph).hom ≫
          TopCat.ofHom (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))
            x)
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
            (orientationSheaf k T (f.halfSpaceModelWithCorners hf))).presheaf).hom s ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal C))
        (orientationSheaf k T (f.halfSpaceModelWithCorners hf))
        (((TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            h.boundarySliceHomeomorph).hom ≫
          TopCat.ofHom (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))
            x)).inv ≫
      (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.stalkSpecializes
        (specializes_of_eq (by simp [h.coe_coe_boundarySliceHomeomorph_apply])) ≫
      (orientationSheafStalkIso k T hf hn
        (x : (f.halfSpaceModelWithCorners hf).boundary T)).hom := by
  let := h.chartedSpace
  let Λ := ModuleCat.of k (k ⊗[ℤ] orientationModule F)
  let i' := (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
    h.boundarySliceHomeomorph).hom ≫
    TopCat.ofHom (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C))
  let g := TopCat.ofHom (ContinuousMap.subtypeVal
    {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
  let O := orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
    𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
  let ιC := TopCat.ofHom (ContinuousMap.subtypeVal C)
  -- the stalk map of the composite of the three steps, one step at a time
  refine (congrArg (fun y ↦ (TopCat.Presheaf.stalkCompIso (ihom Λ) x
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) g).obj O).presheaf).hom
      (TopCat.Presheaf.stalkPushforward (ModuleCat.{w} k) i'
        (TopCat.Sheaf.presheaf
          ((sheafCompose _ (ihom Λ)).obj ((TopCat.Sheaf.pullback (ModuleCat.{w} k) g).obj O)))
        x y) ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) g O x).inv)
    ((TopCat.Sheaf.stalkFunctor_map_comp_hom_apply _ _ _ s).trans
      (TopCat.Sheaf.stalkFunctor_map_comp_hom_apply _ _ _ _))).trans ?_
  -- the twist and the base change morphism
  have hΛ := TopCat.Sheaf.stalkCompIso_ihom_stalkPushforward_pushforwardSheafComposeIso_hom_apply
    Λ i' ((TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
      h.subtypeVal_comp_subtypeVal_eq_boundarySliceHomeomorph_comp).app O) x
  refine (congrArg (· ≫ (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) g O x).inv)
    (hΛ _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  -- the base change morphism on stalks
  refine (whisker_eq _ (TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app
    (ModuleCat.{w} k) h.subtypeVal_comp_subtypeVal_eq_boundarySliceHomeomorph_comp O x)).trans ?_
  -- the twisted pullback of the boundary map of `T`
  have hP := TopCat.Sheaf.stalkCompIso_ihom_sheafCompose_pullback_map_comp_stalkPullbackIso_inv
    Λ ιC (orientationSheafBoundaryMap k T hf hn) (i' x) s
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker
    (ModuleCat.hom_ext (hP.trans (ModuleCat.hom_comp _ _).symm)) _).trans ?_)
  -- the boundary map of `T` on stalks
  exact (Category.assoc _ _ _).trans (whisker_eq _ (whisker_eq _
    (stalkFunctor_map_orientationSheafBoundaryMap_comp_stalkSpecializes k T hf hn
      (x : (f.halfSpaceModelWithCorners hf).boundary T) _
      (specializes_of_eq (by simp [h.coe_coe_boundarySliceHomeomorph_apply])))))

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
    (x : {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    (s : letI := h.chartedSpace
      ↑(TopCat.Presheaf.stalk (X := TopCat.of C)
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
              (orientationSheaf k T (f.halfSpaceModelWithCorners hf)))).obj
        (h.boundarySliceHomeomorph x : C))) :
    letI := h.chartedSpace
    letI := h.boundary.chartedSpace
    (TopCat.Presheaf.stalkPushforwardIso
        (f := TopCat.ofHom
          (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))
        Topology.IsInducing.subtypeVal
        (orientationSheaf k ((f'.halfSpaceModelWithCorners hf').boundary C)
          𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))).presheaf (h.boundarySliceHomeomorph x)).hom
      ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C)
          (h.boundarySliceHomeomorph x : C)).map
        (boundarySliceOrientationSheafMap k hf hn h).hom s) =
    (orientationSheafStalkIsoOfHomeomorph k 𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
        𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) h.boundarySliceHomeomorph x).hom
      (Module.Invertible.linearMapEquivOfEquivTensor
        (h.boundary.orientationSheafStalkEquiv k x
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
  let := h.boundary.chartedSpace
  let Λ := ModuleCat.of k (k ⊗[ℤ] orientationModule F)
  let φ := h.boundarySliceHomeomorph
  let φT := (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) φ).hom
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
    (TopCat.Sheaf.pushforwardSheafComposeIso (ihom Λ) (φT ≫ jC) G).hom
  have hΦ : boundarySliceOrientationSheafMap k hf hn h = Φ₁ ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (φT ≫ jC)).map
        (h.boundary.sliceOrientationSheafIso k).hom ≫
      (TopCat.Sheaf.pushforwardComp (ModuleCat.{w} k) φT jC).hom.app
        (orientationSheaf k {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}
          𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))) ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k) jC).map
        (orientationSheafPushforwardIsoOfHomeomorph k 𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
          𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) φ).hom := by
    rw [boundarySliceOrientationSheafMap_def]
    simp only [Φ₁, Category.assoc]
    rfl
  -- the statement at a point `p` of `∂C` equal to `(TopCat.isoOfHomeo φ).hom x`, the point of
  -- `hT` below, with the identification of the stalks at `φ x` and `p` at the end
  have key : ∀ (p : (f'.halfSpaceModelWithCorners hf').boundary C) (hp : φT x = p)
      (t : ↑(TopCat.Presheaf.stalk (X := TopCat.of C)
        ((sheafCompose _ (ihom Λ)).obj ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
            (orientationSheaf k T (f.halfSpaceModelWithCorners hf)))).obj (p : C))),
      (TopCat.Presheaf.stalkPushforwardIso (f := jC) Topology.IsInducing.subtypeVal
          (orientationSheaf k ((f'.halfSpaceModelWithCorners hf').boundary C)
            𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))).presheaf p).hom
        ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) (p : C)).map
          (boundarySliceOrientationSheafMap k hf hn h).hom t) =
      eqToHom (congrArg (orientationSheaf k ((f'.halfSpaceModelWithCorners hf').boundary C)
          𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))).presheaf.stalk
          (((by simp [φT] : φ x = φT x).trans hp : φ x = p)))
        ((orientationSheafStalkIsoOfHomeomorph k 𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
            𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) φ x).hom
          (Module.Invertible.linearMapEquivOfEquivTensor
            (h.boundary.orientationSheafStalkEquiv k x
              (by rw [ModelWithCorners.interior_eq_univ]; trivial)
              (by rw [ModelWithCorners.interior_eq_univ]; trivial))
            ((TopCat.Presheaf.stalkCompIso (ihom Λ) (X := TopCat.of C) (p : C)
                ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                  (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
                    (orientationSheaf k T (f.halfSpaceModelWithCorners hf))).presheaf).hom t ≫
              (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
                (TopCat.ofHom (ContinuousMap.subtypeVal C))
                (orientationSheaf k T (f.halfSpaceModelWithCorners hf)) (p : C)).inv ≫
              (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.stalkSpecializes
                (specializes_of_eq (by
                  subst hp; simp [φT, φ, h.coe_coe_boundarySliceHomeomorph_apply])) ≫
              (orientationSheafStalkIso k T hf hn
                (x : (f.halfSpaceModelWithCorners hf).boundary T)).hom).hom)) := by
    intro p hp t
    subst hp
    have hT := ConcreteCategory.congr_hom
      (stalkFunctor_map_pushforward_comp_map_comp_orientationSheafPushforwardIsoOfHomeomorph_hom k
        𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) 𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) φ jC
        (h.boundary.sliceOrientationSheafIso k).hom x)
      ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) (φT x : C)).map
        Φ₁.hom t)
    have h1 := (congrArg (fun m ↦ (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
        (X := TopCat.of C) (φT x : C)).map m.hom t) hΦ).trans
      (TopCat.Sheaf.stalkFunctor_map_comp_hom_apply Φ₁ _ (φT x : C) t)
    rw [h1]
    refine (ConcreteCategory.congr_hom
      (TopCat.Presheaf.stalkPushforwardIso_hom _ _ _) _).trans ?_
    refine (ConcreteCategory.comp_apply _ _ _).symm.trans (hT.trans ?_)
    refine (ConcreteCategory.comp_apply _ _ _).trans ((ConcreteCategory.comp_apply _ _ _).trans
      ((ConcreteCategory.comp_apply _ _ _).trans ?_))
    refine congrArg _ (congrArg (ConcreteCategory.hom
      (orientationSheafStalkIsoOfHomeomorph k 𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
        𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) φ x).hom) ?_)
    refine (stalkFunctor_map_sliceOrientationSheafIso_hom h.boundary k
      ⟨x, by rw [ModelWithCorners.interior_eq_univ]; trivial⟩ _).trans ?_
    refine congrArg (Module.Invertible.linearMapEquivOfEquivTensor
      (h.boundary.orientationSheafStalkEquiv k x _ _)) (congrArg ModuleCat.Hom.hom ?_)
    exact stalkCompIso_hom_stalkPushforward_boundaryMap_comp_stalkPullbackIso_inv k hf hn h x t
  exact (key (φ x) (by simp [φT]) s).trans (by rw [eqToHom_refl, CategoryTheory.id_apply])

end IsNormalCoordinate

end SymplecticGeometry

end
