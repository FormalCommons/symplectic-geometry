/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.OrientationSheaf
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Iso
public import SymplecticGeometry.CategoryTheory.Sites.Continuous
public import SymplecticGeometry.Topology.Sheaves.BaseChange
public import SymplecticGeometry.Topology.Sheaves.Pushforward

/-!
# The boundary map of orientation sheaves carried to the boundary of a slice

Let `T` be a Hausdorff space charted on the half-space `{x | 0 ≤ f x}` of a nonzero functional
`f` on a space `E` of dimension `n + 1`, with the half-space model `I = f.halfSpaceModelWithCorners
hf`, and let `ν : T → F` be a normal coordinate of a slice `C ⊆ T`
(`SymplecticGeometry.IsNormalCoordinate`), with `C` charted by
`SymplecticGeometry.IsNormalCoordinate.chartedSpace` on the half-space model
`I' = f'.halfSpaceModelWithCorners hf'` of a nonzero functional `f'` on `E'`. The boundaries `∂T`
and `∂C` are charted on `ker f` and `ker f'` (`ContinuousLinearMap.halfSpaceBoundaryChartedSpace`).
Write `i : C → T`, `j_T : ∂T → T` and `j_C : ∂C → C` for the inclusions, `Λ = k ⊗ o_F` with `o_F`
the integral orientation line of `F`, and `Hom(Λ, -)` for the twist
`sheafCompose _ (ihom (ModuleCat.of k Λ))`.

Assume that the restriction of `ν` to `∂T` is a normal coordinate of the slice
`S = {x : ∂T | ↑x ∈ C}` of `∂T`, with `S` charted on `ker f'` by `chartedSpace`. This file defines
the morphism of sheaves of `k`-modules on `C`

`Hom(Λ, i^* (orientationSheaf k T I)) ⟶ (j_C)_* (orientationSheaf k ∂C 𝓘(ℝ, ker f'))`

(`SymplecticGeometry.IsNormalCoordinate.boundarySliceOrientationSheafMap`, with
`SymplecticGeometry.IsNormalCoordinate.boundarySliceOrientationSheafMap_def`), the composite of

* `Hom(Λ, i^* -)` applied to the boundary map `SymplecticGeometry.orientationSheafBoundaryMap` of
  `T`, with values in `Hom(Λ, i^* (j_T)_* (orientationSheaf k ∂T 𝓘(ℝ, ker f)))`;
* `Hom(Λ, -)` applied to the base change morphism `i^* (j_T)_* ⟶ i'_* g^*`
  (`TopCat.Sheaf.pullbackPushforwardBaseChange`) of the commutative square `g ≫ j_T = i' ≫ i`,
  where `g : S → ∂T` is the inclusion and `i' : S → C` is the homeomorphism
  `φ = SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph : S ≃ₜ ∂C` followed by `j_C`,
  then the identification of `Hom(Λ, i'_* -)` with `i'_* Hom(Λ, -)`
  (`CategoryTheory.Functor.sheafPushforwardContinuousCompSheafComposeIso`);
* `i'_*` applied to the slice isomorphism
  `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso` of `S ⊆ ∂T`, with values in
  `i'_* (orientationSheaf k S 𝓘(ℝ, ker f'))`;
* the identification `i'_* ≅ (j_C)_* φ_*` (`TopCat.Sheaf.pushforwardComp`), and `(j_C)_*` applied
  to the transport of orientation sheaves along `φ`
  (`SymplecticGeometry.orientationSheafPushforwardIsoOfIsHomeomorph`).

The order of the steps follows the square of `Slice/Transport.lean`,
`sheafCompose_map_pullbackPushforwardBaseChange_comp_sliceOrientationSheafIso_hom`,
which composes steps of the same kinds.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  (the orientation sheaf of a manifold and its boundary map).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology Manifold TopologicalSpace Module
  TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

namespace IsNormalCoordinate

section Square

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {T : Type w} [TopologicalSpace T] [ChartedSpace H T]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [Zero F]
  {ν : T → F} {C : Set T}

/-- The square of inclusions behind `boundarySliceOrientationSheafMap`, in `TopCat`: the
inclusion of the slice `S = {x : ∂T | ↑x ∈ C}` into `∂T`, followed by that of `∂T` into `T`, is
the homeomorphism `boundarySliceHomeomorph : S ≃ₜ ∂C`, followed by the inclusions of `∂C` into
`C` and of `C` into `T`. -/
theorem subtypeVal_comp_subtypeVal_eq_boundarySliceHomeomorph_comp
    (h : IsNormalCoordinate I I' ν C) :
    letI := h.chartedSpace
    TopCat.ofHom (ContinuousMap.subtypeVal {x : I.boundary T | (x : T) ∈ C}) ≫
      TopCat.ofHom (ContinuousMap.subtypeVal (I.boundary T)) =
    (TopCat.ofHom h.boundarySliceHomeomorph.toContinuousMap ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (I'.boundary C))) ≫
      TopCat.ofHom (ContinuousMap.subtypeVal C) := by
  ext x
  exact (h.coe_coe_boundarySliceHomeomorph_apply x).symm

end Square

variable {n : ℕ} (k : Type w) [CommRing k]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} (hf : f ≠ 0)
  {T : Type w} [TopologicalSpace T] [T2Space T] [ChartedSpace {x : E | 0 ≤ f x} T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {f' : StrongDual ℝ E'} {hf' : f' ≠ 0}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T}

/-- **The boundary map of `T` carried to the boundary of a slice.** Let `ν : T → F` be a normal
coordinate of `C ⊆ T`, with `T` and `C` charted on half-space models, and let the restriction
`hb` of `ν` to `∂T` be a normal coordinate of the slice `S = {x : ∂T | ↑x ∈ C}` of `∂T`, with `S`
charted on `ker f'`. This is the morphism of sheaves of `k`-modules on `C`, from the pullback of
`orientationSheaf k T I` twisted by `Hom(k ⊗ o_F, -)` to the pushforward along `∂C → C` of the
orientation sheaf of `∂C`, made of the twisted pullback of the boundary map
`orientationSheafBoundaryMap` of `T`, the base change morphism of the square
`subtypeVal_comp_subtypeVal_eq_boundarySliceHomeomorph_comp` with the twist moved past the
pushforward, the pushforward of the slice isomorphism `sliceOrientationSheafIso` of `hb`, and the
pushforward to `C` of the transport of orientation sheaves along `boundarySliceHomeomorph`
(`boundarySliceOrientationSheafMap_def`). -/
def boundarySliceOrientationSheafMap (hn : Module.finrank ℝ E = n + 1)
    (h : IsNormalCoordinate (f.halfSpaceModelWithCorners hf) (f'.halfSpaceModelWithCorners hf')
      ν C)
    (hb : IsNormalCoordinate 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
      𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
      (fun x : (f.halfSpaceModelWithCorners hf).boundary T ↦ ν x)
      {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}) :
    letI := h.chartedSpace
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T (f.halfSpaceModelWithCorners hf))) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom
          (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))).obj
        (orientationSheaf k ((f'.halfSpaceModelWithCorners hf').boundary C)
          𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))) :=
  letI := h.chartedSpace
  letI := hb.chartedSpace
  (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).map
        (orientationSheafBoundaryMap k T hf hn)) ≫
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
      ((TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
        h.subtypeVal_comp_subtypeVal_eq_boundarySliceHomeomorph_comp).app
          (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
            𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)))) ≫
    (Functor.sheafPushforwardContinuousCompSheafComposeIso
        (Opens.map (TopCat.ofHom h.boundarySliceHomeomorph.toContinuousMap ≫
          TopCat.ofHom (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C))))
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) _ _).hom.app
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
          {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}))).obj
        (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)))) ≫
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.ofHom h.boundarySliceHomeomorph.toContinuousMap ≫
          TopCat.ofHom (ContinuousMap.subtypeVal
            ((f'.halfSpaceModelWithCorners hf').boundary C)))).map
      (hb.sliceOrientationSheafIso k).hom ≫
    (TopCat.Sheaf.pushforwardComp (ModuleCat.{w} k)
        (TopCat.ofHom h.boundarySliceHomeomorph.toContinuousMap)
        (TopCat.ofHom (ContinuousMap.subtypeVal
          ((f'.halfSpaceModelWithCorners hf').boundary C)))).hom.app
      (orientationSheaf k {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}
        𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))) ≫
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom
        (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))).map
      (orientationSheafPushforwardIsoOfIsHomeomorph k 𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
        𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) h.boundarySliceHomeomorph.toContinuousMap
        h.boundarySliceHomeomorph.isHomeomorph).hom

/-- `boundarySliceOrientationSheafMap` is the twisted pullback of `orientationSheafBoundaryMap`,
followed by the twisted base change morphism with the twist moved past the pushforward, the
pushforward of `sliceOrientationSheafIso` of the boundary slice, and the pushforward to `C` of
the transport along `boundarySliceHomeomorph`. -/
theorem boundarySliceOrientationSheafMap_def (hn : Module.finrank ℝ E = n + 1)
    (h : IsNormalCoordinate (f.halfSpaceModelWithCorners hf) (f'.halfSpaceModelWithCorners hf')
      ν C)
    (hb : IsNormalCoordinate 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
      𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
      (fun x : (f.halfSpaceModelWithCorners hf).boundary T ↦ ν x)
      {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}) :
    boundarySliceOrientationSheafMap k hf hn h hb =
      letI := h.chartedSpace
      letI := hb.chartedSpace
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).map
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
              𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)))) ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
            (TopCat.ofHom h.boundarySliceHomeomorph.toContinuousMap ≫
              TopCat.ofHom (ContinuousMap.subtypeVal
                ((f'.halfSpaceModelWithCorners hf').boundary C)))).map
          (hb.sliceOrientationSheafIso k).hom ≫
        (TopCat.Sheaf.pushforwardComp (ModuleCat.{w} k)
            (TopCat.ofHom h.boundarySliceHomeomorph.toContinuousMap)
            (TopCat.ofHom (ContinuousMap.subtypeVal
              ((f'.halfSpaceModelWithCorners hf').boundary C)))).hom.app
          (orientationSheaf k {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}
            𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))) ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom
            (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))).map
          (orientationSheafPushforwardIsoOfIsHomeomorph k 𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
            𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) h.boundarySliceHomeomorph.toContinuousMap
            h.boundarySliceHomeomorph.isHomeomorph).hom :=
  (rfl)

end IsNormalCoordinate

end SymplecticGeometry

end
