/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.LocalHomeomorph.Corners
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Iso
public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.SliceOfSlice
public import SymplecticGeometry.Topology.Sheaves.BaseChange
public import SymplecticGeometry.Topology.Sheaves.Compose
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorEq
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.OrientationModule
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Equiv
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Trans.Stalk
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.LinearEquiv
import SymplecticGeometry.Topology.Sheaves.Pullback.Ihom

/-!
# The slice isomorphism of sheaves through a slice of a slice

Let `ν : T → F₁ × F₂` be a normal coordinate (`SymplecticGeometry.IsNormalCoordinate`) of
`C ⊆ T`, and cut `C` out of `T` in two steps (`Geometry/Manifold/LocallyFlat/SliceOfSlice.lean`):
the first component of `ν` is a normal coordinate of the first slice `C₁ ⊇ C`
(`SymplecticGeometry.IsNormalCoordinate.isNormalCoordinate_fstSlice`), the second component is
one of the second slice `C₂ ⊆ C₁`
(`SymplecticGeometry.IsNormalCoordinate.isNormalCoordinate_sndSlice`),
and `φ : C₂ ≃ₜ C` is `SymplecticGeometry.IsNormalCoordinate.sndSliceHomeomorph`. Write
`L₁ = k ⊗ o_F₁`, `L₂ = k ⊗ o_F₂`, `L = k ⊗ o_(F₁ × F₂)`, `ψ = φ⁻¹ : C → C₂`, and `i : C → T`,
`i₁ : C₁ → T`, `i₂ : C₂ → C₁` for the inclusions, so that `i = i₁ ∘ i₂ ∘ ψ`
(`SymplecticGeometry.IsNormalCoordinate.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal`). The first
slice is charted by `isNormalCoordinate_fstSlice`, and the second by `isNormalCoordinate_sndSlice`
on the charted first slice, which is `IsNormalCoordinate.sndSliceChartedSpace` by
`IsNormalCoordinate.sndSliceChartedSpace_def`.

This file builds, from the slice isomorphisms of the two steps, an isomorphism of sheaves of
`k`-modules on `C`

`Hom_k(L, i^* (orientationSheaf k T I)) ≅ orientationSheaf k C I₂`

(`SymplecticGeometry.IsNormalCoordinate.twoStepSliceOrientationSheafIso`, with
`twoStepSliceOrientationSheafIso_def` and `twoStepSliceOrientationSheafIso_hom`). It is the
composite of the following steps, each with the lemma that reads it on stalks. The steps up to
the slice isomorphism of the first slice, with the twist by `L₂` moved past `ψ^*`, make up
`SymplecticGeometry.IsNormalCoordinate.twoStepSliceFstIso`
`Hom_k(L, i^* (orientationSheaf k T I)) ≅ ψ^* Hom_k(L₂, i₂^* (orientationSheaf k C₁))`, which
`IsNormalCoordinate.stalkCompIso_hom_stalkPullbackIso_inv_stalkFunctor_map_twoStepSliceFstIso_hom`
reads on stalks at the points of `C` in the manifold interior of `T`: a germ, read as a linear
map `f : L → (orientationSheaf k T I)_y`, goes to the map that sends `l₂` to the element that
the stalk isomorphism of the first slice attaches to `l₁ ↦ f (c (l₁ ⊗ l₂))`, for
`c = baseChangeOrientationModuleCrossEquiv k F₁ F₂`.

* The twist `Hom(L, -) ≅ Hom(L₁ ⊗ L₂, -)` by Tau Ceti's
  `TauCeti.baseChangeOrientationModuleCrossEquiv k F₁ F₂ : L₁ ⊗ L₂ ≃ L`, read as the isomorphism
  `TauCeti.baseChangeOrientationModuleCrossIso k F₁ F₂` out of the monoidal product:
  `sheafComposeMapIso` of its image under Mathlib's `CategoryTheory.MonoidalClosed.internalHom`,
  whose `hom` is `sheafCompose_map` of `MonoidalClosed.pre` (`sheafComposeMapIso_hom`)
  (`TopCat.Presheaf.stalkCompIso_hom_stalkFunctor_map_sheafCompose_map_pre_app_hom_apply`).
* The currying `Hom(L₁ ⊗ L₂, -) ≅ Hom(L₂, Hom(L₁, -))`,
  `CategoryTheory.Sheaf.sheafComposeIhomTensorIso`
  (`TopCat.Presheaf.stalkFunctor_map_sheafComposeIhomTensorIso_hom_app_hom_comp`; with the twist
  before it,
  `TopCat.Presheaf.stalkCompIso_hom_stalkFunctor_map_sheafComposeIhomTensorIso_hom_apply_pre`).
* The pullbacks composed, `i^* ≅ ψ^* (i₁ ∘ i₂)^* ≅ ψ^* i₂^* i₁^*`, by Tau Ceti's
  `TopCat.Sheaf.pullbackCompIsoOfEq`, on stalks by
  `TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq`.
* The twist by `L₁` moved past the pullbacks along `ψ` and `i₂`, and the twist by `L₂` past the
  pullback along `ψ`, by `TopCat.Sheaf.pullbackSheafComposeIso`
  (`stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackSheafComposeComparison_app_hom`, and
  `stalkFunctor_map_pullbackSheafComposeIso_inv_app_hom_comp_stalkPullbackIso_inv` for its inverse,
  with its form for the twist by a module on the germ of a morphism,
  `stalkCompIso_ihom_stalkPullbackIso_inv_pullbackSheafComposeIso_inv_apply`).
* `ψ^* i₂^*` of the slice isomorphism of the first step,
  `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso`, and then `ψ^*` of that of the
  second step
  (`SymplecticGeometry.IsNormalCoordinate.stalkFunctor_map_sliceOrientationSheafIso_hom`,
  with `TopCat.Sheaf.stalkPullbackIso_hom_naturality` for the pullbacks).
* The isomorphism `ψ^* (orientationSheaf k C₂ I₂) ≅ orientationSheaf k C I₂`,
  `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for `ψ`
  (`stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPullbackIsoOfIsLocalHomeomorph_symm`,
  through the stalk isomorphism `orientationSheafStalkIsoOfIsHomeomorph` of `φ`).

On stalks at a point of `C` in the manifold interior of `T`, the steps above follow the stalk
isomorphisms of
`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_eq_fstSlice_sndSlice`
(`OrientationSheaf/Slice/Trans/Stalk.lean`), in the order `F₁`, `F₂`, slice. So
`SymplecticGeometry.IsNormalCoordinate.stalkFunctor_map_twoStepSliceOrientationSheafIso_hom`
reads `twoStepSliceOrientationSheafIso` on such stalks through the stalk isomorphism
`IsNormalCoordinate.orientationSheafStalkEquiv` of `ν` itself, as
`IsNormalCoordinate.stalkFunctor_map_sliceOrientationSheafIso_hom` reads the slice isomorphism of
`ν` in one step. Its proof puts together the stalk lemmas of the steps above, the decomposition
`Module.Invertible.linearMapEquivOfEquivTensor_lTensor_assoc_rTensor_apply` on the side of
linear algebra.

Since both lemmas read the stalk maps through the same stalk isomorphism of `ν`, and a morphism
into an orientation sheaf is determined by its stalks at interior points
(`SymplecticGeometry.orientationSheaf_hom_ext`), the slice isomorphism of `ν` in one step equals
the two-step one:
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso_eq_twoStepSliceOrientationSheafIso`
is the transitivity law of the slice isomorphism of sheaves.

For a normal coordinate `μ : T → F` valued in a space that is not a product, a continuous linear
isomorphism `L : F ≃L[ℝ] F₁ × F₂` gives the normal coordinate `L ∘ μ` of `C`
(`SymplecticGeometry.IsNormalCoordinate.continuousLinearEquiv_comp`). Combining the transitivity
law for `L ∘ μ` with the comparison of the slice isomorphisms of `μ` and `L ∘ μ`
(`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso_continuousLinearEquiv_comp_hom`,
`OrientationSheaf/Slice/LinearEquiv.lean`) writes the slice isomorphism of `μ` as the
precomposition with the inverse identification of orientation lines along `L`, followed by the
two-step slice isomorphism of `L ∘ μ`
(`IsNormalCoordinate.sliceOrientationSheafIso_hom_eq_pre_comp_twoStepSliceOrientationSheafIso_hom`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3 (the
  compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps `ψ_IJ`,
  which needs a comparison of the orientation sheaf of the zero set of `s_(J∖I)` in `X_J^reg` over
  `X_I^reg`, a slice, with that of `X_J^reg` twisted by the orientation line of `E_(J∖I)`, here for
  a general slice; for `ψ_IJ ψ_JK = ψ_IK` it goes through a slice of a slice).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology Manifold TopologicalSpace Module
  TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

namespace IsNormalCoordinate

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T]
  {E₂ : Type w} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {F₁ : Type w} [NormedAddCommGroup F₁] {F₂ : Type w} [NormedAddCommGroup F₂]
  {ν : T → F₁ × F₂} {C : Set T} (h : IsNormalCoordinate I I₂ ν C)

/-- The inverse `ψ : C → C₂` of `IsNormalCoordinate.sndSliceHomeomorph`, followed by the
inclusions `C₂ → C₁ → T`, is the inclusion `C → T`. -/
theorem ofHom_sndSliceHomeomorph_symm_comp_subtypeVal :
    TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap ≫
        (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice) ≫
          TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice)) =
      TopCat.ofHom (ContinuousMap.subtypeVal C) := by
  ext x
  simp [sndSliceHomeomorph_symm_apply]

variable [FiniteDimensional ℝ E] [T2Space T] [FiniteDimensional ℝ E₂] [NormedSpace ℝ F₁]
  [FiniteDimensional ℝ F₁] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂] (k : Type w) [CommRing k]

/-- **The first step of the slice isomorphism through a slice of a slice.** Let `ν : T → F₁ × F₂`
be a normal coordinate of `C`, with the first slice `C₁`, the second slice `C₂ ⊆ C₁`, the inclusions
`i : C → T` and `i₂ : C₂ → C₁`, and `ψ : C → C₂` the inverse of
`IsNormalCoordinate.sndSliceHomeomorph`. This is the isomorphism of sheaves of `k`-modules on `C`

`Hom_k(k ⊗ o_(F₁ × F₂), i^* (orientationSheaf k T I)) ≅
  ψ^* Hom_k(k ⊗ o_F₂, i₂^* (orientationSheaf k C₁))`

made of the twist by `baseChangeOrientationModuleCrossIso k F₁ F₂`, the currying
`sheafComposeIhomTensorIso`, the composition of the pullbacks along `C → C₂ → C₁ → T`, the twists
moved past the pullbacks (`TopCat.Sheaf.pullbackSheafComposeIso`) and the slice isomorphism of the
first step pulled back to `C` and twisted by `k ⊗ o_F₂`
(`IsNormalCoordinate.twoStepSliceFstIso_def`). -/
def twoStepSliceFstIso :
    letI := h.chartedSpace
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule (F₁ × F₂))))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)) ≅
      (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).obj
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).obj
            (orientationSheaf k h.fstSlice (𝓘(ℝ, F₂).prod I₂)))) :=
  letI := h.chartedSpace
  letI := h.isNormalCoordinate_fstSlice.chartedSpace
  (sheafComposeMapIso _ (internalHom.mapIso (baseChangeOrientationModuleCrossIso k F₁ F₂).op :
      ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule (F₁ × F₂))) ≅
        ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁) ⊗
          ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))).app _ ≪≫
    (Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁))
      (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂))).app _ ≪≫
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))).mapIso
      ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))).mapIso
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).symm.app (orientationSheaf k T I) ≪≫
          (TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).mapIso
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).symm.app
              (orientationSheaf k T I))) ≪≫
        (TopCat.Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).symm.app _ ≪≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).mapIso
          ((TopCat.Sheaf.pullbackSheafComposeIso
              (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
              (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).symm.app _ ≪≫
            (TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).mapIso
              (h.isNormalCoordinate_fstSlice.sliceOrientationSheafIso k))) ≪≫
    (TopCat.Sheaf.pullbackSheafComposeIso
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))
      (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).symm.app _

theorem twoStepSliceFstIso_def :
    letI := h.chartedSpace
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    h.twoStepSliceFstIso k =
      (sheafComposeMapIso _ (internalHom.mapIso (baseChangeOrientationModuleCrossIso k F₁ F₂).op :
          ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule (F₁ × F₂))) ≅
            ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁) ⊗
              ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))).app _ ≪≫
        (Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁))
          (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂))).app _ ≪≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))).mapIso
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))).mapIso
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).symm.app
                (orientationSheaf k T I) ≪≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).mapIso
                ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).symm.app
                  (orientationSheaf k T I))) ≪≫
            (TopCat.Sheaf.pullbackSheafComposeIso
              (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).symm.app _ ≪≫
            (TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).mapIso
              ((TopCat.Sheaf.pullbackSheafComposeIso
                  (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
                  (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).symm.app _ ≪≫
                (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                  (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).mapIso
                  (h.isNormalCoordinate_fstSlice.sliceOrientationSheafIso k))) ≪≫
        (TopCat.Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).symm.app _ :=
  (rfl)

/-- The morphism of `twoStepSliceFstIso` is the composite of those of its steps: the
precomposition `MonoidalClosed.pre` with `baseChangeOrientationModuleCrossIso k F₁ F₂`, the
currying `sheafComposeIhomTensorIso`, the twisted inverses of the compositions of pullbacks, the
inverses of the comparisons `pullbackSheafComposeIso` and the pulled back slice isomorphism of the
first step. -/
theorem twoStepSliceFstIso_hom :
    letI := h.chartedSpace
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    (h.twoStepSliceFstIso k).hom =
      (sheafCompose_map _
          (MonoidalClosed.pre (baseChangeOrientationModuleCrossIso k F₁ F₂).hom)).app _ ≫
        (Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁))
          (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂))).hom.app _ ≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))).map
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))).map
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).inv.app
                (orientationSheaf k T I) ≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
                ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app
                  (orientationSheaf k T I))) ≫
            (TopCat.Sheaf.pullbackSheafComposeIso
              (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).inv.app _ ≫
            (TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
              ((TopCat.Sheaf.pullbackSheafComposeIso
                  (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
                  (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).inv.app _ ≫
                (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                  (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).map
                  (h.isNormalCoordinate_fstSlice.sliceOrientationSheafIso k).hom)) ≫
        (TopCat.Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).inv.app _ := by
  rw [twoStepSliceFstIso_def, Iso.trans_hom, Iso.app_hom, sheafComposeMapIso_hom]
  -- the remaining steps are the forward maps of the isomorphisms of the definition
  rfl

/-- The morphism of `twoStepSliceFstIso`, followed by the comparison `pullbackSheafComposeIso`
that moves the twist by `k ⊗ o_F₂` past `ψ^*`, is the precomposition `MonoidalClosed.pre` with
`baseChangeOrientationModuleCrossIso k F₁ F₂`, the currying `sheafComposeIhomTensorIso`, and,
twisted by `k ⊗ o_F₂`, the composition of the pullbacks, the inverses of the comparisons
`pullbackSheafComposeIso` along `ψ` and `i₂` for `k ⊗ o_F₁` and the pulled back slice isomorphism
of the first step. -/
theorem twoStepSliceFstIso_hom_comp_pullbackSheafComposeIso_hom :
    letI := h.chartedSpace
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    (h.twoStepSliceFstIso k).hom ≫
        (TopCat.Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).hom.app
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).obj
            (orientationSheaf k h.fstSlice (𝓘(ℝ, F₂).prod I₂))) =
      (sheafCompose_map _
          (MonoidalClosed.pre (baseChangeOrientationModuleCrossIso k F₁ F₂).hom)).app _ ≫
        (Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁))
          (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂))).hom.app _ ≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))).map
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))).map
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).inv.app
                (orientationSheaf k T I) ≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
                ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app
                  (orientationSheaf k T I))) ≫
            (TopCat.Sheaf.pullbackSheafComposeIso
              (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).inv.app _ ≫
            (TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
              ((TopCat.Sheaf.pullbackSheafComposeIso
                  (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
                  (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).inv.app _ ≫
                (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                  (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).map
                  (h.isNormalCoordinate_fstSlice.sliceOrientationSheafIso k).hom)) := by
  dsimp only
  rw [twoStepSliceFstIso_hom]
  -- `erw`: the objects in `twoStepSliceFstIso_hom` are written `(F ⋙ G).obj X`, which is
  -- `G.obj (F.obj X)` only by unfolding `Functor.comp`
  erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- **The slice isomorphism through a slice of a slice.** Let `ν : T → F₁ × F₂` be a normal
coordinate of `C`, cut out in two steps through the first slice `C₁` and the second slice `C₂`,
with `φ : C₂ ≃ₜ C` (`IsNormalCoordinate.sndSliceHomeomorph`). Then the pullback of
`orientationSheaf k T I` along the inclusion `C → T`, twisted by `Hom_k(k ⊗ o_(F₁ × F₂), -)`, is
isomorphic to `orientationSheaf k C I₂`, through the slice isomorphisms
`IsNormalCoordinate.sliceOrientationSheafIso` of the two steps.

It is the composite of the first step `IsNormalCoordinate.twoStepSliceFstIso` (the twist by
`baseChangeOrientationModuleCrossIso k F₁ F₂`, the currying `sheafComposeIhomTensorIso`, the
composition of the pullbacks along `C → C₂ → C₁ → T`, the twists moved past the pullbacks and the
slice isomorphism of the first slice pulled back to `C` and twisted by `k ⊗ o_F₂`), the slice
isomorphism of the second step pulled back to `C`, and the isomorphism
`orientationSheafPullbackIsoOfIsLocalHomeomorph` of the pullback along `φ⁻¹` of the orientation
sheaf of `C₂` with that of `C` (`IsNormalCoordinate.twoStepSliceOrientationSheafIso_def`). -/
def twoStepSliceOrientationSheafIso :
    letI := h.chartedSpace
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule (F₁ × F₂))))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)) ≅
      orientationSheaf k C I₂ :=
  letI := h.chartedSpace
  letI := h.isNormalCoordinate_fstSlice.chartedSpace
  letI := h.isNormalCoordinate_sndSlice.chartedSpace
  h.twoStepSliceFstIso k ≪≫
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
      (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).mapIso
      (h.isNormalCoordinate_sndSlice.sliceOrientationSheafIso k) ≪≫
    orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ I₂
      h.sndSliceHomeomorph.symm.toContinuousMap h.sndSliceHomeomorph.symm.isLocalHomeomorph

theorem twoStepSliceOrientationSheafIso_def :
    letI := h.chartedSpace
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    letI := h.isNormalCoordinate_sndSlice.chartedSpace
    h.twoStepSliceOrientationSheafIso k =
      h.twoStepSliceFstIso k ≪≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).mapIso
          (h.isNormalCoordinate_sndSlice.sliceOrientationSheafIso k) ≪≫
        orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ I₂
          h.sndSliceHomeomorph.symm.toContinuousMap h.sndSliceHomeomorph.symm.isLocalHomeomorph :=
  (rfl)

/-- The morphism of `twoStepSliceOrientationSheafIso` is the composite of those of its steps:
the first step `twoStepSliceFstIso`, the pulled back slice isomorphism of the second step, and
the isomorphism `ψ^* (orientationSheaf k C₂ I₂) ≅ orientationSheaf k C I₂` of
`orientationSheafPullbackIsoOfIsLocalHomeomorph` for `ψ = φ⁻¹`. -/
theorem twoStepSliceOrientationSheafIso_hom :
    letI := h.chartedSpace
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    letI := h.isNormalCoordinate_sndSlice.chartedSpace
    (h.twoStepSliceOrientationSheafIso k).hom =
      (h.twoStepSliceFstIso k).hom ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
          (h.isNormalCoordinate_sndSlice.sliceOrientationSheafIso k).hom ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ I₂
          h.sndSliceHomeomorph.symm.toContinuousMap
          h.sndSliceHomeomorph.symm.isLocalHomeomorph).hom :=
  (rfl)

omit [FiniteDimensional ℝ E] [T2Space T] [FiniteDimensional ℝ E₂] [NormedSpace ℝ F₁]
  [FiniteDimensional ℝ F₁] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂] in
/-- The point of the first slice that matches a point `y` of `C`, through
`IsNormalCoordinate.sndSliceHomeomorph` and the inclusion `C₂ → C₁`, is `y` in `T`. -/
theorem coe_subtypeVal_sndSliceHomeomorph_symm_apply (y : C) :
    ((TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)
      (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y) : h.fstSlice) : T) = y := by
  simp [sndSliceHomeomorph_symm_apply]

open TopCat.Sheaf in
omit [FiniteDimensional ℝ E] [T2Space T] [FiniteDimensional ℝ E₂] [NormedSpace ℝ F₁]
  [FiniteDimensional ℝ F₁] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂] in
/-- On stalks at `y`, the inverses of the compositions of pullbacks
`i^* ≅ ψ^* (i₁ ∘ i₂)^* ≅ ψ^* i₂^* i₁^*` of the first step of `twoStepSliceOrientationSheafIso`,
read through `TopCat.Sheaf.stalkPullbackIso`, are the identity of the stalk of `F` at `y`. -/
private theorem stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_trans
    (F : (TopCat.of T).Sheaf (ModuleCat.{w} k)) (y : C) :
    (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))
      F y).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) y).map
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).inv.app F ≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
                ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app F)).hom =
      eqToHom (congrArg F.presheaf.stalk
          (ConcreteCategory.congr_hom h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal y).symm) ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice)) F
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y))).hom ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))).obj F)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)).hom ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice)) ⋙
            TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).obj F)
          y).hom := by
  rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp,
    stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq_assoc,
    ← TopCat.Sheaf.stalkPullbackIso_hom_naturality,
    stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq_assoc _ _ rfl,
    eqToHom_refl, Category.id_comp]

omit [FiniteDimensional ℝ E₂] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁] [NormedSpace ℝ F₂]
  [FiniteDimensional ℝ F₂] in
/-- `stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_trans` for the
orientation sheaf of `T`, with the identifications of stalks inverted. -/
private theorem stalkFunctor_map_pullbackCompIsoOfEq_inv_trans_comp_stalkPullbackIso_inv (y : C) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) y).map
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).inv.app (orientationSheaf k T I) ≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
                ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app
                  (orientationSheaf k T I))).hom ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice)) ⋙
            TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).obj
              (orientationSheaf k T I)) y).inv ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))).obj (orientationSheaf k T I))
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)).inv ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))
          (orientationSheaf k T I) (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y))).inv =
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))
        (orientationSheaf k T I) y).inv ≫
        eqToHom (congrArg (orientationSheaf k T I).presheaf.stalk
          (ConcreteCategory.congr_hom h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal y).symm) := by
  -- the inverses cancelled by a computation with variable objects, since the objects of the two
  -- sides agree only up to unfolding `Functor.comp_obj` and the points of the stalks
  have key {V V' W X Y Z : ModuleCat.{w} k} (d : V ≅ W) (E : V ⟶ V') (A : W ⟶ X) (a : Y ≅ X)
      (b : Z ≅ Y) (c : V' ≅ Z) (e : d.hom ≫ A = E ≫ c.hom ≫ b.hom ≫ a.hom) :
      A ≫ a.inv ≫ b.inv ≫ c.inv = d.inv ≫ E := by
    rw [← cancel_epi d.hom, reassoc_of% e]; simp
  exact key _ _ _ _ _ _
    (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_trans h k
      (orientationSheaf k T I) y)

open TopCat.Sheaf in
omit [FiniteDimensional ℝ E₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂] in
/-- On stalks at `y`, read as linear maps from `k ⊗ o_F₁` through `stalkCompIso` and the
inverses of `stalkPullbackIso`, the twisted compositions of pullbacks and the comparisons
`pullbackSheafComposeIso` for `k ⊗ o_F₁` along `ψ` and `i₂` change nothing. -/
private theorem stalkFunctor_map_twistedPullbacks_comp_stalkCompIso_hom (y : C) :
    letI := h.chartedSpace
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) y).map
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))).map
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).inv.app
                (orientationSheaf k T I) ≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
                ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app
                  (orientationSheaf k T I))) ≫
            (TopCat.Sheaf.pullbackSheafComposeIso
              (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).inv.app _).hom ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap) _ y).inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)).map
        ((TopCat.Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).inv.app
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))).obj
              (orientationSheaf k T I))).hom ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)) _
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)).inv ≫
      (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
        (X := TopCat.of h.fstSlice) (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y))
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))).obj
            (orientationSheaf k T I)).presheaf).hom ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁))).map
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice)) (orientationSheaf k T I)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y))).inv =
      (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
          (X := TopCat.of C) y
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
              (orientationSheaf k T I)).presheaf).hom ≫
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁))).map
          ((TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I) y).inv ≫
            eqToHom (congrArg (orientationSheaf k T I).presheaf.stalk
              (ConcreteCategory.congr_hom h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal
                y).symm)) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc]
  -- `erw`: the sheaves in the composite agree with those of the stalk lemmas only up to
  -- unfolding `Functor.comp_obj` and `sheafCompose_obj_obj`, and so do the composites below
  erw [stalkFunctor_map_pullbackSheafComposeIso_inv_app_hom_comp_stalkPullbackIso_inv_assoc]
  erw [stalkFunctor_map_pullbackSheafComposeIso_inv_app_hom_comp_stalkPullbackIso_inv_assoc]
  erw [TopCat.Presheaf.stalkFunctor_map_sheafCompose_map_hom_comp_stalkCompIso_hom_assoc]
  congr 1
  erw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  exact stalkFunctor_map_pullbackCompIsoOfEq_inv_trans_comp_stalkPullbackIso_inv h k y

/-- On stalks at a point `y` of `C` in the manifold interior of `T`, the part of
`twoStepSliceFstIso` twisted by `k ⊗ o_F₂` sends a germ, read as a linear map
`k ⊗ o_F₁ → (orientationSheaf k T I)_y`, to the element that the stalk isomorphism of the first
slice attaches to it. -/
private theorem stalkPullbackIso_inv_stalkFunctor_map_twistedFstSliceIso_hom (y : C)
    (hyT : letI := h.chartedSpace; letI := h.isNormalCoordinate_fstSlice.chartedSpace
      ((TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y) : h.fstSlice) : T) ∈
        I.interior T)
    (hy : letI := h.chartedSpace; letI := h.isNormalCoordinate_fstSlice.chartedSpace
      TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y) ∈
        (𝓘(ℝ, F₂).prod I₂).interior h.fstSlice)
    (t : letI := h.chartedSpace
      ↑(TopCat.Presheaf.stalk (X := TopCat.of C)
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj (orientationSheaf k T I))).obj y)) :
    letI := h.chartedSpace
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))
        (orientationSheaf k h.fstSlice (𝓘(ℝ, F₂).prod I₂))
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)).inv
      ((TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).obj
          (orientationSheaf k h.fstSlice (𝓘(ℝ, F₂).prod I₂))) y).inv
      ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) y).map
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))).map
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).inv.app
                (orientationSheaf k T I) ≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
                ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app
                  (orientationSheaf k T I))) ≫
            (TopCat.Sheaf.pullbackSheafComposeIso
              (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).inv.app _ ≫
            (TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
              ((TopCat.Sheaf.pullbackSheafComposeIso
                  (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
                  (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).inv.app _ ≫
                (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                  (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).map
                  (h.isNormalCoordinate_fstSlice.sliceOrientationSheafIso k).hom)).hom t)) =
      Module.Invertible.linearMapEquivOfEquivTensor
        (h.isNormalCoordinate_fstSlice.orientationSheafStalkEquiv k
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)
            (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)) hyT hy)
        (((TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
            (X := TopCat.of C) y
            ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
                (orientationSheaf k T I)).presheaf).hom t ≫
          (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I) y).inv ≫
          eqToHom (congrArg (orientationSheaf k T I).presheaf.stalk
          (ConcreteCategory.congr_hom h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal
            y).symm)).hom) := by
  let := h.chartedSpace
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  have hM1 :
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) y).map
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))).map
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).inv.app
                (orientationSheaf k T I) ≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
                ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app
                  (orientationSheaf k T I))) ≫
            (TopCat.Sheaf.pullbackSheafComposeIso
              (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).inv.app _ ≫
            (TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
              ((TopCat.Sheaf.pullbackSheafComposeIso
                  (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
                  (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).inv.app _ ≫
                (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                  (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).map
                  (h.isNormalCoordinate_fstSlice.sliceOrientationSheafIso k).hom)).hom ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap) _ y).inv ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)) _
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)).inv =
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) y).map
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))).map
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).inv.app
                (orientationSheaf k T I) ≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
                ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app
                  (orientationSheaf k T I))) ≫
            (TopCat.Sheaf.pullbackSheafComposeIso
              (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).inv.app _).hom ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap) _ y).inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)).map
        ((TopCat.Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).inv.app
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))).obj
              (orientationSheaf k T I))).hom ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)) _
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)).inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)
            (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y))).map
        (h.isNormalCoordinate_fstSlice.sliceOrientationSheafIso k).hom.hom := by
    simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc]
    -- `erw`: the pulled back sheaves agree with those of the lemma up to `Functor.comp_obj`
    erw [TopCat.Sheaf.stalkPullbackIso_inv_naturality_assoc,
      TopCat.Sheaf.stalkPullbackIso_inv_naturality_assoc,
      TopCat.Sheaf.stalkPullbackIso_inv_naturality]
  refine (ConcreteCategory.congr_hom hM1 t).trans
    ((h.isNormalCoordinate_fstSlice.stalkFunctor_map_sliceOrientationSheafIso_hom k ⟨_, hy⟩
      _).trans
      (congrArg _ (congrArg ModuleCat.Hom.hom ?_)))
  exact ConcreteCategory.congr_hom
    (stalkFunctor_map_twistedPullbacks_comp_stalkCompIso_hom h k y) t

/-- **The first step of the slice isomorphism through a slice of a slice, on stalks.** At a point
`y` of `C` in the manifold interior of `T`, read a germ of
`Hom_k(k ⊗ o_(F₁ × F₂), i^* (orientationSheaf k T I))` at `y` as a linear map
`f : k ⊗ o_(F₁ × F₂) → (orientationSheaf k T I)_y`, through `TopCat.Presheaf.stalkCompIso` and
the inverse of `TopCat.Sheaf.stalkPullbackIso`, and read its image under `twoStepSliceFstIso`
as a linear map `k ⊗ o_F₂ → (orientationSheaf k C₁)_{x₁}` in the same way, along `ψ` and then
along the inclusion `C₂ → C₁`, where `x₁ = i₂ (ψ y)` is the point of `C₁` that matches `y`.
That map sends `l₂` to the element that the stalk isomorphism of the first slice at `x₁`,
`orientationSheafStalkEquiv` of `isNormalCoordinate_fstSlice` with the factor `k ⊗ o_F₁`
cancelled (`Module.Invertible.linearMapEquivOfEquivTensor`), attaches to
`l₁ ↦ f (c (l₁ ⊗ l₂))`, where `c = baseChangeOrientationModuleCrossEquiv k F₁ F₂` and the value of
`f` is moved from the stalk at `y` to the stalk at the equal point `x₁` of `T` by `eqToHom`
(the two points agree only propositionally, through
`IsNormalCoordinate.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal`). In the notation of
`Module.Invertible.linearMapEquivOfEquivTensor_lTensor_assoc_rTensor_apply`, the right side is
its `g` for `e₁` the stalk isomorphism of the first slice. -/
theorem stalkCompIso_hom_stalkPullbackIso_inv_stalkFunctor_map_twoStepSliceFstIso_hom (y : C)
    (hy : (y : T) ∈ I.interior T)
    (s : letI := h.chartedSpace
      ↑(TopCat.Presheaf.stalk (X := TopCat.of C)
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule (F₁ × F₂))))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj (orientationSheaf k T I))).obj y)) :
    letI := h.chartedSpace
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    ((TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).obj
          (orientationSheaf k h.fstSlice (𝓘(ℝ, F₂).prod I₂))).presheaf).hom
        ((TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap) _ y).inv
          ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) y).map
            (h.twoStepSliceFstIso k).hom.hom s)) ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))
        (orientationSheaf k h.fstSlice (𝓘(ℝ, F₂).prod I₂))
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)).inv).hom =
      (Module.Invertible.linearMapEquivOfEquivTensor
          (h.isNormalCoordinate_fstSlice.orientationSheafStalkEquiv k
            (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y))
            ((h.coe_subtypeVal_sndSliceHomeomorph_symm_apply y).symm ▸ hy)
            ((h.isNormalCoordinate_fstSlice.mem_interior_iff _).2
              ((h.coe_subtypeVal_sndSliceHomeomorph_symm_apply y).symm ▸ hy)))).toLinearMap ∘ₗ
        (TensorProduct.curry
          ((((TopCat.Presheaf.stalkCompIso
              (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule (F₁ × F₂)))) (X := TopCat.of C) y
              ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
                  (orientationSheaf k T I)).presheaf).hom s ≫
            (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I) y).inv ≫
            eqToHom (congrArg (orientationSheaf k T I).presheaf.stalk
              (ConcreteCategory.congr_hom h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal
                y).symm)).hom) ∘ₗ
            (baseChangeOrientationModuleCrossEquiv k F₁ F₂).toLinearMap)).flip := by
  let := h.chartedSpace
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  refine LinearMap.ext fun l₂ ↦ ?_
  rw [twoStepSliceFstIso_hom]
  -- `erw` here and below: the sheaves of the steps agree with those of
  -- `TopCat.Sheaf.stalkFunctor_map_comp_hom_apply`, of the stalk lemma for `ihom` of
  -- `pullbackSheafComposeIso` and of the lemma of the first slice only up to unfolding
  -- `Functor.comp_obj` and `sheafCompose_obj_obj`
  erw [TopCat.Sheaf.stalkFunctor_map_comp_hom_apply, TopCat.Sheaf.stalkFunctor_map_comp_hom_apply,
    TopCat.Sheaf.stalkFunctor_map_comp_hom_apply]
  erw [ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [TopCat.Sheaf.stalkCompIso_ihom_stalkPullbackIso_inv_pullbackSheafComposeIso_inv_apply]
  -- the first slice, through the pullbacks
  erw [stalkPullbackIso_inv_stalkFunctor_map_twistedFstSliceIso_hom h k y]
  refine congrArg _ (LinearMap.ext fun l₁ ↦ ?_)
  refine congrArg (ConcreteCategory.hom ((TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
    (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I) y).inv ≫
    eqToHom (congrArg (orientationSheaf k T I).presheaf.stalk
      (ConcreteCategory.congr_hom h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal y).symm))) ?_
  -- the twist by `baseChangeOrientationModuleCrossIso`, then the currying
  refine (TopCat.Presheaf.stalkCompIso_hom_stalkFunctor_map_sheafComposeIhomTensorIso_hom_apply_pre
    (X := TopCat.of C) y (baseChangeOrientationModuleCrossIso k F₁ F₂).hom
    ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
      (orientationSheaf k T I)) s l₁ l₂).trans ?_
  rw [baseChangeOrientationModuleCrossIso_hom_hom, TensorProduct.mk_apply,
    LinearEquiv.coe_toLinearMap]
  -- `rfl`: the two sides apply the same morphism, through `ModuleCat.Hom.hom` and its field `hom'`
  rfl


/-- A step of `stalkFunctor_map_twoStepSliceOrientationSheafIso_hom`: the point `ψ y` of the
second slice equals `⟨⟨y, _⟩, _⟩` only propositionally, and the charts of the second slice that
`twoStepSliceOrientationSheafIso` and `orientationSheafStalkEquiv_eq_fstSlice_sndSlice` use agree
only through `sndSliceChartedSpace_def`, so the two sides of that lemma are compared here for a
variable point and variable charts. -/
private theorem stalkIso_linearMapEquivOfEquivTensor_sndSlice_congr (y : C)
    (hy : (y : T) ∈ I.interior T)
    (s : letI := h.chartedSpace
      ↑(TopCat.Presheaf.stalk (X := TopCat.of C)
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule (F₁ × F₂))))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj (orientationSheaf k T I))).obj y)) :
    letI := h.chartedSpace
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    ∀ (inst : ChartedSpace H₂ h.sndSlice)
      (_ : h.isNormalCoordinate_sndSlice.chartedSpace = inst) (z : h.sndSlice)
      (_ : z = ⟨⟨y, h.subset_fstSlice y.property⟩, h.mem_sndSlice_iff.2 y.property⟩)
      (p : h.sndSliceHomeomorph z = y)
      (r : (y : T) = ((ContinuousMap.subtypeVal h.sndSlice z : h.fstSlice) : T))
      (hz₁ : (z : h.fstSlice) ∈ (𝓘(ℝ, F₂).prod I₂).interior h.fstSlice)
      (hz₂ : letI := h.isNormalCoordinate_sndSlice.chartedSpace; z ∈ I₂.interior h.sndSlice)
      (hz₃ : ((ContinuousMap.subtypeVal h.sndSlice z : h.fstSlice) : T) ∈ I.interior T)
      (hz₄ : ContinuousMap.subtypeVal h.sndSlice z ∈ (𝓘(ℝ, F₂).prod I₂).interior h.fstSlice)
      (q₁ : ((⟨⟨y, h.subset_fstSlice y.property⟩, h.mem_sndSlice_iff.2 y.property⟩ : h.sndSlice) :
        h.fstSlice) ∈ (𝓘(ℝ, F₂).prod I₂).interior h.fstSlice)
      (q₂ : (⟨⟨y, h.subset_fstSlice y.property⟩, h.mem_sndSlice_iff.2 y.property⟩ : h.sndSlice) ∈
        @ModelWithCorners.interior _ _ _ _ _ _ _ I₂ h.sndSlice _ inst),
      letI := h.isNormalCoordinate_sndSlice.chartedSpace
      (ConcreteCategory.hom
          ((orientationSheafStalkIsoOfIsHomeomorph k I₂ I₂ h.sndSliceHomeomorph.toContinuousMap
            h.sndSliceHomeomorph.isHomeomorph z).hom ≫
            eqToHom (congrArg (orientationSheaf k C I₂).presheaf.stalk p)))
        (Module.Invertible.linearMapEquivOfEquivTensor
          (h.isNormalCoordinate_sndSlice.orientationSheafStalkEquiv k z hz₁ hz₂)
          ((Module.Invertible.linearMapEquivOfEquivTensor
              (h.isNormalCoordinate_fstSlice.orientationSheafStalkEquiv k
                (ContinuousMap.subtypeVal h.sndSlice z) hz₃ hz₄)).toLinearMap ∘ₗ
            (TensorProduct.curry
              ((((TopCat.Presheaf.stalkCompIso
                  (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule (F₁ × F₂)))) (X := TopCat.of C) y
                  ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                    (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
                      (orientationSheaf k T I)).presheaf).hom s ≫
                (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
                  (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I) y).inv ≫
                eqToHom (congrArg (orientationSheaf k T I).presheaf.stalk r)).hom) ∘ₗ
                (baseChangeOrientationModuleCrossEquiv k F₁ F₂).toLinearMap)).flip)) =
      letI := inst
      (ConcreteCategory.hom
          ((orientationSheafStalkIsoOfIsHomeomorph k I₂ I₂ h.sndSliceHomeomorph.toContinuousMap
            h.sndSliceHomeomorph.isHomeomorph
              ⟨⟨y, h.subset_fstSlice y.property⟩, h.mem_sndSlice_iff.2 y.property⟩).hom ≫
            eqToHom (congrArg (orientationSheaf k C I₂).presheaf.stalk
              (h.sndSliceHomeomorph_apply _))))
        (Module.Invertible.linearMapEquivOfEquivTensor
          (h.isNormalCoordinate_sndSlice.orientationSheafStalkEquiv k
            ⟨⟨y, h.subset_fstSlice y.property⟩, h.mem_sndSlice_iff.2 y.property⟩ q₁ q₂)
          ((Module.Invertible.linearMapEquivOfEquivTensor
              (h.isNormalCoordinate_fstSlice.orientationSheafStalkEquiv k
                ⟨y, h.subset_fstSlice y.property⟩ hy
                ((h.isNormalCoordinate_fstSlice.mem_interior_iff _).2 hy))).toLinearMap ∘ₗ
            (TensorProduct.curry
              ((((TopCat.Presheaf.stalkCompIso
                  (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule (F₁ × F₂)))) (X := TopCat.of C) y
                  ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                    (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
                      (orientationSheaf k T I)).presheaf).hom s ≫
                (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
                  (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I)
                  y).inv).hom) ∘ₗ
                (baseChangeOrientationModuleCrossEquiv k F₁ F₂).toLinearMap)).flip)) := by
  intro _ hinst _ hz _ _ _ _ _ _ _ _
  subst hinst hz
  -- `rfl`: once the point and the charts are replaced, the two sides differ only by the
  -- projections of a pair and by `eqToHom`s of equalities of the same stalk
  rfl

/-- **The slice isomorphism through a slice of a slice, on stalks.** At a point `y` of `C` in the
manifold interior of `T`, read a germ of `Hom_k(k ⊗ o_(F₁ × F₂), i^* (orientationSheaf k T I))` at
`y` as a linear map `k ⊗ o_(F₁ × F₂) → (orientationSheaf k T I)_y`, through
`TopCat.Presheaf.stalkCompIso` and the inverse of `TopCat.Sheaf.stalkPullbackIso`. Then
`twoStepSliceOrientationSheafIso` sends it to the element of `(orientationSheaf k C I₂)_y` that
`Module.Invertible.linearMapEquivOfEquivTensor` attaches to that map through the stalk
isomorphism `IsNormalCoordinate.orientationSheafStalkEquiv` of `ν` at `y`, as
`IsNormalCoordinate.stalkFunctor_map_sliceOrientationSheafIso_hom` says of the slice isomorphism
`IsNormalCoordinate.sliceOrientationSheafIso` of `ν` in one step. -/
theorem stalkFunctor_map_twoStepSliceOrientationSheafIso_hom (y : C)
    (hy : (y : T) ∈ I.interior T)
    (s : letI := h.chartedSpace
      ↑(TopCat.Presheaf.stalk (X := TopCat.of C)
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule (F₁ × F₂))))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj (orientationSheaf k T I))).obj y)) :
    letI := h.chartedSpace
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) y).map
        (h.twoStepSliceOrientationSheafIso k).hom.hom s =
      Module.Invertible.linearMapEquivOfEquivTensor
        (h.orientationSheafStalkEquiv k y hy ((h.mem_interior_iff y).2 hy))
        (((TopCat.Presheaf.stalkCompIso
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule (F₁ × F₂)))) (X := TopCat.of C) y
            ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
                (orientationSheaf k T I)).presheaf).hom s ≫
          (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I) y).inv).hom) := by
  let := h.chartedSpace
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  let := h.isNormalCoordinate_sndSlice.chartedSpace
  refine Eq.trans ?_ (congrArg (fun e ↦ Module.Invertible.linearMapEquivOfEquivTensor e _)
    (h.orientationSheafStalkEquiv_eq_fstSlice_sndSlice k y hy)).symm
  refine Eq.trans ?_
    (Module.Invertible.linearMapEquivOfEquivTensor_lTensor_assoc_rTensor_apply _ _ _ _).symm
  refine Eq.trans ?_
    (Module.Invertible.linearMapEquivOfEquivTensor_trans_lTensor _ _ _).symm
  rw [twoStepSliceOrientationSheafIso_hom]
  rw [TopCat.Sheaf.stalkFunctor_map_comp_hom_apply, TopCat.Sheaf.stalkFunctor_map_comp_hom_apply]
  set t := (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) y).map
    (h.twoStepSliceFstIso k).hom.hom s with ht
  have hhead := h.stalkCompIso_hom_stalkPullbackIso_inv_stalkFunctor_map_twoStepSliceFstIso_hom k
    y hy s
  rw [← ht] at hhead
  rw [← Iso.inv_hom_id_apply (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
    (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap) _ y) t]
  have hB := fun z ↦ ConcreteCategory.congr_hom (TopCat.Sheaf.stalkPullbackIso_hom_naturality
    (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)
    (h.isNormalCoordinate_sndSlice.sliceOrientationSheafIso k).hom y) z
  simp only [ConcreteCategory.comp_apply] at hB
  rw [← hB]
  -- the last step on stalks, read through `orientationSheafStalkIsoOfIsHomeomorph`
  have hCD := fun z ↦ ConcreteCategory.congr_hom
    (stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPullbackIsoOfIsLocalHomeomorph_symm
      k I₂ I₂ h.sndSliceHomeomorph y) z
  simp only [ConcreteCategory.comp_apply,
    orientationSheafStalkIsoOfHomeomorph_eq_orientationSheafStalkIsoOfIsHomeomorph] at hCD
  rw [hCD]
  -- `erw` here and below: the sheaves of the steps agree with those of the stalk lemmas only up to
  -- unfolding `Functor.comp_obj` and `sheafCompose_obj_obj`
  erw [h.isNormalCoordinate_sndSlice.stalkFunctor_map_sliceOrientationSheafIso_hom k
      ⟨h.sndSliceHomeomorph.symm y,
        (h.isNormalCoordinate_sndSlice.mem_interior_iff _).2
          ((h.isNormalCoordinate_fstSlice.mem_interior_iff _).2
            (by simpa [sndSliceHomeomorph_symm_apply] using hy))⟩]
  erw [hhead]
  rw [Iso.toLinearEquiv_apply, Iso.trans_hom, eqToIso.hom]
  dsimp only [TopCat.hom_ofHom, Homeomorph.coe_toContinuousMap]
  exact stalkIso_linearMapEquivOfEquivTensor_sndSlice_congr h k y hy s _
    h.sndSliceChartedSpace_def.symm _ (h.sndSliceHomeomorph_symm_apply y)
    (h.sndSliceHomeomorph.apply_symm_apply y) (by simp [sndSliceHomeomorph_symm_apply]) _ _ _ _ _ _

/-- **Transitivity of the slice isomorphism of sheaves.** Let `ν : T → F₁ × F₂` be a normal
coordinate of `C`. The slice isomorphism `IsNormalCoordinate.sliceOrientationSheafIso` of `ν` in
one step is the composite `twoStepSliceOrientationSheafIso` of the slice isomorphisms of the
first slice `C₁` and of the second slice `C₂ ⊆ C₁`, with the twists curried, the pullbacks
composed and the orientation sheaf of `C₂` pulled back along the inverse of
`IsNormalCoordinate.sndSliceHomeomorph`.

Both are morphisms into an orientation sheaf, so by `orientationSheaf_hom_ext` it is enough to
compare them on stalks at the points of the manifold interior of `C`, and there
`stalkFunctor_map_sliceOrientationSheafIso_hom` and
`stalkFunctor_map_twoStepSliceOrientationSheafIso_hom` read both through the same stalk
isomorphism `IsNormalCoordinate.orientationSheafStalkEquiv` of `ν`. -/
theorem sliceOrientationSheafIso_eq_twoStepSliceOrientationSheafIso :
    letI := h.chartedSpace
    h.sliceOrientationSheafIso k = h.twoStepSliceOrientationSheafIso k := by
  let := h.chartedSpace
  refine Iso.ext (orientationSheaf_hom_ext k C I₂ fun y ↦ ?_)
  ext s
  rw [stalkFunctor_map_sliceOrientationSheafIso_hom,
    stalkFunctor_map_twoStepSliceOrientationSheafIso_hom h k y
      ((h.mem_interior_iff _).1 y.property)]

section ContinuousLinearEquiv

variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {μ : T → F} (hμ : IsNormalCoordinate I I₂ μ C) (L : F ≃L[ℝ] F₁ × F₂)

/-- **The slice isomorphism of sheaves in two steps after a linear change of the normal
coordinate.** Let `μ : T → F` be a normal coordinate of `C` and `L : F ≃L[ℝ] F₁ × F₂`, so that
`L ∘ μ` is a normal coordinate of `C` valued in a product
(`SymplecticGeometry.IsNormalCoordinate.continuousLinearEquiv_comp`). Write `Λ = k ⊗ o_F`,
`Λ' = k ⊗ o_(F₁ × F₂)` and `M : Λ ≃ Λ'` for the base change to `k` of the identification of the
orientation lines along `L` (`LinearEquiv.orientationModuleEquiv`). Then the slice isomorphism of
`μ` is the precomposition with `M⁻¹` on the twist, `Hom(Λ, -) → Hom(Λ', -)`, followed by the
two-step slice isomorphism `IsNormalCoordinate.twoStepSliceOrientationSheafIso` of `L ∘ μ` and by
the equality of the orientation sheaves of `C` for the charts `IsNormalCoordinate.chartedSpace` of
`L ∘ μ` and of `μ`, which have the same manifold interior (`orientationSheaf_eq_of_interior_eq`).
-/
theorem sliceOrientationSheafIso_hom_eq_pre_comp_twoStepSliceOrientationSheafIso_hom :
    letI := hμ.chartedSpace
    (hμ.sliceOrientationSheafIso k).hom =
      (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap))).app
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj (orientationSheaf k T I)) ≫
        ((hμ.continuousLinearEquiv_comp L).twoStepSliceOrientationSheafIso k).hom ≫
        eqToHom (orientationSheaf_eq_of_interior_eq k I₂
          (hμ.continuousLinearEquiv_comp L).chartedSpace hμ.chartedSpace
          ((hμ.continuousLinearEquiv_comp L).interior_eq.trans hμ.interior_eq.symm)) := by
  let := hμ.chartedSpace
  rw [← sliceOrientationSheafIso_eq_twoStepSliceOrientationSheafIso,
    sliceOrientationSheafIso_continuousLinearEquiv_comp_hom, ← NatTrans.comp_app_assoc,
    ← sheafCompose_comp, ← MonoidalClosed.pre_map, ← ModuleCat.ofHom_comp]
  rw [LinearEquiv.symm_comp, ModuleCat.ofHom_id, MonoidalClosed.pre_id, sheafCompose_id,
    NatTrans.id_app, Category.id_comp]

end ContinuousLinearEquiv

end IsNormalCoordinate

end SymplecticGeometry

end
