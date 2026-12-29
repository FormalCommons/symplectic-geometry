/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetUnion.Orientation
public import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.HalfSpaceOrSelf
import SymplecticGeometry.Topology.Sheaves.Pullback.Prism

/-!
# The slice comparisons of a union of atlases with boundary on its summands

Let `𝒜₁` and `𝒜₂` be implicit atlases with boundary indexed by the same set `A`, and
`𝒜₁.union 𝒜₂` their union. For finite `I ⊆ J`, the slice `C₁` of the regular locus `X₁_J^reg` of
`𝒜₁` over `X₁_I^reg` is the preimage of the slice `C` of the union under the open embedding
`X₁_J^reg → X_J^reg`, and the inclusion `j_C : C₁ → C`
(`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceInl`) commutes with the footprint maps of the
slices. This file shows that the slice comparisons of orientation sheaves of the union and of
`𝒜₁` correspond under `j_C` and the comparisons `regLocusInlOrientationIso` of the orientation
sheaves of the regular loci:

* `pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusInlOrientationIso`, for
  `regLocusSliceNormalOrientationIso` on the slices of the regular loci;
* `pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetInlOrientationIso`, for
  `regZeroSetSliceNormalOrientationIso` over the regular zeros, with the comparisons
  `regZeroSetInlOrientationIso` of the orientation sheaves of the regular zero sets; it is the
  restriction of the first statement, by
  `TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm`.

The same holds for `𝒜₂`, with names containing `Inr`. The union and `𝒜₁` have the same
obstruction spaces and their normal coordinates `s_(J∖I)` agree on the first summand
(`TauCeti.ImplicitAtlas.kuranishiSdiff_unionKuranishi_inl`), so, unlike the relabelling of
`SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Relabel` and
`SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.ZeroSetRelabel`, whose proofs
these follow, no identification of twisting lines enters. Where those files use a homeomorphism
of the slices, these use the open embedding `j_C`: the slice isomorphism is compared along it by
`IsNormalCoordinate.pullback_map_sliceOrientationSheafIso_comp_ofEq_of_eq_preimage`,
and the comparisons of orientation sheaves around the square of footprint maps by
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_comm`.
The regular loci of the union and of `𝒜₁` are charted on models whose dimensions are equal by
`regLocusDim_eq_regLocusDim` but not by unfolding, which is why those two statements are needed in
their forms for `HalfSpaceOrSelf` of equal dimensions.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps
  `ψ_IJ`) and §5.2 (the disjoint union property).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T₁ T₂ : Finset A → Type w} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₁ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₁ I ≃ₜ T₁ I)}
  {act₂ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₂ I ≃ₜ T₂ I)}
  {X₁ X₂ : Type w} [TopologicalSpace X₁] [TopologicalSpace X₂] {bd₁ : Set X₁} {bd₂ : Set X₂}
  {d : ℤ} (𝒜₁ : ImplicitAtlasWithBoundary Γ E ρ T₁ act₁ X₁ bd₁ d)
  (𝒜₂ : ImplicitAtlasWithBoundary Γ E ρ T₂ act₂ X₂ bd₂ d) (k : Type w) [CommRing k]

/-- **The slice comparison on the slices of the regular loci of a union, on the first
summand.** For `I ⊆ J`, let `C` be the slice of the regular locus `X_J^reg` of the union over
`X_I^reg`, `C₁` that of `X₁_J^reg` over `X₁_I^reg`, `j_C : C₁ → C` the inclusion
`regLocusSliceInl`, `i`, `i₁` the inclusions of `C`, `C₁` in the regular loci, and `ψ_C`, `ψ_C₁`
the footprint maps of the slices. Write `R_I`, `R_J` for the comparisons
`regLocusInlOrientationIso` of the orientation sheaves of the regular loci at `I` and `J`. Two
morphisms from `j_C^* Hom(k ⊗ o(E_(J∖I)), i^* o_(X_J^reg))` to `ψ_C₁^* o_(X₁_I^reg)` agree:

* `j_C^*` of `regLocusSliceNormalOrientationIso` of the union, then the identification
  `j_C^* ψ_C^* ≅ ψ_C₁^* (X₁_I^reg → X_I^reg)^*` of `TopCat.Sheaf.pullbackCompIsoOfComm` for the
  square of the footprint maps, then `ψ_C₁^*` of `R_I`;
* the twist moved past `j_C^*`, then the twist of the identification
  `j_C^* i^* ≅ i₁^* (X₁_J^reg → X_J^reg)^*` followed by `i₁^*` of `R_J`, then
  `regLocusSliceNormalOrientationIso` of `𝒜₁`.

The twisting line `k ⊗ o(E_(J∖I))` is the same for the union and for `𝒜₁`, and the normal
coordinate `s_(J∖I)` of the union restricts to that of `𝒜₁` (`kuranishiSdiff_unionKuranishi_inl`),
so no comparison of orientation lines enters. -/
theorem pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusInlOrientationIso
    {I J : Finset A} (h : I ⊆ J) :
    letI := (𝒜₁.union 𝒜₂).regLocusChartedSpace J
    letI := (𝒜₁.union 𝒜₂).regLocusChartedSpace I
    letI := 𝒜₁.regLocusChartedSpace J
    letI := 𝒜₁.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜₁.regLocusSliceInl 𝒜₂ h))).map
        ((𝒜₁.union 𝒜₂).regLocusSliceNormalOrientationIso k h).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (𝒜₁.ofHom_regLocusSliceInl_comp_regLocusSliceFootprint 𝒜₂ h)).hom.app
        (orientationSheaf k ((𝒜₁.union 𝒜₂).regLocus I)
          (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I))) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜₁.regLocusSliceFootprint h))).map
        (𝒜₁.regLocusInlOrientationIso 𝒜₂ k I).hom =
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (ofHom (𝒜₁.regLocusSliceInl 𝒜₂ h))).hom.app
        ((Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.subtypeVal ((𝒜₁.union 𝒜₂).regLocusSlice h)))).obj
          (orientationSheaf k ((𝒜₁.union 𝒜₂).regLocus J)
            (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim J)))) ≫
      (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (𝒜₁.ofHom_regLocusSliceInl_comp_subtypeVal 𝒜₂ h)).hom.app
            (orientationSheaf k ((𝒜₁.union 𝒜₂).regLocus J)
              (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim J))) ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := ofHom (ContinuousMap.subtypeVal (𝒜₁.regLocusSlice h)))
            (g := ofHom (𝒜₁.regLocusInl 𝒜₂ J)) rfl).inv.app
            (orientationSheaf k ((𝒜₁.union 𝒜₂).regLocus J)
              (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim J))) ≫
          (Sheaf.pullback (ModuleCat.{w} k)
            (ofHom (ContinuousMap.subtypeVal (𝒜₁.regLocusSlice h)))).map
            (𝒜₁.regLocusInlOrientationIso 𝒜₂ k J).hom) ≫
      (𝒜₁.regLocusSliceNormalOrientationIso k h).hom := by
  let := (𝒜₁.union 𝒜₂).regLocusChartedSpace J
  let := (𝒜₁.union 𝒜₂).regLocusChartedSpace I
  let := 𝒜₁.regLocusChartedSpace J
  let := 𝒜₁.regLocusChartedSpace I
  have hC := (𝒜₁.union 𝒜₂).isNormalCoordinate_regLocusSlice h
  have hC₁ := 𝒜₁.isNormalCoordinate_regLocusSlice h
  let := hC.chartedSpace
  let := hC₁.chartedSpace
  -- the slice isomorphisms of the union and of `𝒜₁`, compared along `X₁_J^reg → X_J^reg`
  have hsl := hC.pullback_map_sliceOrientationSheafIso_comp_ofEq_of_eq_preimage k
    ((𝒜₁.union 𝒜₂).regLocusDim_eq_regLocusDim 𝒜₁ J)
    ((𝒜₁.union 𝒜₂).regLocusDim_eq_regLocusDim 𝒜₁ I)
    (𝒜₁.isOpenEmbedding_regLocusInl 𝒜₂ J).isLocalHomeomorph
    (𝒜₁.preimage_regLocusInl_regLocusSlice 𝒜₂ h).symm
    (funext fun y ↦ by
      rw [Function.comp_apply, coe_regLocusInl_apply]
      rw [kuranishi_union]
      exact ImplicitAtlas.kuranishiSdiff_unionKuranishi_inl (s₁ := 𝒜₁.kuranishi)
        (s₂ := 𝒜₂.kuranishi) I J (y : T₁ J))
    hC₁
    (𝒜₁.isOpenEmbedding_regLocusSliceInl 𝒜₂ h).isLocalHomeomorph
    (ContinuousMap.ext fun y ↦ 𝒜₁.coe_regLocusSliceInl_apply 𝒜₂ h y)
  -- the comparisons of orientation sheaves around the square of the footprint maps
  have hsq := orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_comm k
    ((𝒜₁.union 𝒜₂).regLocusDim_eq_regLocusDim 𝒜₁ I)
    ((𝒜₁.union 𝒜₂).regLocusDim_eq_regLocusDim 𝒜₁ I) rfl rfl
    (𝒜₁.regLocusSliceInl 𝒜₂ h) ((𝒜₁.union 𝒜₂).regLocusSliceFootprint h)
    (𝒜₁.regLocusSliceFootprint h) (𝒜₁.regLocusInl 𝒜₂ I)
    (𝒜₁.isOpenEmbedding_regLocusSliceInl 𝒜₂ h).isLocalHomeomorph
    ((𝒜₁.union 𝒜₂).isLocalHomeomorph_regLocusSliceFootprint h)
    (𝒜₁.isLocalHomeomorph_regLocusSliceFootprint h)
    (𝒜₁.isOpenEmbedding_regLocusInl 𝒜₂ I).isLocalHomeomorph
    (ConcreteCategory.congr_hom (𝒜₁.ofHom_regLocusSliceInl_comp_regLocusSliceFootprint 𝒜₂ h))
  rw [regLocusSliceNormalOrientationIso_hom, regLocusSliceNormalOrientationIso_hom,
    regLocusInlOrientationIso_def, regLocusInlOrientationIso_def,
    regLocusOrientationPullbackIso_def, regLocusOrientationPullbackIso_def,
    ← cancel_mono (orientationSheafPullbackIsoOfIsLocalHomeomorph k
      (modelWithCornersHalfSpaceOrSelf (𝒜₁.regLocusDim I))
      (modelWithCornersHalfSpaceOrSelf (𝒜₁.regLocusDim I)) _
      (𝒜₁.isLocalHomeomorph_regLocusSliceFootprint h)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_rfl] at hsq
  -- the square turns the comparisons along `ψ_C` and `R_I` into the one along `j_C`
  rw [← hsq, ← Functor.map_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact hsl

/-- **The slice comparison over the regular zeros of a union, on the first summand.** For
`I ⊆ J`, let `W` be the part of the regular zero set `Z_J` of the union over `X_I^reg`, `W₁` the
part of `Z₁_J` over `X₁_I^reg`, `j_W : W₁ → W` the inclusion `regZeroSetSliceInl`, `w`, `w₁` the
inclusions of `W`, `W₁` in the regular zero sets, and `ψ`, `ψ₁` the footprint maps of `W`, `W₁`.
Write `𝓕_I`, `𝓕₁_I` for the orientation sheaves `regZeroSetOrientationSheaf` of the regular zero
sets of the union and of `𝒜₁`, and `R_I`, `R_J` for the comparisons `regZeroSetInlOrientationIso`
between them at `I` and `J`. Two morphisms from
`j_W^* Hom(k ⊗ o(E_(J∖I)), w^* 𝓕_J)` to `ψ₁^* 𝓕₁_I` agree:

* `j_W^*` of `regZeroSetSliceNormalOrientationIso` of the union, then the identification
  `j_W^* ψ^* ≅ ψ₁^* (Z₁_I → Z_I)^*` of `TopCat.Sheaf.pullbackCompIsoOfComm` for the square of the
  footprint maps, then `ψ₁^*` of `R_I`;
* the twist moved past `j_W^*`, then the twist of the identification
  `j_W^* w^* ≅ w₁^* (Z₁_J → Z_J)^*` followed by `w₁^*` of `R_J`, then
  `regZeroSetSliceNormalOrientationIso` of `𝒜₁`.

It is the restriction to the regular zeros of
`pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusInlOrientationIso`. -/
theorem pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetInlOrientationIso
    {I J : Finset A} (h : I ⊆ J) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜₁.regZeroSetSliceInl 𝒜₂ h))).map
        ((𝒜₁.union 𝒜₂).regZeroSetSliceNormalOrientationIso k h).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (𝒜₁.ofHom_regZeroSetSliceInl_comp_regZeroSetSliceFootprint 𝒜₂ h)).hom.app
        ((𝒜₁.union 𝒜₂).regZeroSetOrientationSheaf k I) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜₁.regZeroSetSliceFootprint h))).map
        (𝒜₁.regZeroSetInlOrientationIso 𝒜₂ k I).hom =
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (ofHom (𝒜₁.regZeroSetSliceInl 𝒜₂ h))).hom.app
        ((Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.subtypeVal ((𝒜₁.union 𝒜₂).regZeroSetSlice h)))).obj
          ((𝒜₁.union 𝒜₂).regZeroSetOrientationSheaf k J)) ≫
      (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
            (𝒜₁.ofHom_subtypeVal_comp_regZeroSetInl 𝒜₂ h).symm).hom.app
            ((𝒜₁.union 𝒜₂).regZeroSetOrientationSheaf k J) ≫
          (Sheaf.pullback (ModuleCat.{w} k)
            (ofHom (ContinuousMap.subtypeVal (𝒜₁.regZeroSetSlice h)))).map
            (𝒜₁.regZeroSetInlOrientationIso 𝒜₂ k J).hom) ≫
      (𝒜₁.regZeroSetSliceNormalOrientationIso k h).hom := by
  have hC := 𝒜₁.pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusInlOrientationIso
    𝒜₂ k h
  have key := TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm
    ((𝒜₁.union 𝒜₂).ofHom_subtypeVal_regZeroSetSlice_comp h)
    (𝒜₁.ofHom_subtypeVal_regZeroSetSlice_comp h)
    (𝒜₁.ofHom_subtypeVal_comp_regLocusInl 𝒜₂ J)
    (𝒜₁.ofHom_subtypeVal_comp_regZeroSetInl 𝒜₂ h).symm
    (𝒜₁.ofHom_regZeroSetSliceInclusion_comp_regLocusSliceInl 𝒜₂ h).symm
    (𝒜₁.ofHom_regLocusSliceInl_comp_subtypeVal 𝒜₂ h)
    ((𝒜₁.union 𝒜₂).ofHom_regZeroSetSliceFootprint_comp h)
    (𝒜₁.ofHom_regZeroSetSliceFootprint_comp h)
    (𝒜₁.ofHom_subtypeVal_comp_regLocusInl 𝒜₂ I)
    (𝒜₁.ofHom_regZeroSetSliceInl_comp_regZeroSetSliceFootprint 𝒜₂ h)
    (𝒜₁.ofHom_regLocusSliceInl_comp_regLocusSliceFootprint 𝒜₂ h) (M := 𝟙 _)
    (RJ := 𝒜₁.regLocusInlOrientationIso 𝒜₂ k J) (RI := 𝒜₁.regLocusInlOrientationIso 𝒜₂ k I)
    (Φ := (𝒜₁.union 𝒜₂).regLocusSliceNormalOrientationIso k h)
    (Φ' := 𝒜₁.regLocusSliceNormalOrientationIso k h)
    -- the statement on the slices of the regular loci, with the identity of the twisting line
    (hC := by simpa only [MonoidalClosed.pre_id, sheafCompose_id, NatTrans.id_app,
      Category.id_comp] using hC)
  rw [regZeroSetSliceNormalOrientationIso_def, regZeroSetSliceNormalOrientationIso_def,
    regZeroSetInlOrientationIso_def, regZeroSetInlOrientationIso_def,
    regZeroSetOrientationPullbackIso_def, regZeroSetOrientationPullbackIso_def,
    ← regLocusInlOrientationIso_def, ← regLocusInlOrientationIso_def]
  rw [MonoidalClosed.pre_id, sheafCompose_id, NatTrans.id_app, Category.id_comp] at key
  exact key

/-- **The slice comparison on the slices of the regular loci of a union, on the second
summand.** For `I ⊆ J`, let `C` be the slice of the regular locus `X_J^reg` of the union over
`X_I^reg`, `C₂` that of `X₂_J^reg` over `X₂_I^reg`, `j_C : C₂ → C` the inclusion
`regLocusSliceInr`, `i`, `i₂` the inclusions of `C`, `C₂` in the regular loci, and `ψ_C`, `ψ_C₂`
the footprint maps of the slices. Write `R_I`, `R_J` for the comparisons
`regLocusInrOrientationIso` of the orientation sheaves of the regular loci at `I` and `J`. Two
morphisms from `j_C^* Hom(k ⊗ o(E_(J∖I)), i^* o_(X_J^reg))` to `ψ_C₂^* o_(X₂_I^reg)` agree:

* `j_C^*` of `regLocusSliceNormalOrientationIso` of the union, then the identification
  `j_C^* ψ_C^* ≅ ψ_C₂^* (X₂_I^reg → X_I^reg)^*` of `TopCat.Sheaf.pullbackCompIsoOfComm` for the
  square of the footprint maps, then `ψ_C₂^*` of `R_I`;
* the twist moved past `j_C^*`, then the twist of the identification
  `j_C^* i^* ≅ i₂^* (X₂_J^reg → X_J^reg)^*` followed by `i₂^*` of `R_J`, then
  `regLocusSliceNormalOrientationIso` of `𝒜₂`.

The twisting line `k ⊗ o(E_(J∖I))` is the same for the union and for `𝒜₂`, and the normal
coordinate `s_(J∖I)` of the union restricts to that of `𝒜₂` (`kuranishiSdiff_unionKuranishi_inr`),
so no comparison of orientation lines enters. -/
theorem pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusInrOrientationIso
    {I J : Finset A} (h : I ⊆ J) :
    letI := (𝒜₁.union 𝒜₂).regLocusChartedSpace J
    letI := (𝒜₁.union 𝒜₂).regLocusChartedSpace I
    letI := 𝒜₂.regLocusChartedSpace J
    letI := 𝒜₂.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜₁.regLocusSliceInr 𝒜₂ h))).map
        ((𝒜₁.union 𝒜₂).regLocusSliceNormalOrientationIso k h).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (𝒜₁.ofHom_regLocusSliceInr_comp_regLocusSliceFootprint 𝒜₂ h)).hom.app
        (orientationSheaf k ((𝒜₁.union 𝒜₂).regLocus I)
          (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I))) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜₂.regLocusSliceFootprint h))).map
        (𝒜₁.regLocusInrOrientationIso 𝒜₂ k I).hom =
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (ofHom (𝒜₁.regLocusSliceInr 𝒜₂ h))).hom.app
        ((Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.subtypeVal ((𝒜₁.union 𝒜₂).regLocusSlice h)))).obj
          (orientationSheaf k ((𝒜₁.union 𝒜₂).regLocus J)
            (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim J)))) ≫
      (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (𝒜₁.ofHom_regLocusSliceInr_comp_subtypeVal 𝒜₂ h)).hom.app
            (orientationSheaf k ((𝒜₁.union 𝒜₂).regLocus J)
              (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim J))) ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := ofHom (ContinuousMap.subtypeVal (𝒜₂.regLocusSlice h)))
            (g := ofHom (𝒜₁.regLocusInr 𝒜₂ J)) rfl).inv.app
            (orientationSheaf k ((𝒜₁.union 𝒜₂).regLocus J)
              (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim J))) ≫
          (Sheaf.pullback (ModuleCat.{w} k)
            (ofHom (ContinuousMap.subtypeVal (𝒜₂.regLocusSlice h)))).map
            (𝒜₁.regLocusInrOrientationIso 𝒜₂ k J).hom) ≫
      (𝒜₂.regLocusSliceNormalOrientationIso k h).hom := by
  let := (𝒜₁.union 𝒜₂).regLocusChartedSpace J
  let := (𝒜₁.union 𝒜₂).regLocusChartedSpace I
  let := 𝒜₂.regLocusChartedSpace J
  let := 𝒜₂.regLocusChartedSpace I
  have hC := (𝒜₁.union 𝒜₂).isNormalCoordinate_regLocusSlice h
  have hC₂ := 𝒜₂.isNormalCoordinate_regLocusSlice h
  let := hC.chartedSpace
  let := hC₂.chartedSpace
  -- the slice isomorphisms of the union and of `𝒜₂`, compared along `X₂_J^reg → X_J^reg`
  have hsl := hC.pullback_map_sliceOrientationSheafIso_comp_ofEq_of_eq_preimage k
    ((𝒜₁.union 𝒜₂).regLocusDim_eq_regLocusDim 𝒜₂ J)
    ((𝒜₁.union 𝒜₂).regLocusDim_eq_regLocusDim 𝒜₂ I)
    (𝒜₁.isOpenEmbedding_regLocusInr 𝒜₂ J).isLocalHomeomorph
    (𝒜₁.preimage_regLocusInr_regLocusSlice 𝒜₂ h).symm
    (funext fun y ↦ by
      rw [Function.comp_apply, coe_regLocusInr_apply]
      rw [kuranishi_union]
      exact ImplicitAtlas.kuranishiSdiff_unionKuranishi_inr (s₁ := 𝒜₁.kuranishi)
        (s₂ := 𝒜₂.kuranishi) I J (y : T₂ J))
    hC₂
    (𝒜₁.isOpenEmbedding_regLocusSliceInr 𝒜₂ h).isLocalHomeomorph
    (ContinuousMap.ext fun y ↦ 𝒜₁.coe_regLocusSliceInr_apply 𝒜₂ h y)
  -- the comparisons of orientation sheaves around the square of the footprint maps
  have hsq := orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_comm k
    ((𝒜₁.union 𝒜₂).regLocusDim_eq_regLocusDim 𝒜₂ I)
    ((𝒜₁.union 𝒜₂).regLocusDim_eq_regLocusDim 𝒜₂ I) rfl rfl
    (𝒜₁.regLocusSliceInr 𝒜₂ h) ((𝒜₁.union 𝒜₂).regLocusSliceFootprint h)
    (𝒜₂.regLocusSliceFootprint h) (𝒜₁.regLocusInr 𝒜₂ I)
    (𝒜₁.isOpenEmbedding_regLocusSliceInr 𝒜₂ h).isLocalHomeomorph
    ((𝒜₁.union 𝒜₂).isLocalHomeomorph_regLocusSliceFootprint h)
    (𝒜₂.isLocalHomeomorph_regLocusSliceFootprint h)
    (𝒜₁.isOpenEmbedding_regLocusInr 𝒜₂ I).isLocalHomeomorph
    (ConcreteCategory.congr_hom (𝒜₁.ofHom_regLocusSliceInr_comp_regLocusSliceFootprint 𝒜₂ h))
  rw [regLocusSliceNormalOrientationIso_hom, regLocusSliceNormalOrientationIso_hom,
    regLocusInrOrientationIso_def, regLocusInrOrientationIso_def,
    regLocusOrientationPullbackIso_def, regLocusOrientationPullbackIso_def,
    ← cancel_mono (orientationSheafPullbackIsoOfIsLocalHomeomorph k
      (modelWithCornersHalfSpaceOrSelf (𝒜₂.regLocusDim I))
      (modelWithCornersHalfSpaceOrSelf (𝒜₂.regLocusDim I)) _
      (𝒜₂.isLocalHomeomorph_regLocusSliceFootprint h)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_rfl] at hsq
  -- the square turns the comparisons along `ψ_C` and `R_I` into the one along `j_C`
  rw [← hsq, ← Functor.map_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact hsl

/-- **The slice comparison over the regular zeros of a union, on the second summand.** For
`I ⊆ J`, let `W` be the part of the regular zero set `Z_J` of the union over `X_I^reg`, `W₂` the
part of `Z₂_J` over `X₂_I^reg`, `j_W : W₂ → W` the inclusion `regZeroSetSliceInr`, `w`, `w₂` the
inclusions of `W`, `W₂` in the regular zero sets, and `ψ`, `ψ₂` the footprint maps of `W`, `W₂`.
Write `𝓕_I`, `𝓕₂_I` for the orientation sheaves `regZeroSetOrientationSheaf` of the regular zero
sets of the union and of `𝒜₂`, and `R_I`, `R_J` for the comparisons `regZeroSetInrOrientationIso`
between them at `I` and `J`. Two morphisms from
`j_W^* Hom(k ⊗ o(E_(J∖I)), w^* 𝓕_J)` to `ψ₂^* 𝓕₂_I` agree:

* `j_W^*` of `regZeroSetSliceNormalOrientationIso` of the union, then the identification
  `j_W^* ψ^* ≅ ψ₂^* (Z₂_I → Z_I)^*` of `TopCat.Sheaf.pullbackCompIsoOfComm` for the square of the
  footprint maps, then `ψ₂^*` of `R_I`;
* the twist moved past `j_W^*`, then the twist of the identification
  `j_W^* w^* ≅ w₂^* (Z₂_J → Z_J)^*` followed by `w₂^*` of `R_J`, then
  `regZeroSetSliceNormalOrientationIso` of `𝒜₂`.

It is the restriction to the regular zeros of
`pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusInrOrientationIso`. -/
theorem pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetInrOrientationIso
    {I J : Finset A} (h : I ⊆ J) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜₁.regZeroSetSliceInr 𝒜₂ h))).map
        ((𝒜₁.union 𝒜₂).regZeroSetSliceNormalOrientationIso k h).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (𝒜₁.ofHom_regZeroSetSliceInr_comp_regZeroSetSliceFootprint 𝒜₂ h)).hom.app
        ((𝒜₁.union 𝒜₂).regZeroSetOrientationSheaf k I) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜₂.regZeroSetSliceFootprint h))).map
        (𝒜₁.regZeroSetInrOrientationIso 𝒜₂ k I).hom =
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (ofHom (𝒜₁.regZeroSetSliceInr 𝒜₂ h))).hom.app
        ((Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.subtypeVal ((𝒜₁.union 𝒜₂).regZeroSetSlice h)))).obj
          ((𝒜₁.union 𝒜₂).regZeroSetOrientationSheaf k J)) ≫
      (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
            (𝒜₁.ofHom_subtypeVal_comp_regZeroSetInr 𝒜₂ h).symm).hom.app
            ((𝒜₁.union 𝒜₂).regZeroSetOrientationSheaf k J) ≫
          (Sheaf.pullback (ModuleCat.{w} k)
            (ofHom (ContinuousMap.subtypeVal (𝒜₂.regZeroSetSlice h)))).map
            (𝒜₁.regZeroSetInrOrientationIso 𝒜₂ k J).hom) ≫
      (𝒜₂.regZeroSetSliceNormalOrientationIso k h).hom := by
  have hC := 𝒜₁.pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusInrOrientationIso
    𝒜₂ k h
  have key := TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm
    ((𝒜₁.union 𝒜₂).ofHom_subtypeVal_regZeroSetSlice_comp h)
    (𝒜₂.ofHom_subtypeVal_regZeroSetSlice_comp h)
    (𝒜₁.ofHom_subtypeVal_comp_regLocusInr 𝒜₂ J)
    (𝒜₁.ofHom_subtypeVal_comp_regZeroSetInr 𝒜₂ h).symm
    (𝒜₁.ofHom_regZeroSetSliceInclusion_comp_regLocusSliceInr 𝒜₂ h).symm
    (𝒜₁.ofHom_regLocusSliceInr_comp_subtypeVal 𝒜₂ h)
    ((𝒜₁.union 𝒜₂).ofHom_regZeroSetSliceFootprint_comp h)
    (𝒜₂.ofHom_regZeroSetSliceFootprint_comp h)
    (𝒜₁.ofHom_subtypeVal_comp_regLocusInr 𝒜₂ I)
    (𝒜₁.ofHom_regZeroSetSliceInr_comp_regZeroSetSliceFootprint 𝒜₂ h)
    (𝒜₁.ofHom_regLocusSliceInr_comp_regLocusSliceFootprint 𝒜₂ h) (M := 𝟙 _)
    (RJ := 𝒜₁.regLocusInrOrientationIso 𝒜₂ k J) (RI := 𝒜₁.regLocusInrOrientationIso 𝒜₂ k I)
    (Φ := (𝒜₁.union 𝒜₂).regLocusSliceNormalOrientationIso k h)
    (Φ' := 𝒜₂.regLocusSliceNormalOrientationIso k h)
    -- the statement on the slices of the regular loci, with the identity of the twisting line
    (hC := by simpa only [MonoidalClosed.pre_id, sheafCompose_id, NatTrans.id_app,
      Category.id_comp] using hC)
  rw [regZeroSetSliceNormalOrientationIso_def, regZeroSetSliceNormalOrientationIso_def,
    regZeroSetInrOrientationIso_def, regZeroSetInrOrientationIso_def,
    regZeroSetOrientationPullbackIso_def, regZeroSetOrientationPullbackIso_def,
    ← regLocusInrOrientationIso_def, ← regLocusInrOrientationIso_def]
  rw [MonoidalClosed.pre_id, sheafCompose_id, NatTrans.id_app, Category.id_comp] at key
  exact key

end TauCeti.ImplicitAtlasWithBoundary

end
