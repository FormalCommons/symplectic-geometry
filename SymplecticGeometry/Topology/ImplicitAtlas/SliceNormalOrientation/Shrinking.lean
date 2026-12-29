/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetShrinking.Orientation
public import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.HalfSpaceOrSelf
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.OpenSubslice
import SymplecticGeometry.Topology.Sheaves.Pullback.Prism

/-!
# The slice comparisons of a shrinking, on the slices of the regular loci and the regular zeros

Let `S : 𝒜'.Shrinking 𝒜` be a shrinking of implicit atlases with boundary, and `I ⊆ J` finite.
Write `C' = 𝒜'.regLocusSlice h` and `C = 𝒜.regLocusSlice h` for the slices of the regular loci at
`J` over those at `I`, and `g = S.regLocusSliceMap h : C' → C` for the open embedding between them
(`TauCeti.ImplicitAtlasWithBoundary.Shrinking.isOpenEmbedding_regLocusSliceMap`).

`pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationIso` says that the
slice comparison `regLocusSliceNormalOrientationIso` commutes with the shrinking: `g^*` of the
comparison of `𝒜`, followed on the target by the comparison `regLocusOrientationIso` at `I` moved
past the square of the footprint maps (`regLocusSliceFootprint_regLocusSliceMap`), is the
comparison of `𝒜'`, preceded by `regLocusOrientationIso` at `J` inside the twist. The twisting
line `k ⊗ o(E_(J∖I))` is the same for both atlases, so no change of line appears, unlike the
relabelling form
`pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusRelabelOrientationIso`
(`SliceNormalOrientation/Relabel.lean`), whose proof this one follows.

The slice `C'` is an open subset of the preimage `P = ι_J⁻¹(C)` of `C` under the map
`ι_J : X'_J^reg → X_J^reg` (`isOpenEmbedding_inclusion_regLocusSlice`), on which `s_(J∖I) ∘ ι_J`
is a normal coordinate (`isNormalCoordinate_kuranishiSdiff_comp_regLocusMap`) equal to `s'_(J∖I)`
(`TauCeti.ImplicitAtlas.Core.Shrinking.kuranishiSdiff_thickeningMap`). The proof chains three
results: the slice isomorphism under the local homeomorphism `ι_J`, read on `C'` through the
inclusion `C' → P`
(`SymplecticGeometry.IsNormalCoordinate`
`.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq`);
the slice isomorphisms of `s'_(J∖I)` on `P` and on its open subslice `C'`
(`SymplecticGeometry.IsNormalCoordinate.pullback_map_sliceOrientationSheafIso_comp_ofEq_of_subset`);
and the comparisons of orientation sheaves around the square of the footprint maps
(`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_comm`).
For the summands of a union of atlases
(`pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusInlOrientationIso`, in
`SliceNormalOrientation/Union.lean`) the slice of the summand is the whole preimage, so the
middle step is not needed there.

`pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationIso` is the same
statement over the regular zeros, for `regZeroSetSliceNormalOrientationIso`, the map
`S.regZeroSetSliceMap h` of the parts of the regular zero sets over the regular loci at `I`, and the
comparisons `regZeroSetOrientationIso` of the orientation sheaves of the regular zero sets. Both
comparisons there are restrictions of those on the slices of the regular loci
(`regZeroSetSliceNormalOrientationIso_def`, `regZeroSetOrientationIso_def`), so it follows from
the first statement by `TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm`, as in
`pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetRelabelOrientationIso`
(`SliceNormalOrientation/ZeroSetRelabel.lean`) and
`pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetInlOrientationIso`
(`SliceNormalOrientation/Union.lean`), whose proofs it follows.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps
  `ψ_IJ`) and §5.2 (shrinkings).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry Set
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary.Shrinking

variable {A : Type w} [DecidableEq A]
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type w} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
  {𝒜' : ImplicitAtlasWithBoundary Γ E ρ T' act' X bd d} (S : 𝒜'.Shrinking 𝒜)
  (k : Type w) [CommRing k]

/-- **The slice comparison on the slices of the regular loci commutes with a shrinking.** For
finite `I ⊆ J`, let `C'` and `C` be the slices of the regular loci of `𝒜'` and `𝒜` at `J` over
those at `I`, `g : C' → C` the map of slices `regLocusSliceMap`, `i`, `i'` the inclusions of `C`,
`C'`, `ψ_C`, `ψ_C'` the footprint maps of the slices, and `ι_I`, `ι_J` the maps `regLocusMap` of
the regular loci. Write `R_I`, `R_J` for the comparisons `regLocusOrientationIso` of the
orientation sheaves of the regular loci. Two morphisms from
`g^* Hom(k ⊗ o(E_(J∖I)), i^* o_(X_J^reg))` to `ψ_C'^* o_(X'_I^reg)` agree:

* `g^*` of `regLocusSliceNormalOrientationIso` of `𝒜`, then the identification
  `g^* ψ_C^* ≅ ψ_C'^* ι_I^*` of `TopCat.Sheaf.pullbackCompIsoOfComm` for the square
  `regLocusSliceFootprint_regLocusSliceMap`, then `ψ_C'^*` of `R_I`;
* the twist moved past `g^*`, then the twist of the identification `g^* i^* ≅ i'^* ι_J^*` of the
  pullbacks along the two factorizations of `C' → X_J^reg`, followed by `i'^*` of `R_J`; then
  `regLocusSliceNormalOrientationIso` of `𝒜'`. -/
theorem pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationIso
    {I J : Finset A} (h : I ⊆ J) :
    letI := 𝒜'.regLocusChartedSpace J
    letI := 𝒜'.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (S.regLocusSliceMap h))).map
        (𝒜.regLocusSliceNormalOrientationIso k h).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (S.ofHom_regLocusSliceMap_comp_regLocusSliceFootprint h)).hom.app
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜'.regLocusSliceFootprint h))).map
        (S.regLocusOrientationIso k I).hom =
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (ofHom (S.regLocusSliceMap h))).hom.app
        ((Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))).obj
          (orientationSheaf k (𝒜.regLocus J)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J)))) ≫
      (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (h := ofHom (ContinuousMap.subtypeVal (𝒜'.regLocusSlice h)) ≫
              ofHom (S.regLocusMap J))
            (S.ofHom_regLocusSliceMap_comp_subtypeVal h)).hom.app
            (orientationSheaf k (𝒜.regLocus J)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))) ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := ofHom (ContinuousMap.subtypeVal (𝒜'.regLocusSlice h)))
            (g := ofHom (S.regLocusMap J)) rfl).inv.app
            (orientationSheaf k (𝒜.regLocus J)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))) ≫
          (Sheaf.pullback (ModuleCat.{w} k)
            (ofHom (ContinuousMap.subtypeVal (𝒜'.regLocusSlice h)))).map
            (S.regLocusOrientationIso k J).hom) ≫
      (𝒜'.regLocusSliceNormalOrientationIso k h).hom := by
  let := 𝒜'.regLocusChartedSpace J
  let := 𝒜'.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  have hC := 𝒜.isNormalCoordinate_regLocusSlice h
  have hC' := 𝒜'.isNormalCoordinate_regLocusSlice h
  have hP := S.isNormalCoordinate_kuranishiSdiff_comp_regLocusMap h
  let := hC.chartedSpace
  let := hC'.chartedSpace
  have hI := 𝒜.regLocusDim_eq_regLocusDim 𝒜' I
  have hJ := 𝒜.regLocusDim_eq_regLocusDim 𝒜' J
  have hsub := S.regLocusSlice_subset_preimage_regLocusSlice h
  -- the comparisons around the square of the footprint maps of the slices
  have hfp := orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_comm k hI hI rfl rfl
    (S.regLocusSliceMap h) (𝒜.regLocusSliceFootprint h) (𝒜'.regLocusSliceFootprint h)
    (S.regLocusMap I) (S.isOpenEmbedding_regLocusSliceMap h).isLocalHomeomorph
    (𝒜.isLocalHomeomorph_regLocusSliceFootprint h)
    (𝒜'.isLocalHomeomorph_regLocusSliceFootprint h)
    (S.isOpenEmbedding_regLocusMap I).isLocalHomeomorph
    (S.regLocusSliceFootprint_regLocusSliceMap h)
  -- the slice isomorphism of `s_(J∖I)` under `ι_J`, read on `C'` through `C' → ι_J⁻¹(C)`
  have hsl :=
    hC.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq
      k hJ hI (S.isOpenEmbedding_regLocusMap J).isLocalHomeomorph hP
      (S.isOpenEmbedding_inclusion_regLocusSlice h).isLocalHomeomorph
      (S.isOpenEmbedding_regLocusSliceMap h).isLocalHomeomorph
      (S.restrictPreimage_comp_inclusion_regLocusSlice h)
      (j := ContinuousMap.subtypeVal (𝒜'.regLocusSlice h)) (ContinuousMap.ext fun _ ↦ rfl)
  -- the slice isomorphisms of `s'_(J∖I) = s_(J∖I) ∘ ι_J` on `ι_J⁻¹(C)` and on `C'`
  have hsub' := IsNormalCoordinate.pullback_map_sliceOrientationSheafIso_comp_ofEq_of_subset k hI
    hC' hP (funext fun y ↦ by
      simp only [Function.comp_apply, ImplicitAtlas.Core.Shrinking.coe_regLocusMap_apply,
        ImplicitAtlas.Core.Shrinking.kuranishiSdiff_thickeningMap]) hsub
    (S.isOpenEmbedding_inclusion_regLocusSlice h).isLocalHomeomorph
  rw [regLocusSliceNormalOrientationIso_hom, regLocusSliceNormalOrientationIso_hom,
    regLocusOrientationIso_def, regLocusOrientationIso_def, regLocusOrientationPullbackIso_def,
    regLocusOrientationPullbackIso_def]
  simp only [← orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_rfl] at hfp ⊢
  -- cancel the comparison along `ψ_C'`, and move the one along `ψ_C` past the square
  rw [← cancel_mono (orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k rfl
    (𝒜'.regLocusSliceFootprint h) (𝒜'.isLocalHomeomorph_regLocusSliceFootprint h)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← hfp]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc]
  rw [hsl, hsub']
  simp only [Category.assoc, Functor.map_comp, Iso.inv_hom_id_app_assoc]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- **The slice comparison over the regular zeros commutes with a shrinking.** For finite
`I ⊆ J`, let `W'` and `W` be the parts of the regular zero sets `Z'_J` and `Z_J` of `𝒜'` and `𝒜`
over `X'_I^reg` and `X_I^reg`, `g_W : W' → W` the map `regZeroSetSliceMap`, `w`, `w'` the
inclusions of `W`, `W'` in the regular zero sets, `ψ`, `ψ'` the footprint maps of `W`, `W'`, and
`j_I`, `j_J` the maps `regZeroSetMap` of the regular zero sets. Write `𝓕_I`, `𝓕'_I` for the
orientation sheaves `regZeroSetOrientationSheaf` of the regular zero sets of `𝒜` and `𝒜'`, and
`R_I : j_I^* 𝓕_I ≅ 𝓕'_I`, `R_J` for the comparisons `regZeroSetOrientationIso`. Two morphisms
from `g_W^* Hom(k ⊗ o(E_(J∖I)), w^* 𝓕_J)` to `ψ'^* 𝓕'_I` agree:

* `g_W^*` of `regZeroSetSliceNormalOrientationIso` of `𝒜`, then the identification
  `g_W^* ψ^* ≅ ψ'^* j_I^*` of `TopCat.Sheaf.pullbackCompIsoOfComm` for the square
  `ofHom_regZeroSetSliceMap_comp_regZeroSetSliceFootprint`, then `ψ'^*` of `R_I`;
* the twist moved past `g_W^*`, then the twist of the identification `g_W^* w^* ≅ w'^* j_J^*`
  for the square `ofHom_subtypeVal_comp_regZeroSetMap`, followed by `w'^*` of `R_J`; then
  `regZeroSetSliceNormalOrientationIso` of `𝒜'`.

It is the restriction to the regular zeros of
`pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationIso`. -/
theorem pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationIso
    {I J : Finset A} (h : I ⊆ J) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (S.regZeroSetSliceMap h))).map
        (𝒜.regZeroSetSliceNormalOrientationIso k h).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (S.ofHom_regZeroSetSliceMap_comp_regZeroSetSliceFootprint h)).hom.app
        (𝒜.regZeroSetOrientationSheaf k I) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜'.regZeroSetSliceFootprint h))).map
        (S.regZeroSetOrientationIso k I).hom =
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (ofHom (S.regZeroSetSliceMap h))).hom.app
        ((Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).obj
          (𝒜.regZeroSetOrientationSheaf k J)) ≫
      (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
            (S.ofHom_subtypeVal_comp_regZeroSetMap h).symm).hom.app
            (𝒜.regZeroSetOrientationSheaf k J) ≫
          (Sheaf.pullback (ModuleCat.{w} k)
            (ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSetSlice h)))).map
            (S.regZeroSetOrientationIso k J).hom) ≫
      (𝒜'.regZeroSetSliceNormalOrientationIso k h).hom := by
  have hC := S.pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationIso k h
  have key := TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm
    (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp h) (𝒜'.ofHom_subtypeVal_regZeroSetSlice_comp h)
    (S.ofHom_subtypeVal_comp_regLocusMap J) (S.ofHom_subtypeVal_comp_regZeroSetMap h).symm
    (S.ofHom_regZeroSetSliceInclusion_comp_regLocusSliceMap h).symm
    (S.ofHom_regLocusSliceMap_comp_subtypeVal h)
    (𝒜.ofHom_regZeroSetSliceFootprint_comp h) (𝒜'.ofHom_regZeroSetSliceFootprint_comp h)
    (S.ofHom_subtypeVal_comp_regLocusMap I)
    (S.ofHom_regZeroSetSliceMap_comp_regZeroSetSliceFootprint h)
    (S.ofHom_regLocusSliceMap_comp_regLocusSliceFootprint h) (M := 𝟙 _)
    (RJ := S.regLocusOrientationIso k J) (RI := S.regLocusOrientationIso k I)
    (Φ := 𝒜.regLocusSliceNormalOrientationIso k h)
    (Φ' := 𝒜'.regLocusSliceNormalOrientationIso k h)
    -- the statement on the slices of the regular loci, with the identity of the twisting line
    (hC := by simpa only [MonoidalClosed.pre_id, sheafCompose_id, NatTrans.id_app,
      Category.id_comp] using hC)
  rw [regZeroSetSliceNormalOrientationIso_def, regZeroSetSliceNormalOrientationIso_def,
    regZeroSetOrientationIso_def, regZeroSetOrientationIso_def,
    regZeroSetOrientationPullbackIso_def, regZeroSetOrientationPullbackIso_def,
    ← regLocusOrientationIso_def, ← regLocusOrientationIso_def]
  rw [MonoidalClosed.pre_id, sheafCompose_id, NatTrans.id_app, Category.id_comp] at key
  exact key

end TauCeti.ImplicitAtlasWithBoundary.Shrinking

end
