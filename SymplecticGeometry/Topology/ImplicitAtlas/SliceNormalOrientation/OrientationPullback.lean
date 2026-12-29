/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetOrientationPullback
public import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.HalfSpaceOrSelf
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.OpenSubslice
import SymplecticGeometry.Topology.Sheaves.Pullback.Prism

/-!
# The slice comparisons along local homeomorphisms of the regular loci

Let `𝒜'` and `𝒜` be implicit atlases with boundary that share the index set `A`, the groups
`Γ_α`, the obstruction spaces `E_α` and their representations `ρ_α`, and let `I ⊆ J` be finite.
Write `C'` and `C` for the slices `regLocusSlice h` of `X'_J^reg` over `X'_I^reg` and of
`X_J^reg` over `X_I^reg`. Suppose given local homeomorphisms `φ_I : X'_I^reg → X_I^reg` and
`φ_J : X'_J^reg → X_J^reg` of the regular loci, between models of equal dimensions, such that
`s_(J∖I) ∘ φ_J = s'_(J∖I)`, that `C'` lies in `φ_J⁻¹(C)` as an open subset, and that the map
`g : C' → C` induced by `φ_J` carries the footprint map of `C'` to that of `C` along `φ_I`.

`pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationPullbackIso` says
that the slice comparisons `regLocusSliceNormalOrientationIso` of `𝒜'` and `𝒜` then correspond
under `g` and the comparisons `regLocusOrientationPullbackIso` along `φ_I` and `φ_J`. The open
embeddings of a shrinking into the atlas it shrinks
(`SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Shrinking`) and of the
summands of a union of atlases into the union
(`SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Union`, where `C'` is the
whole preimage `φ_J⁻¹(C)`) are the cases that the library uses.

The proof chains three results: the slice isomorphism of `s_(J∖I)` under `φ_J`, read on `C'`
through the inclusion `C' → φ_J⁻¹(C)`
(`SymplecticGeometry.IsNormalCoordinate`
`.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq`);
the slice isomorphisms of `s'_(J∖I)` on `φ_J⁻¹(C)` and on its open subslice `C'`
(`SymplecticGeometry.IsNormalCoordinate.pullback_map_sliceOrientationSheafIso_comp_ofEq_of_subset`);
and the comparisons of orientation sheaves around the square of the footprint maps
(`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_comm`). It follows the
proof of the relabelling form
`TauCeti.ImplicitAtlasWithBoundary`
`.pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusRelabelOrientationIso`
(`SliceNormalOrientation/Relabel.lean`), with local homeomorphisms in place of the identities of
the regular loci and without the change of twisting line.

`pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationPullbackIso` is
the same statement over the regular zeros. Let `ψ_I : Z'_I → Z_I` and `ψ_J : Z'_J → Z_J` be maps
of the regular zero sets over `φ_I` and `φ_J`, and `g_W : W' → W` a map of the parts of `Z'_J`
and `Z_J` over `X'_I^reg` and `X_I^reg` that commutes with a map `g_C : C' → C` and with the
inclusions and footprint maps. If the comparison on the slices of the regular loci holds for
`g_C`, then the slice comparisons `regZeroSetSliceNormalOrientationIso` correspond under `g_W` and
the comparisons `regZeroSetOrientationPullbackIso` along `ψ_I` and `ψ_J`. Both sides are
restrictions of those on the slices of the regular loci, so it follows from
`TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm_id`, as in the relabelling form
`TauCeti.ImplicitAtlasWithBoundary`
`.pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetRelabelOrientationIso`
(`SliceNormalOrientation/ZeroSetRelabel.lean`), whose proof it follows for one twisting line. The
regular-zero forms for a shrinking and for the summands of a union are its cases.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps
  `ψ_IJ`).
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
  {T' T : Finset A → Type w} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X' X : Type w} [TopologicalSpace X'] [TopologicalSpace X] {bd' : Set X'} {bd : Set X}
  {d' d : ℤ} (𝒜' : ImplicitAtlasWithBoundary Γ E ρ T' act' X' bd' d')
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type w) [CommRing k]

/-- **The slice comparison on the slices of the regular loci along local homeomorphisms.** For
finite `I ⊆ J`, let `C'` and `C` be the slices of the regular loci of `𝒜'` and `𝒜` at `J` over
those at `I`, `i`, `i'` their inclusions, and `ψ_C`, `ψ_C'` their footprint maps. Let
`φ_I : X'_I^reg → X_I^reg` and `φ_J : X'_J^reg → X_J^reg` be local homeomorphisms, between models
of equal dimensions (`hI`, `hJ`), with `s_(J∖I) ∘ φ_J = s'_(J∖I)` (`hν`), such that `C'` lies in
`φ_J⁻¹(C)` (`hsub`) with a local homeomorphism as inclusion (`hι`), and let `g : C' → C` be the
map induced by `φ_J` (`hgφ`), with `ψ_C ∘ g = φ_I ∘ ψ_C'` (`hfp`). Write `R_I`, `R_J` for the
comparisons `regLocusOrientationPullbackIso` along `φ_I`, `φ_J`. Two morphisms from
`g^* Hom(k ⊗ o(E_(J∖I)), i^* o_(X_J^reg))` to `ψ_C'^* o_(X'_I^reg)` agree:

* `g^*` of `regLocusSliceNormalOrientationIso` of `𝒜`, then the identification
  `g^* ψ_C^* ≅ ψ_C'^* φ_I^*` of `TopCat.Sheaf.pullbackCompIsoOfComm` for the square `hfp`, then
  `ψ_C'^*` of `R_I`;
* the twist moved past `g^*`, then the twist of the identification `g^* i^* ≅ i'^* φ_J^*` of the
  pullbacks along the two factorizations of `C' → X_J^reg`, followed by `i'^*` of `R_J`; then
  `regLocusSliceNormalOrientationIso` of `𝒜'`. -/
theorem pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationPullbackIso
    {I J : Finset A} (h : I ⊆ J) (hI : 𝒜'.regLocusDim I = 𝒜.regLocusDim I)
    (hJ : 𝒜'.regLocusDim J = 𝒜.regLocusDim J) {φI : C(𝒜'.regLocus I, 𝒜.regLocus I)}
    (hφI : IsLocalHomeomorph φI) {φJ : C(𝒜'.regLocus J, 𝒜.regLocus J)}
    (hφJ : IsLocalHomeomorph φJ)
    (hν : ∀ y, kuranishiSdiff 𝒜.kuranishi I J (φJ y : T J) =
      kuranishiSdiff 𝒜'.kuranishi I J (y : T' J))
    (hsub : 𝒜'.regLocusSlice h ⊆ φJ ⁻¹' 𝒜.regLocusSlice h)
    (hι : IsLocalHomeomorph (ContinuousMap.inclusion hsub))
    {g : C(𝒜'.regLocusSlice h, 𝒜.regLocusSlice h)}
    (hgφ : (φJ.restrictPreimage (𝒜.regLocusSlice h)).comp (ContinuousMap.inclusion hsub) = g)
    (hfp : ∀ y, 𝒜.regLocusSliceFootprint h (g y) = φI (𝒜'.regLocusSliceFootprint h y)) :
    letI := 𝒜'.regLocusChartedSpace J
    letI := 𝒜'.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom g)).map
        (𝒜.regLocusSliceNormalOrientationIso k h).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (f := ofHom g) (g := ofHom (𝒜.regLocusSliceFootprint h))
        (f' := ofHom (𝒜'.regLocusSliceFootprint h)) (g' := ofHom φI)
        (by ext y; exact congrArg Subtype.val (hfp y))).hom.app
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜'.regLocusSliceFootprint h))).map
        (𝒜'.regLocusOrientationPullbackIso 𝒜 k hI hφI).hom =
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (ofHom g)).hom.app
        ((Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))).obj
          (orientationSheaf k (𝒜.regLocus J)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J)))) ≫
      (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := ofHom g) (g := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))
            (h := ofHom (ContinuousMap.subtypeVal (𝒜'.regLocusSlice h)) ≫ ofHom φJ)
            (by subst hgφ; rfl)).hom.app
            (orientationSheaf k (𝒜.regLocus J)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))) ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := ofHom (ContinuousMap.subtypeVal (𝒜'.regLocusSlice h)))
            (g := ofHom φJ) rfl).inv.app
            (orientationSheaf k (𝒜.regLocus J)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))) ≫
          (Sheaf.pullback (ModuleCat.{w} k)
            (ofHom (ContinuousMap.subtypeVal (𝒜'.regLocusSlice h)))).map
            (𝒜'.regLocusOrientationPullbackIso 𝒜 k hJ hφJ).hom) ≫
      (𝒜'.regLocusSliceNormalOrientationIso k h).hom := by
  let := 𝒜'.regLocusChartedSpace J
  let := 𝒜'.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  have hg : IsLocalHomeomorph g := by subst hgφ; exact (hφJ.restrictPreimage _).comp hι
  have hC := 𝒜.isNormalCoordinate_regLocusSlice h
  have hC' := 𝒜'.isNormalCoordinate_regLocusSlice h
  let := hC.chartedSpace
  let := hC'.chartedSpace
  -- `s_(J∖I) ∘ φ_J` is a normal coordinate of `φ_J⁻¹(C)`
  have hP : IsNormalCoordinate (modelWithCornersHalfSpaceOrSelf.{w} (𝒜'.regLocusDim J))
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      ((fun y : 𝒜.regLocus J ↦ kuranishiSdiff 𝒜.kuranishi I J y) ∘ φJ)
      (φJ ⁻¹' 𝒜.regLocusSlice h) :=
    hC.comp_of_finrank_eq hφJ (by rw [hJ])
  -- the comparisons around the square of the footprint maps of the slices
  have hsq := orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_comm k hI hI rfl rfl
    g (𝒜.regLocusSliceFootprint h) (𝒜'.regLocusSliceFootprint h) φI hg
    (𝒜.isLocalHomeomorph_regLocusSliceFootprint h)
    (𝒜'.isLocalHomeomorph_regLocusSliceFootprint h) hφI hfp
  -- the slice isomorphism of `s_(J∖I)` under `φ_J`, read on `C'` through `C' → φ_J⁻¹(C)`
  have hsl :=
    hC.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq
      k hJ hI hφJ hP hι hg hgφ (j := ContinuousMap.subtypeVal (𝒜'.regLocusSlice h))
      (ContinuousMap.ext fun _ ↦ rfl)
  -- the slice isomorphisms of `s'_(J∖I) = s_(J∖I) ∘ φ_J` on `φ_J⁻¹(C)` and on `C'`
  have hsub' := IsNormalCoordinate.pullback_map_sliceOrientationSheafIso_comp_ofEq_of_subset k hI
    hC' hP (funext fun y ↦ (hν y).symm) hsub hι
  rw [regLocusSliceNormalOrientationIso_hom, regLocusSliceNormalOrientationIso_hom,
    regLocusOrientationPullbackIso_def, regLocusOrientationPullbackIso_def]
  simp only [← orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_rfl] at hsq ⊢
  -- cancel the comparison along `ψ_C'`, and move the one along `ψ_C` past the square
  rw [← cancel_mono (orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k rfl
    (𝒜'.regLocusSliceFootprint h) (𝒜'.isLocalHomeomorph_regLocusSliceFootprint h)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← hsq]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc]
  rw [hsl, hsub']
  simp only [Category.assoc, Functor.map_comp, Iso.inv_hom_id_app_assoc]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- **The slice comparison over the regular zeros along local homeomorphisms.** For finite
`I ⊆ J`, let `W'` and `W` be the parts of the regular zero sets `Z'_J` and `Z_J` of `𝒜'` and `𝒜`
over `X'_I^reg` and `X_I^reg`, `C'` and `C` the slices of the regular loci at `J` over those at
`I`, `w'`, `w` the inclusions of `W'`, `W` in the regular zero sets, and `ψ'`, `ψ` their footprint
maps. Let `φ_I : X'_I^reg → X_I^reg` and `φ_J : X'_J^reg → X_J^reg` be local homeomorphisms,
between models of equal dimensions (`hI`, `hJ`), and `ψ_I : Z'_I → Z_I`, `ψ_J : Z'_J → Z_J` maps
of the regular zero sets over them (`hψI`, `hψJ`). Let `g_C : C' → C` and `g_W : W' → W` be maps
that commute with the inclusions of `W` in `Z_J` (`hw`), of `W` in `C` (`hr`) and of `C` in
`X_J^reg` (`hi`), and with the footprint maps (`hfpW`, `hfpC`). Write `𝓕`, `𝓕'` for the
orientation sheaves `regZeroSetOrientationSheaf` of the regular zero sets of `𝒜` and `𝒜'`, and
`R_I`, `R_J` for the comparisons `regZeroSetOrientationPullbackIso` along `ψ_I`, `ψ_J`. Suppose
that the slice comparisons `regLocusSliceNormalOrientationIso` correspond under `g_C` and the
comparisons `regLocusOrientationPullbackIso` along `φ_I`, `φ_J` (`hC`, in the form of
`pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationPullbackIso`). Then
two morphisms from `g_W^* Hom(k ⊗ o(E_(J∖I)), w^* 𝓕_J)` to `ψ'^* 𝓕'_I` agree:

* `g_W^*` of `regZeroSetSliceNormalOrientationIso` of `𝒜`, then the identification
  `g_W^* ψ^* ≅ ψ'^* ψ_I^*` of `TopCat.Sheaf.pullbackCompIsoOfComm` for the square `hfpW`, then
  `ψ'^*` of `R_I`;
* the twist moved past `g_W^*`, then the twist of the identification `g_W^* w^* ≅ w'^* ψ_J^*`
  for the square `hw`, followed by `w'^*` of `R_J`; then `regZeroSetSliceNormalOrientationIso`
  of `𝒜'`. -/
theorem pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationPullbackIso
    {I J : Finset A} (h : I ⊆ J) (hI : 𝒜'.regLocusDim I = 𝒜.regLocusDim I)
    (hJ : 𝒜'.regLocusDim J = 𝒜.regLocusDim J) {φI : C(𝒜'.regLocus I, 𝒜.regLocus I)}
    (hφI : IsLocalHomeomorph φI) {φJ : C(𝒜'.regLocus J, 𝒜.regLocus J)}
    (hφJ : IsLocalHomeomorph φJ) {ψI : C(𝒜'.regZeroSet I, 𝒜.regZeroSet I)}
    (hψI : ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet I)) ≫ ofHom φI =
      ofHom ψI ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))
    {ψJ : C(𝒜'.regZeroSet J, 𝒜.regZeroSet J)}
    (hψJ : ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet J)) ≫ ofHom φJ =
      ofHom ψJ ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet J)))
    {gC : C(𝒜'.regLocusSlice h, 𝒜.regLocusSlice h)}
    {gW : C(𝒜'.regZeroSetSlice h, 𝒜.regZeroSetSlice h)}
    (hw : ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSetSlice h)) ≫ ofHom ψJ =
      ofHom gW ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))
    (hr : ofHom (𝒜'.regZeroSetSliceInclusion h) ≫ ofHom gC =
      ofHom gW ≫ ofHom (𝒜.regZeroSetSliceInclusion h))
    (hi : ofHom gC ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)) =
      ofHom (ContinuousMap.subtypeVal (𝒜'.regLocusSlice h)) ≫ ofHom φJ)
    (hfpW : ofHom gW ≫ ofHom (𝒜.regZeroSetSliceFootprint h) =
      ofHom (𝒜'.regZeroSetSliceFootprint h) ≫ ofHom ψI)
    (hfpC : ofHom gC ≫ ofHom (𝒜.regLocusSliceFootprint h) =
      ofHom (𝒜'.regLocusSliceFootprint h) ≫ ofHom φI)
    (hC : letI := 𝒜'.regLocusChartedSpace J
      letI := 𝒜'.regLocusChartedSpace I
      letI := 𝒜.regLocusChartedSpace J
      letI := 𝒜.regLocusChartedSpace I
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom gC)).map
          (𝒜.regLocusSliceNormalOrientationIso k h).hom ≫
        (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) hfpC).hom.app
          (orientationSheaf k (𝒜.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≫
        (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜'.regLocusSliceFootprint h))).map
          (𝒜'.regLocusOrientationPullbackIso 𝒜 k hI hφI).hom =
      (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
          (ofHom gC)).hom.app
          ((Sheaf.pullback (ModuleCat.{w} k)
            (ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))).obj
            (orientationSheaf k (𝒜.regLocus J)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J)))) ≫
        (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) hi).hom.app
              (orientationSheaf k (𝒜.regLocus J)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))) ≫
            (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
              (f := ofHom (ContinuousMap.subtypeVal (𝒜'.regLocusSlice h)))
              (g := ofHom φJ) rfl).inv.app
              (orientationSheaf k (𝒜.regLocus J)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))) ≫
            (Sheaf.pullback (ModuleCat.{w} k)
              (ofHom (ContinuousMap.subtypeVal (𝒜'.regLocusSlice h)))).map
              (𝒜'.regLocusOrientationPullbackIso 𝒜 k hJ hφJ).hom) ≫
        (𝒜'.regLocusSliceNormalOrientationIso k h).hom) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom gW)).map
        (𝒜.regZeroSetSliceNormalOrientationIso k h).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) hfpW).hom.app
        (𝒜.regZeroSetOrientationSheaf k I) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜'.regZeroSetSliceFootprint h))).map
        (𝒜'.regZeroSetOrientationPullbackIso 𝒜 k hI hψI hφI).hom =
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (ofHom gW)).hom.app
        ((Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).obj
          (𝒜.regZeroSetOrientationSheaf k J)) ≫
      (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) hw.symm).hom.app
            (𝒜.regZeroSetOrientationSheaf k J) ≫
          (Sheaf.pullback (ModuleCat.{w} k)
            (ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSetSlice h)))).map
            (𝒜'.regZeroSetOrientationPullbackIso 𝒜 k hJ hψJ hφJ).hom) ≫
      (𝒜'.regZeroSetSliceNormalOrientationIso k h).hom := by
  have key := Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm_id
    (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp h) (𝒜'.ofHom_subtypeVal_regZeroSetSlice_comp h)
    hψJ hw.symm hr.symm hi
    (𝒜.ofHom_regZeroSetSliceFootprint_comp h) (𝒜'.ofHom_regZeroSetSliceFootprint_comp h)
    hψI hfpW hfpC
    (RJ := 𝒜'.regLocusOrientationPullbackIso 𝒜 k hJ hφJ)
    (RI := 𝒜'.regLocusOrientationPullbackIso 𝒜 k hI hφI)
    (Φ := 𝒜.regLocusSliceNormalOrientationIso k h)
    (Φ' := 𝒜'.regLocusSliceNormalOrientationIso k h) (hC := hC)
  rw [regZeroSetSliceNormalOrientationIso_def, regZeroSetSliceNormalOrientationIso_def,
    regZeroSetOrientationPullbackIso_def, regZeroSetOrientationPullbackIso_def]
  exact key

end TauCeti.ImplicitAtlasWithBoundary

end
