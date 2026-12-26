/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.HomeomorphFinrank
public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetRelabelOrientation
public import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Basic
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The slice comparison on the slices of the regular loci under relabelling

Let `𝒜` be an implicit atlas with boundary indexed by `A`, `f : A' ↪ A` an embedding of index
types and `𝒜.relabel f hf` the relabelled atlas. For finite `I ⊆ J` in `A'`, write
`C' = (𝒜.relabel f hf).regLocusSlice h` for the slice of the regular locus of the relabelling at
`J` over that at `I`, `C = 𝒜.regLocusSlice h'` for the slice of `X_(f J)^reg` over `X_(f I)^reg`,
and `φ_C : C' ≃ₜ C` for the homeomorphism `regLocusSliceRelabelHomeomorph` between them.

`pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusRelabelOrientationIso` says that
the slice comparison `regLocusSliceNormalOrientationIso` commutes with the relabelling: `φ_C^*` of
the comparison of `𝒜` at `f I ⊆ f J`, followed on the target by the comparison
`regLocusRelabelOrientationIso` at `I` moved past the square of the footprint maps
(`regLocusSliceFootprint_regLocusSliceRelabelHomeomorph`), is the comparison of the relabelling
at `I ⊆ J`, preceded by `regLocusRelabelOrientationIso` at `J` inside the twist and by the
identification of the twisting lines `k ⊗ o(∏_(α ∈ J∖I) E_(f α)) ≅ k ⊗ o(E_(f J ∖ f I))` of the
linear equivalence `LinearEquiv.piFinsetMap` followed by `LinearEquiv.piFinsetCongr` for
`(J ∖ I).map f = f J ∖ f I`, which relates the two normal coordinates
(`piFinsetCongr_piFinsetMap_kuranishiSdiff_relabel`).

The proof combines the naturality of the slice isomorphism under a homeomorphism across models
(`SymplecticGeometry.IsNormalCoordinate`
`.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq`), for the
identity `X_J^reg → X_(f J)^reg`, with the compatibility (`SymplecticGeometry`
`.orientationSheafPullbackIsoOfFinrankEq_comm_orientationSheafPullbackIsoOfIsLocalHomeomorph`)
of the comparisons along homeomorphisms and along local homeomorphisms, for the square of the
footprint maps of the slices.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps
  `ψ_IJ`) and §5.2 (subatlases).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry Set Module MonoidalClosed
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A A' : Type w} [DecidableEq A] [DecidableEq A'] (f : A' ↪ A)
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)

variable (k : Type w) [CommRing k]

/-- **The slice comparison on the slices of the regular loci commutes with relabelling.** For
finite `I ⊆ J` in `A'`, let `C'` be the slice of the regular locus of the relabelled atlas at `J`
over that at `I`, `C` the slice of `X_(f J)^reg` over `X_(f I)^reg`, `φ_C : C' ≃ₜ C` the
homeomorphism `regLocusSliceRelabelHomeomorph`, `i`, `i'` the inclusions of `C`, `C'`, and
`ψ_C`, `ψ_C'` the footprint maps of the slices. Write `R_I`, `R_J` for the comparisons
`regLocusRelabelOrientationIso` of the orientation sheaves of the regular loci, and
`M : k ⊗ o(∏_(α ∈ J ∖ I) E_(f α)) ≃ k ⊗ o(E_(f J ∖ f I))` for the base change of
`LinearEquiv.orientationModuleEquiv` for `LinearEquiv.piFinsetMap` followed by
`LinearEquiv.piFinsetCongr` for `(J ∖ I).map f = f J ∖ f I`. Two morphisms from
`φ_C^* Hom(k ⊗ o(E_(f J ∖ f I)), i^* o_(X_(f J)^reg))` to `ψ_C'^* o_(X_I^reg)` agree:

* `φ_C^*` of `regLocusSliceNormalOrientationIso` of `𝒜` at `f I ⊆ f J`, then the identification
  `φ_C^* ψ_C^* ≅ ψ_C'^* χ^*` of `TopCat.Sheaf.pullbackCompIsoOfComm` for the square of the
  footprint maps, `χ` being the identity `X_I^reg → X_(f I)^reg`, then `ψ_C'^*` of `R_I`;
* the twist moved past `φ_C^*`, then the twist of the identification `φ_C^* i^* ≅ i'^* φ^*` of
  the pullbacks along the two factorizations of `C' → X_(f J)^reg`, `φ` being the identity
  `X_J^reg → X_(f J)^reg`, followed by `i'^*` of `R_J`; then the precomposition with `M`, and
  `regLocusSliceNormalOrientationIso` of the relabelled atlas at `I ⊆ J`. -/
theorem pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusRelabelOrientationIso
    {I J : Finset A'} (h : I ⊆ J) :
    letI := (𝒜.relabel f hf).regLocusChartedSpace J
    letI := (𝒜.relabel f hf).regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace (J.map f)
    letI := 𝒜.regLocusChartedSpace (I.map f)
    (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (𝒜.regLocusSliceRelabelHomeomorph f hf h).toContinuousMap)).map
        (𝒜.regLocusSliceNormalOrientationIso k (Finset.map_subset_map.2 h)).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (f := ofHom (𝒜.regLocusSliceRelabelHomeomorph f hf h).toContinuousMap)
        (g := ofHom (𝒜.regLocusSliceFootprint (Finset.map_subset_map.2 h)))
        (f' := ofHom ((𝒜.relabel f hf).regLocusSliceFootprint h))
        (g' := ofHom (Homeomorph.setCongr (𝒜.regLocus_relabel f hf I)).toContinuousMap)
        (by
          ext y
          exact congrArg Subtype.val
            (𝒜.regLocusSliceFootprint_regLocusSliceRelabelHomeomorph f hf h y))).hom.app
        (orientationSheaf k (𝒜.regLocus (I.map f))
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (I.map f)))) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom ((𝒜.relabel f hf).regLocusSliceFootprint h))).map
        (𝒜.regLocusRelabelOrientationIso f hf k I).hom =
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J.map f \ I.map f : Finset A)) → E α))))
        (ofHom (𝒜.regLocusSliceRelabelHomeomorph f hf h).toContinuousMap)).hom.app
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
          (𝒜.regLocusSlice (Finset.map_subset_map.2 h))))).obj
          (orientationSheaf k (𝒜.regLocus (J.map f))
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (J.map f))))) ≫
      (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J.map f \ I.map f : Finset A)) → E α))))).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := ofHom (𝒜.regLocusSliceRelabelHomeomorph f hf h).toContinuousMap)
            (g := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice (Finset.map_subset_map.2 h))))
            (h := ofHom (ContinuousMap.subtypeVal ((𝒜.relabel f hf).regLocusSlice h)) ≫
              ofHom (Homeomorph.setCongr (𝒜.regLocus_relabel f hf J)).toContinuousMap)
            (by
              ext y
              exact congrArg Subtype.val
                (𝒜.coe_regLocusSliceRelabelHomeomorph_apply_eq_setCongr f hf h y))).hom.app
            (orientationSheaf k (𝒜.regLocus (J.map f))
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (J.map f)))) ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := ofHom (ContinuousMap.subtypeVal ((𝒜.relabel f hf).regLocusSlice h)))
            (g := ofHom (Homeomorph.setCongr (𝒜.regLocus_relabel f hf J)).toContinuousMap)
            rfl).inv.app
            (orientationSheaf k (𝒜.regLocus (J.map f))
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (J.map f)))) ≫
          (Sheaf.pullback (ModuleCat.{w} k)
            (ofHom (ContinuousMap.subtypeVal ((𝒜.relabel f hf).regLocusSlice h)))).map
            (𝒜.regLocusRelabelOrientationIso f hf k J).hom) ≫
      (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          ((LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
            LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).orientationModuleEquiv.baseChange
            ℤ k _ _).toLinearMap))).app
        ((Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.subtypeVal ((𝒜.relabel f hf).regLocusSlice h)))).obj
          (orientationSheaf k ((𝒜.relabel f hf).regLocus J)
            (modelWithCornersHalfSpaceOrSelf ((𝒜.relabel f hf).regLocusDim J)))) ≫
      ((𝒜.relabel f hf).regLocusSliceNormalOrientationIso k h).hom := by
  let := (𝒜.relabel f hf).regLocusChartedSpace J
  let := (𝒜.relabel f hf).regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace (J.map f)
  let := 𝒜.regLocusChartedSpace (I.map f)
  have h' : I.map f ⊆ J.map f := Finset.map_subset_map.2 h
  have hC := 𝒜.isNormalCoordinate_regLocusSlice h'
  have hC' := (𝒜.relabel f hf).isNormalCoordinate_regLocusSlice h
  let := hC.chartedSpace
  let := hC'.chartedSpace
  have hdim : ∀ K : Finset A',
      finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin ((𝒜.relabel f hf).regLocusDim K)))) =
        finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim (K.map f))))) := fun K ↦ by
    rw [finrank_ulift, finrank_ulift, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      regLocusDim_relabel]
  -- the comparisons along the footprint maps of the slices and along `φ_C`
  have hfp :=
    orientationSheafPullbackIsoOfFinrankEq_comm_orientationSheafPullbackIsoOfIsLocalHomeomorph
    k (modelWithCornersHalfSpaceOrSelf ((𝒜.relabel f hf).regLocusDim I))
    (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (I.map f)))
    (modelWithCornersHalfSpaceOrSelf ((𝒜.relabel f hf).regLocusDim I))
    (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (I.map f)))
    (hdim I) (𝒜.regLocusSliceRelabelHomeomorph f hf h)
    (Homeomorph.setCongr (𝒜.regLocus_relabel f hf I)) (𝒜.regLocusSliceFootprint h')
    ((𝒜.relabel f hf).regLocusSliceFootprint h) (𝒜.isLocalHomeomorph_regLocusSliceFootprint h')
    ((𝒜.relabel f hf).isLocalHomeomorph_regLocusSliceFootprint h)
    (𝒜.regLocusSliceFootprint_regLocusSliceRelabelHomeomorph f hf h)
  -- the slice isomorphisms
  have hsl := hC.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq
    k hC' (hdim J) (hdim I)
    (Homeomorph.setCongr (𝒜.regLocus_relabel f hf J)) (𝒜.regLocusSliceRelabelHomeomorph f hf h)
    (𝒜.coe_regLocusSliceRelabelHomeomorph_apply_eq_setCongr f hf h)
    (LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
      LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).symm.toContinuousLinearEquiv
    (funext fun y ↦ by
      rw [Function.comp_apply, Function.comp_apply, Homeomorph.setCongr_apply,
        LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.eq_symm_apply,
        LinearEquiv.trans_apply]
      exact 𝒜.piFinsetCongr_piFinsetMap_kuranishiSdiff_relabel f hf I J y)
  simp only [LinearEquiv.toLinearEquiv_toContinuousLinearEquiv,
    LinearEquiv.orientationModuleEquiv_symm, LinearEquiv.baseChange_symm,
    LinearEquiv.symm_symm] at hsl
  rw [regLocusSliceNormalOrientationIso_hom, regLocusSliceNormalOrientationIso_hom,
    regLocusRelabelOrientationIso_def, regLocusRelabelOrientationIso_def]
  -- the comparison along the footprint maps, through the one along `φ_C`; the comparisons
  -- along `ψ_C` then cancel, and the slice isomorphisms are related by `hsl`
  simp only [← Category.assoc] at hfp
  rw [← Iso.comp_inv_eq] at hfp
  simp only [Category.assoc] at hfp
  rw [Functor.map_comp, Category.assoc, ← hfp, Iso.inv_hom_id_map_assoc, reassoc_of% hsl]

end TauCeti.ImplicitAtlasWithBoundary

end
