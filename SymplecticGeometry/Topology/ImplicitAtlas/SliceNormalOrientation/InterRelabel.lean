/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Relabel
import SymplecticGeometry.Topology.Sheaves.Pullback.Prism
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The restricted slice comparison under relabelling

Let `𝒜` be an implicit atlas with boundary indexed by `A`, `f : A' ↪ A` an embedding of index
types and `𝒜.relabel f hf` the relabelled atlas. For finite `I ⊆ J` in `A'`, write
`h' = Finset.map_subset_map.2 h`, `C'` for the slice of the regular locus of the relabelling at
`J` over that at `I`, and `C` for the slice of `X_(f J)^reg` over `X_(f I)^reg`.

Take sets `Y` of the regular locus of the relabelling at `J` and `Z` of `X_(f J)^reg` that the
identity `X_J^reg → X_(f J)^reg` matches, and likewise `Y'` and `Z'` at `I`, such that the
restricted slice comparison `regLocusSliceInterNormalOrientationIso` is defined on `Y ↓∩ C'`; it
is then defined on `Z ↓∩ C` too (`regLocusSliceFootprint_mem_iff_of_relabel`). This file shows
that the two restricted comparisons agree under the relabelling:

* `pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_regLocusRelabelOrientationIso`:
  the compatibility of the restricted comparisons, along the homeomorphisms
  `regLocusSubtypeRelabelHomeomorph : Y ≃ₜ Z` and
  `regLocusSliceInterRelabelHomeomorph : Y ↓∩ C' ≃ₜ Z ↓∩ C` and their squares
  (`SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetRelabel.Basic`).

The compatibility on the whole slice is
`pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusRelabelOrientationIso`
(`SliceNormalOrientation/Relabel.lean`). The proof restricts it to `Y ↓∩ C'` with
`TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm`
(`SymplecticGeometry.Topology.Sheaves.Pullback.Prism`), as
`pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetRelabelOrientationIso`
(`SliceNormalOrientation/ZeroSetRelabel.lean`) does for the regular zero sets.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps
  `ψ_IJ`) and §5.2 (subatlases).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry Set MonoidalClosed Set.Notation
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

/-! ### The compatibility of the restricted slice comparisons -/

variable (k : Type w) [CommRing k]

/-- **The restricted slice comparison commutes with relabelling.** For finite `I ⊆ J` in `A'`,
let `C'` be the slice of the regular locus of the relabelled atlas at `J` over that at `I` and
`C` the slice of `X_(f J)^reg` over `X_(f I)^reg`. Let `Y`, `Y'` be sets of the regular loci of
the relabelling at `J` and `I`, and `Z`, `Z'` sets of `X_(f J)^reg` and `X_(f I)^reg`, such that
`regLocusSliceInterNormalOrientationIso` is defined for `Y`, `Y'` (`hY`), and such that the
identities `X_J^reg → X_(f J)^reg` and `X_I^reg → X_(f I)^reg` match
`Y` with `Z` (`hYZ`) and `Y'` with `Z'` (`hYZ'`). The comparison is then also defined for `Z`,
`Z'` (`regLocusSliceFootprint_mem_iff_of_relabel`).

Write `e_W : Y ↓∩ C' ≃ₜ Z ↓∩ C` for `regLocusSliceInterRelabelHomeomorph`, `e : Y ≃ₜ Z` and
`e' : Y' ≃ₜ Z'` for `regLocusSubtypeRelabelHomeomorph`, `ψ`, `ψ'` for the footprint maps
`regLocusSliceInterFootprint` of `Z ↓∩ C` and `Y ↓∩ C'`, `R_I`, `R_J` for
`regLocusRelabelOrientationIso`, and `M : k ⊗ o(∏_(α ∈ J ∖ I) E_(f α)) ≃ k ⊗ o(E_(f J ∖ f I))`
for the base change of `LinearEquiv.orientationModuleEquiv` for `LinearEquiv.piFinsetMap`
followed by `LinearEquiv.piFinsetCongr` for `(J ∖ I).map f = f J ∖ f I`. Two morphisms agree:

* `e_W^*` of `regLocusSliceInterNormalOrientationIso` of `𝒜` at `f I ⊆ f J`, then the
  identification `e_W^* ψ^* ≅ ψ'^* e'^*` for the square of the footprint maps
  (`ofHom_regLocusSliceInterRelabelHomeomorph_comp_regLocusSliceInterFootprint`), then `ψ'^*` of
  the restriction of `R_I` to `Y'` through the square of `e'` and the inclusions;
* the twist moved past `e_W^*`, then, inside the twist, the identification of the pullbacks along
  the square of `e_W`, `e` and the inclusions into `Y`, `Z`, followed by the restriction of `R_J`
  to `Y`; then the precomposition with `M`, and `regLocusSliceInterNormalOrientationIso` of the
  relabelled atlas at `I ⊆ J`. -/
theorem pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_regLocusRelabelOrientationIso
    {I J : Finset A'} (h : I ⊆ J)
    {Y : Set ((𝒜.relabel f hf).regLocus J)} {Y' : Set ((𝒜.relabel f hf).regLocus I)}
    {Z : Set (𝒜.regLocus (J.map f))} {Z' : Set (𝒜.regLocus (I.map f))}
    (hY : ∀ y : (𝒜.relabel f hf).regLocusSlice h,
      (𝒜.relabel f hf).regLocusSliceFootprint h y ∈ Y' ↔ (y : (𝒜.relabel f hf).regLocus J) ∈ Y)
    (hYZ : ∀ y, Homeomorph.setCongr (𝒜.regLocus_relabel f hf J) y ∈ Z ↔ y ∈ Y)
    (hYZ' : ∀ y, Homeomorph.setCongr (𝒜.regLocus_relabel f hf I) y ∈ Z' ↔ y ∈ Y') :
    letI := (𝒜.relabel f hf).regLocusChartedSpace J
    letI := (𝒜.relabel f hf).regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace (J.map f)
    letI := 𝒜.regLocusChartedSpace (I.map f)
    (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h hYZ).toContinuousMap)).map
        (𝒜.regLocusSliceInterNormalOrientationIso k (Finset.map_subset_map.2 h)
          (𝒜.regLocusSliceFootprint_mem_iff_of_relabel f hf h hY hYZ hYZ')).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (𝒜.ofHom_regLocusSliceInterRelabelHomeomorph_comp_regLocusSliceInterFootprint f hf h hY hYZ
          hYZ')).hom.app
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal Z'))).obj
          (orientationSheaf k (𝒜.regLocus (I.map f))
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (I.map f))))) ≫
      (Sheaf.pullback (ModuleCat.{w} k)
          (ofHom ((𝒜.relabel f hf).regLocusSliceInterFootprint h hY))).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
            (𝒜.ofHom_subtypeVal_comp_setCongr_regLocus_relabel_of_iff f hf I hYZ')).inv.app
            (orientationSheaf k (𝒜.regLocus (I.map f))
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (I.map f)))) ≫
          (Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal Y'))).map
            (𝒜.regLocusRelabelOrientationIso f hf k I).hom) =
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J.map f \ I.map f : Finset A)) → E α))))
        (ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h hYZ).toContinuousMap)).hom.app
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
            (Z ↓∩ 𝒜.regLocusSlice (Finset.map_subset_map.2 h))))).obj
          ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal Z))).obj
            (orientationSheaf k (𝒜.regLocus (J.map f))
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (J.map f)))))) ≫
      (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J.map f \ I.map f : Finset A)) → E α))))).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
            (𝒜.ofHom_regLocusSliceInterRelabelHomeomorph_comp_subtypeVal f hf h hYZ)).hom.app
            ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal Z))).obj
              (orientationSheaf k (𝒜.regLocus (J.map f))
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (J.map f))))) ≫
          (Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
              (Y ↓∩ (𝒜.relabel f hf).regLocusSlice h)))).map
            ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
                (𝒜.ofHom_subtypeVal_comp_setCongr_regLocus_relabel_of_iff f hf J hYZ)).inv.app
                (orientationSheaf k (𝒜.regLocus (J.map f))
                  (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (J.map f)))) ≫
              (Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal Y))).map
                (𝒜.regLocusRelabelOrientationIso f hf k J).hom)) ≫
      (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          ((LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
            LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).orientationModuleEquiv.baseChange
            ℤ k _ _).toLinearMap))).app
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
            (Y ↓∩ (𝒜.relabel f hf).regLocusSlice h)))).obj
          ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal Y))).obj
            (orientationSheaf k ((𝒜.relabel f hf).regLocus J)
              (modelWithCornersHalfSpaceOrSelf ((𝒜.relabel f hf).regLocusDim J))))) ≫
      ((𝒜.relabel f hf).regLocusSliceInterNormalOrientationIso k h hY).hom := by
  have hC := 𝒜.pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusRelabelOrientationIso
    f hf k h
  rw [regLocusSliceInterNormalOrientationIso_hom, regLocusSliceInterNormalOrientationIso_hom]
  have key := TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm
    (TopCat.ofHom_preimageValInclusion_comp_subtypeVal _ _).symm
    (TopCat.ofHom_preimageValInclusion_comp_subtypeVal _ _).symm
    (𝒜.ofHom_subtypeVal_comp_setCongr_regLocus_relabel_of_iff f hf J hYZ)
    (𝒜.ofHom_regLocusSliceInterRelabelHomeomorph_comp_subtypeVal f hf h hYZ)
    (𝒜.ofHom_regLocusSliceInterRelabelHomeomorph_comp_preimageValInclusion f hf h hYZ) _
    (𝒜.ofHom_preimageValInclusion_comp_regLocusSliceFootprint _
      (𝒜.regLocusSliceFootprint_mem_iff_of_relabel f hf h hY hYZ hYZ')).symm
    ((𝒜.relabel f hf).ofHom_preimageValInclusion_comp_regLocusSliceFootprint h hY).symm
    (𝒜.ofHom_subtypeVal_comp_setCongr_regLocus_relabel_of_iff f hf I hYZ')
    (𝒜.ofHom_regLocusSliceInterRelabelHomeomorph_comp_regLocusSliceInterFootprint f hf h hY hYZ
      hYZ') _
    _ _ _ _ _ _ _ _ _ _ _ 1 (by rw [one_zsmul]; exact hC)
  rw [one_zsmul] at key
  exact key

end TauCeti.ImplicitAtlasWithBoundary

end
