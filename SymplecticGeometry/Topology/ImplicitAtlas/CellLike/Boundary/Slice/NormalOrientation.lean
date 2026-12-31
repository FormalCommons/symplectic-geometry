/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Slice.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.HomeomorphInterior
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.InteriorLocalHomeomorph

/-!
# The slice comparisons of the closed strata of the boundary stratification and of `σ`

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by `(S, ∂S)`,
`𝒜' = 𝒜.boundaryAtlas` its boundary atlas and `σ' = σ.boundaryStratification`. For `h : I ⊆ J`
and a boundary face `s`, write `Y'_I`, `Y'_J` for the closed strata of `s` of `σ'` and `Y_I`,
`Y_J` for those of `σ`, `φ_I : Y'_I ≃ₜ Y_I` and `φ_J : Y'_J ≃ₜ Y_J` for
`boundaryRegStratumIicHomeomorph`, and `φ : D' ≃ₜ D` for the homeomorphism
`boundaryRegStratumSliceHomeomorph h s` between the parts `D' ⊆ Y'_J` and `D ⊆ Y_J` of the slices
of `𝒜'` and `𝒜`.

* `regStratumSliceNormalOrientationIso_boundaryStratification`: the slice comparison
  `regStratumSliceNormalOrientationIso` of `σ'` on `D'`, with the transports of orientation
  sheaves
  `TauCeti.IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`
  along `φ_J` (inside the twist) and along `φ_I` (after the footprint map), is the inverse image
  along `φ` of the slice comparison of `σ` on `D`, between the identifications of iterated
  inverse images around the squares `ofHom_subtypeVal_comp_boundaryRegStratumIicHomeomorph` and
  `ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph`. There is no sign.

It is the case `f = φ_J`, `f' = φ_I` of
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso_comm_of_homeomorph`
(`OrientationSheaf/Slice/InteriorLocalHomeomorph.lean`), whose hypotheses on the transports are
`pullback_map_orientationSheafPullbackIsoOfHomeomorph_hom_comp_pullbackIsoOfIsLocalHomeomorph`
(`OrientationSheaf/HomeomorphInterior.lean`). That lemma allows the slice `D'` and the normal
coordinate of `σ'` to equal `φ_J⁻¹(D)` (`boundaryRegStratumIic_preimage_regLocusSlice`) and
`ν ∘ φ_J` (`kuranishiSdiff_boundaryAtlas_regStratumIic_eq_comp`) only up to equality, and the
orientation sheaves to be read through `TauCeti.IsManifoldBoundaryPair.orientationSheaf_def`.
The proof follows that of `sliceNormalOrientationIso_regStratumIicOrientationIso`
(`CellLike/SliceTopStratum.lean`), which applies
`IsNormalCoordinate.sliceOrientationSheafIso_comm_of_isLocalHomeomorph` to the inclusions of
closed strata of full dimension.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

noncomputable section

open CategoryTheory MonoidalClosed Set Set.Notation TopCat SymplecticGeometry
open scoped TensorProduct

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  {I J : Finset A} (h : I ⊆ J) (s : bdS)

variable (k : Type u) [CommRing k]

/-- The twist by `k ⊗ o(E_(J∖I))`. -/
local notation3:max "𝕆 " I:max J:max =>
  ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))

open IsManifoldBoundaryPair in
/-- **The slice comparisons of the boundary stratification and of `σ`.** For `I ⊆ J` and a
boundary face `s`, write `D'` for the part of the slice of the boundary atlas in the closed stratum
`Y'_J` of `s` of `σ' = σ.boundaryStratification`, `D = Y_J^s ↓∩ C_IJ` for that of `σ`,
`i' : D' → Y'_J`, `i : D → Y_J^s` for the inclusions, `ψ' : D' → Y'_I`, `ψ : D → Y_I^s` for the
footprint maps, `φ_J`, `φ_I` for `boundaryRegStratumIicHomeomorph J s` and `… I s`, and
`φ : D' ≃ₜ D` for `boundaryRegStratumSliceHomeomorph h s`, so that `i' ≫ φ_J = φ ≫ i` and
`ψ' ≫ φ_I = φ ≫ ψ`. Write `θ_J : φ_J^* o_(Y_J^s) ≅ o_(Y'_J)` and `θ_I : φ_I^* o_(Y_I^s) ≅ o_(Y'_I)`
for the transports
`TauCeti.IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`.
Two morphisms of sheaves of `k`-modules on `D'`, from `Hom(k ⊗ o(E_(J∖I)), i'^* φ_J^* o_(Y_J^s))`
to `ψ'^* o_(Y'_I)`, agree:

* the twist of `i'^* θ_J`, followed by the slice comparison
  `regStratumSliceNormalOrientationIso` of `σ'`;
* the twist of the identification `i'^* φ_J^* ≅ φ^* i^*` of the first square
  (`TopCat.Sheaf.pullbackCompIsoOfComm`), the twist moved past `φ^*`
  (`TopCat.Sheaf.pullbackSheafComposeIso`), `φ^*` of the slice comparison of `σ`, the
  identification `φ^* ψ^* ≅ ψ'^* φ_I^*` of the second square, and `ψ'^* θ_I`.

There is no sign. -/
theorem regStratumSliceNormalOrientationIso_boundaryStratification :
    (sheafCompose _ (𝕆 I J)).map ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic J s ↓∩
          𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)))).map
        (IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
          (σ.isManifoldBoundaryPair_regStratumIic J s)
          (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic J s) rfl
          (σ.boundaryRegStratumIicHomeomorph J s)).hom) ≫
      (σ.boundaryStratification.regStratumSliceNormalOrientationIso k h s).hom =
    (sheafCompose _ (𝕆 I J)).map ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (σ.ofHom_subtypeVal_comp_boundaryRegStratumIicHomeomorph h s)).hom.app _) ≫
      (Sheaf.pullbackSheafComposeIso (𝕆 I J) (isoOfHomeo (X := of _) (Y := of _)
        (σ.boundaryRegStratumSliceHomeomorph h s)).hom).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
        (σ.boundaryRegStratumSliceHomeomorph h s)).hom).map
        (σ.regStratumSliceNormalOrientationIso k h s).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (σ.ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph h s)).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterFootprint h
          (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
        (IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
          (σ.isManifoldBoundaryPair_regStratumIic I s)
          (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I s) rfl
          (σ.boundaryRegStratumIicHomeomorph I s)).hom := by
  have hY := σ.isManifoldBoundaryPair_regStratumIic
  have hY' := σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic
  have hfp := σ.regLocusSliceFootprint_mem_regStratumIic_iff h (s : S)
  have hfp' := σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s
  let := (hY J s).chartedSpace
  let := (hY I s).chartedSpace
  let := (hY' J s).chartedSpace
  let := (hY' I s).chartedSpace
  rw [regStratumSliceNormalOrientationIso_hom, regStratumSliceNormalOrientationIso_hom]
  exact IsNormalCoordinate.sliceOrientationSheafIso_comm_of_homeomorph k rfl rfl
    (σ.boundaryRegStratumIicHomeomorph J s) (σ.boundaryRegStratumIicHomeomorph I s) _
    (isoOfHomeo_hom _) _ (isoOfHomeo_hom _) _ ((hY J s).orientationSheaf_def k) _
    ((hY' J s).orientationSheaf_def k) _ ((hY I s).orientationSheaf_def k) _
    ((hY' I s).orientationSheaf_def k) _ _ inferInstance inferInstance
    (pullback_map_orientationSheafPullbackIsoOfHomeomorph_hom_comp_pullbackIsoOfIsLocalHomeomorph
      k (hY J s) (hY' J s) _)
    (pullback_map_orientationSheafPullbackIsoOfHomeomorph_hom_comp_pullbackIsoOfIsLocalHomeomorph
      k (hY I s) (hY' I s) _)
    (σ.isNormalCoordinate_regStratumSlice h s)
    (σ.kuranishiSdiff_boundaryAtlas_regStratumIic_eq_comp s)
    (σ.boundaryRegStratumIic_preimage_regLocusSlice h s)
    (σ.boundaryStratification.isNormalCoordinate_regStratumSlice h s)
    _ (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h hfp) _
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isLocalHomeomorph_regLocusSliceInterFootprint h
      hfp') _ _ _

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
