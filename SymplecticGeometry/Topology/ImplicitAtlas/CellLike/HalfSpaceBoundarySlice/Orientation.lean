/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.HomeomorphFinrank
public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.HalfSpaceBoundary
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.HalfSpaceBoundarySlice.Basic
import TauCeti.Topology.Algebra.Module.Equiv.Basic

/-!
# The slice comparison on the boundary of a closed stratum, read in half-space models

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜`, let `I ⊆ J`, and
write `Y_J^t = σ.regStratumIic J t`, `∂Y_J^t = σ.regStratumIio J t` and `C_IJ = 𝒜.regLocusSlice h`.
Where the functional `f_I = halfSpaceFunctionalOrZero (dim t + m_I).toNat` is nonzero (so that
`f_J` is nonzero too), `CellLike/HalfSpaceBoundarySlice/Basic.lean` identifies the boundary slice
`S = {x : ∂(Y_J^t) | ↑x ∈ Y_J^t ↓∩ C_IJ}` of the half-space normal coordinate
`isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners` with the slice
`∂Y_J^t ↓∩ C_IJ` of `CellLike/StratumBoundarySlice.lean`, through
`TauCeti.IsManifoldBoundaryPair.boundaryPreimageHomeomorph`.

This file compares the two slice comparisons of orientation sheaves along that homeomorphism
`φ_C`: `regStratumIioSliceNormalOrientationIso`, between the orientation sheaves of `∂Y_J^t` and
`∂Y_I^t` for the charts `TauCeti.IsManifoldBoundaryPair.boundary`, and on `S` the slice
isomorphism `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso` of the normal
coordinate `SymplecticGeometry.IsNormalCoordinate.boundary`, followed by the inverse of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the footprint map
`regStratumSliceFootprintBoundary`, between the orientation sheaves of the manifold boundaries
charted on `ker f_J` and `ker f_I`. The orientation sheaves are carried between the two charts
through `TauCeti.IsManifoldBoundaryPair.boundaryHomeomorph` of `Y_J^t` and of `Y_I^t` by
`SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq`, as in
`TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso_of_ne_zero`.

## Main results

* `pullback_map_regStratumIioSliceNormalOrientationIso_hom`: the pullback along `φ_C` of the
  forward map of `regStratumIioSliceNormalOrientationIso`, followed by the transport of the
  orientation sheaf of `∂Y_I^t` along `boundaryHomeomorph`, is the transport of the orientation
  sheaf of `∂Y_J^t` along `boundaryHomeomorph`, followed by the slice isomorphism of `S` and the
  inverse of `orientationSheafPullbackIsoOfIsLocalHomeomorph` for the footprint map.
* `restrictModelWithCornersBoundary_boundarySliceHomeomorph_apply` (and in `TopCat`
  `isoOfHomeo_hom_boundarySliceHomeomorph_comp_ofHom_restrictModelWithCornersBoundary`): writing
  `C' = Y_J^t ↓∩ C_IJ` and `β : S ≃ₜ ∂C'` for
  `SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph`, the restriction of the
  footprint map `C' → Y_I^t` to the manifold boundaries, after `β`, is the footprint map
  `regStratumSliceFootprintBoundary` of the boundary slice.
* `regStratumBoundarySliceFootprintOrientationSheafIso`: the isomorphism
  `φ_C^* ψ^* o_(∂Y_I^t) ≅ ψ'^* o_(∂Y_I)` of sheaves on `S`, for the footprint map `ψ` of
  `∂Y_J^t ↓∩ C_IJ`: the identification of the square
  `ofHom_regStratumSliceFootprintBoundary_comp_boundaryHomeomorph`, followed by the transport of
  the orientation sheaf of `∂Y_I^t` along `boundaryHomeomorph` of `Y_I^t`.
* `regStratumBoundarySliceOrientationSheafIso`: the isomorphism `β^* o_(∂C') ≅ ψ'^* o_(∂Y_I)` of
  sheaves on `S`, the transport along `β` followed by the inverse of
  `orientationSheafPullbackIsoOfIsLocalHomeomorph` for the footprint map `ψ'`.

The proof applies `SymplecticGeometry.IsNormalCoordinate`'s lemma
`pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq` along
`boundaryHomeomorph` of `Y_J^t`, with the identity as the linear equivalence and
`kuranishiSdiff_regStratumIio_comp_boundaryHomeomorph` as its hypothesis on the normal
coordinates, and `SymplecticGeometry`'s lemma
`orientationSheafPullbackIsoOfFinrankEq_comm_orientationSheafPullbackIsoOfIsLocalHomeomorph`
to the square of the footprint maps. It follows the comparison
`TauCeti.ImplicitAtlasWithBoundary.pushforward_map_sliceOrientationSheafIso_regLocusSlice_boundary`
of `ImplicitAtlas/Boundary/SliceOrientationSheaf.lean` for the slices of the regular loci.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6) and Appendix A.6.
-/

public section

noncomputable section

open CategoryTheory Set Topology TopCat SymplecticGeometry TensorProduct Set.Notation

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
  (k : Type u) [CommRing k]

/-- **The footprint side of the boundary slice, read in the charts of `∂Y_I^t`.** Let `I ⊆ J` with
`f_I = halfSpaceFunctionalOrZero (dim t + m_I).toNat ≠ 0`. Write `φ_C : S ≃ₜ ∂Y_J^t ↓∩ C_IJ` for
`boundaryPreimageHomeomorph` of `Y_J^t` from the boundary slice `S`, `ψ` for the footprint map of
`∂Y_J^t ↓∩ C_IJ`, `φ_I` for `boundaryHomeomorph` of `Y_I^t` and `ψ'` for
`regStratumSliceFootprintBoundary`, so that `φ_C ≫ ψ = ψ' ≫ φ_I`
(`ofHom_regStratumSliceFootprintBoundary_comp_boundaryHomeomorph`). This is the isomorphism of
sheaves of `k`-modules on `S` from `φ_C^* ψ^* o_(∂Y_I^t)` to `ψ'^* o_(∂Y_I)`, `o_(∂Y_I^t)` being
the orientation sheaf of the charts `TauCeti.IsManifoldBoundaryPair.boundary` and `o_(∂Y_I)` that
of the manifold boundary of `Y_I^t` for the half-space model of `f_I`, charted on `ker f_I`: the
identification `φ_C^* ψ^* ≅ ψ'^* φ_I^*` of that square (`TopCat.Sheaf.pullbackCompIsoOfComm`),
followed by `ψ'^*` of the reading `TauCeti.IsManifoldBoundaryPair.orientationSheaf_def` of
`o_(∂Y_I^t)` in its charts and of the transport `orientationSheafPullbackIsoOfFinrankEq` along
`φ_I` (`regStratumBoundarySliceFootprintOrientationSheafIso_def`). -/
def regStratumBoundarySliceFootprintOrientationSheafIso {I J : Finset A} (h : I ⊆ J) (t : S)
    (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((σ.isManifoldBoundaryPair_regStratumIic J
        t).boundaryPreimageHomeomorph
          (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)
          (𝒜.regLocusSlice h)).toContinuousMap)).obj
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)))).obj
          ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf k)) ≅
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceFootprintBoundary h t hf))).obj
        (orientationSheaf k
          (((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
            ).halfSpaceModelWithCorners hf).boundary (σ.regStratumIic I t))
          (modelWithCornersSelf ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{u}
            (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat :
              ULift.{u} (EuclideanSpace ℝ
                (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)) →ₗ[ℝ] ℝ)))) :=
  letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
  letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
  letI := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
  (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
      (σ.ofHom_regStratumSliceFootprintBoundary_comp_boundaryHomeomorph h t hf).symm).app
      ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf k) ≪≫
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceFootprintBoundary h t hf))).mapIso
      ((Sheaf.pullback (ModuleCat.{u} k) (ofHom ((σ.isManifoldBoundaryPair_regStratumIic I
          t).boundaryHomeomorph hf).toContinuousMap)).mapIso
          (eqToIso ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf_def
            k)) ≪≫
        orientationSheafPullbackIsoOfFinrankEq k _
          (modelWithCornersHalfSpaceOrSelf.{u}
            (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
          (finrank_ker_halfSpaceFunctionalOrZero_toNat
            (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)))
          ((σ.isManifoldBoundaryPair_regStratumIic I t).boundaryHomeomorph hf))

/-- `regStratumBoundarySliceFootprintOrientationSheafIso` is the identification of the square
`ofHom_regStratumSliceFootprintBoundary_comp_boundaryHomeomorph`, followed by `ψ'^*` of the
reading of the orientation sheaf of `∂Y_I^t` in its charts and of the transport along
`boundaryHomeomorph` of `Y_I^t`. -/
theorem regStratumBoundarySliceFootprintOrientationSheafIso_def {I J : Finset A} (h : I ⊆ J)
    (t : S) (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    σ.regStratumBoundarySliceFootprintOrientationSheafIso k h t hf =
      letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
      letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
      letI := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
          (σ.ofHom_regStratumSliceFootprintBoundary_comp_boundaryHomeomorph h t hf).symm).app
          ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf k) ≪≫
        (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (σ.regStratumSliceFootprintBoundary h t hf))).mapIso
          ((Sheaf.pullback (ModuleCat.{u} k) (ofHom ((σ.isManifoldBoundaryPair_regStratumIic I
              t).boundaryHomeomorph hf).toContinuousMap)).mapIso
              (eqToIso ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf_def
                k)) ≪≫
            orientationSheafPullbackIsoOfFinrankEq k _
              (modelWithCornersHalfSpaceOrSelf.{u}
                (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
              (finrank_ker_halfSpaceFunctionalOrZero_toNat
                (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)))
              ((σ.isManifoldBoundaryPair_regStratumIic I t).boundaryHomeomorph hf)) :=
  (rfl)

/-- The forward map of `regStratumBoundarySliceFootprintOrientationSheafIso`: the identification
of the square `ofHom_regStratumSliceFootprintBoundary_comp_boundaryHomeomorph` at the orientation
sheaf of `∂Y_I^t`, followed by `ψ'^*` of the forward maps of the reading of that sheaf in its
charts and of the transport along `boundaryHomeomorph` of `Y_I^t`. -/
theorem regStratumBoundarySliceFootprintOrientationSheafIso_hom {I J : Finset A} (h : I ⊆ J)
    (t : S) (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    (σ.regStratumBoundarySliceFootprintOrientationSheafIso k h t hf).hom =
      letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
      letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
      letI := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
          (σ.ofHom_regStratumSliceFootprintBoundary_comp_boundaryHomeomorph h t hf).symm).hom.app
          ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf k) ≫
        (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (σ.regStratumSliceFootprintBoundary h t hf))).map
          ((Sheaf.pullback (ModuleCat.{u} k) (ofHom ((σ.isManifoldBoundaryPair_regStratumIic I
              t).boundaryHomeomorph hf).toContinuousMap)).map
              (eqToHom ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf_def
                k)) ≫
            (orientationSheafPullbackIsoOfFinrankEq k _
              (modelWithCornersHalfSpaceOrSelf.{u}
                (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
              (finrank_ker_halfSpaceFunctionalOrZero_toNat
                (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)))
              ((σ.isManifoldBoundaryPair_regStratumIic I t).boundaryHomeomorph hf)).hom) :=
  (rfl)

/-- **The slice comparison on `∂Y_J^t ↓∩ C_IJ` is the slice comparison of the boundary slice.**
Let `I ⊆ J` with `f_I = halfSpaceFunctionalOrZero (dim t + m_I).toNat ≠ 0`. Write
`φ_C : S ≃ₜ ∂Y_J^t ↓∩ C_IJ` for `boundaryPreimageHomeomorph` of `Y_J^t` from the boundary slice
`S` of `isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners`, `φ_J` and `φ_I` for
`boundaryHomeomorph` of `Y_J^t` and `Y_I^t`, `i`, `i'` for the inclusions of
`∂Y_J^t ↓∩ C_IJ` and `S`, `ψ` for the footprint map of `∂Y_J^t ↓∩ C_IJ` and `ψ'` for
`regStratumSliceFootprintBoundary`, so that `ψ ∘ φ_C = φ_I ∘ ψ'`. Then two morphisms
`φ_C^* Hom(Λ, i^* o_(∂Y_J^t)) ⟶ ψ'^* o_(∂Y_I)` agree, `o_(∂Y_I)` being the orientation sheaf of
the manifold boundary of `Y_I^t` charted on `ker f_I`:

* `φ_C^*` of the forward map of `regStratumIioSliceNormalOrientationIso`, then the identification
  `φ_C^* ψ^* ≅ ψ'^* φ_I^*` (`TopCat.Sheaf.pullbackCompIsoOfComm`) and `ψ'^*` of the transport
  `orientationSheafPullbackIsoOfFinrankEq` along `φ_I`, which make up
  `regStratumBoundarySliceFootprintOrientationSheafIso`;
* the twist moved past `φ_C^*`, the twist of the identification `φ_C^* i^* ≅ i'^* φ_J^*` and of
  `i'^*` of the transport along `φ_J`, then the slice isomorphism of `S` for the normal coordinate
  `IsNormalCoordinate.boundary`, and the inverse of `orientationSheafPullbackIsoOfIsLocalHomeomorph`
  for `ψ'` (`isLocalHomeomorph_regStratumSliceFootprintBoundary`).

The orientation sheaves of `∂Y_J^t` and `∂Y_I^t` are read in their charts through
`TauCeti.IsManifoldBoundaryPair.orientationSheaf_def`. -/
theorem pullback_map_regStratumIioSliceNormalOrientationIso_hom {I J : Finset A} (h : I ⊆ J)
    (t : S) (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).boundary.chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
    letI := (σ.isNormalCoordinate_regStratumIioSlice h t).chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
      hf).boundary.chartedSpace
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((σ.isManifoldBoundaryPair_regStratumIic J
        t).boundaryPreimageHomeomorph
          (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)
          (𝒜.regLocusSlice h)).toContinuousMap)).map
        (σ.regStratumIioSliceNormalOrientationIso k h t).hom ≫
      (σ.regStratumBoundarySliceFootprintOrientationSheafIso k h t hf).hom =
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (ofHom ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryPreimageHomeomorph
          (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)
          (𝒜.regLocusSlice h)).toContinuousMap)).hom.app
        (σ.regStratumIioSliceOrientationSheaf k h t) ≫
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
            (f := ofHom ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryPreimageHomeomorph
              (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)
              (𝒜.regLocusSlice h)).toContinuousMap)
            (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))
            (h := ofHom (ContinuousMap.subtypeVal _) ≫
              ofHom ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryHomeomorph
                (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t)
                  hf)).toContinuousMap)
            (by ext x; simp)).hom.app
            ((σ.isManifoldBoundaryPair_regStratumIic J t).boundary.orientationSheaf k) ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := ofHom (ContinuousMap.subtypeVal _))
            (g := ofHom ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryHomeomorph
                (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t)
                  hf)).toContinuousMap) rfl).inv.app
            ((σ.isManifoldBoundaryPair_regStratumIic J t).boundary.orientationSheaf k) ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
              {x : ((halfSpaceFunctionalOrZero
                (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).halfSpaceModelWithCorners
                  (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t)
                    hf)).boundary (σ.regStratumIic J t) |
                (x : σ.regStratumIic J t) ∈ σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h}))).map
            ((Sheaf.pullback (ModuleCat.{u} k) (ofHom ((σ.isManifoldBoundaryPair_regStratumIic J
                t).boundaryHomeomorph
                (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t)
                  hf)).toContinuousMap)).map
                (eqToHom ((σ.isManifoldBoundaryPair_regStratumIic J
                  t).boundary.orientationSheaf_def k)) ≫
              (orientationSheafPullbackIsoOfFinrankEq k _
                (modelWithCornersHalfSpaceOrSelf.{u}
                  (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
                (finrank_ker_halfSpaceFunctionalOrZero_toNat
                  (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)))
                ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryHomeomorph
                  (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t)
                    hf))).hom)) ≫
      ((σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
        hf).boundary.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        (modelWithCornersSelf ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{u}
          (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat :
            ULift.{u} (EuclideanSpace ℝ
              (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)) →ₗ[ℝ] ℝ)))
        (modelWithCornersSelf ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{u}
          (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat :
            ULift.{u} (EuclideanSpace ℝ
              (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)) →ₗ[ℝ] ℝ)))
        (σ.regStratumSliceFootprintBoundary h t hf)
        (σ.isLocalHomeomorph_regStratumSliceFootprintBoundary h t hf)).inv := by
  let := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic J t).boundary.chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
  let := (σ.isNormalCoordinate_regStratumIioSlice h t).chartedSpace
  let := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
    hf).boundary.chartedSpace
  have hfJ := halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf
  -- the naturality of the slice isomorphisms along `boundaryHomeomorph` of `Y_J^t`
  -- the lemma's name is too long to be indented
  open IsNormalCoordinate in
  have key :=
pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq k
      (σ.isNormalCoordinate_regStratumIioSlice h t)
      (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t hf).boundary
      (finrank_ker_halfSpaceFunctionalOrZero_toNat
        (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)))
      (finrank_ker_halfSpaceFunctionalOrZero_toNat
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)))
      ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryHomeomorph hfJ)
      ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryPreimageHomeomorph hfJ
        (𝒜.regLocusSlice h))
      (fun x ↦ (σ.isManifoldBoundaryPair_regStratumIic J t).coe_boundaryPreimageHomeomorph_apply
        hfJ _ x)
      (ContinuousLinearEquiv.refl ℝ _)
      (σ.kuranishiSdiff_regStratumIio_comp_boundaryHomeomorph I J t hfJ)
  -- the square of the footprint maps
  have comm :=
    orientationSheafPullbackIsoOfFinrankEq_comm_orientationSheafPullbackIsoOfIsLocalHomeomorph k
      (I₁ := modelWithCornersSelf ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{u}
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat :
          ULift.{u} (EuclideanSpace ℝ
            (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)) →ₗ[ℝ] ℝ)))
      (J₁ := modelWithCornersSelf ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{u}
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat :
          ULift.{u} (EuclideanSpace ℝ
            (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)) →ₗ[ℝ] ℝ)))
      (I₂ := modelWithCornersHalfSpaceOrSelf.{u}
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
      (J₂ := modelWithCornersHalfSpaceOrSelf.{u}
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
      (finrank_ker_halfSpaceFunctionalOrZero_toNat
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)))
      ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryPreimageHomeomorph hfJ
        (𝒜.regLocusSlice h))
      ((σ.isManifoldBoundaryPair_regStratumIic I t).boundaryHomeomorph hf)
      _ _ (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t))
      (σ.isLocalHomeomorph_regStratumSliceFootprintBoundary h t hf)
      (fun x ↦ (σ.boundaryHomeomorph_regStratumSliceFootprintBoundary_apply h t hf x).symm)
  rw [regStratumIioSliceNormalOrientationIso_hom,
    regStratumBoundarySliceFootprintOrientationSheafIso_hom]
  -- unfold the names of the sheaves, so that `generalize` below finds the orientation sheaves:
  -- `dsimp only` with their `_def` lemmas leaves occurrences that `generalize` then misses
  unfold regStratumIioSliceTwistedOrientationSheaf regStratumIioSliceOrientationSheaf
  simp only [Functor.map_comp, Category.assoc]
  -- the orientation sheaves of `∂Y_J^t` and `∂Y_I^t` are those of their charts: replace them
  generalize (σ.isManifoldBoundaryPair_regStratumIic J t).boundary.orientationSheaf_def k = pJ
  generalize (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf_def k = pI
  generalize (σ.isManifoldBoundaryPair_regStratumIic J t).boundary.orientationSheaf k = OJ at pJ ⊢
  generalize (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf k = OI at pI ⊢
  subst pJ pI
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [← Category.assoc] at comm
  rw [← Iso.comp_inv_eq] at comm
  rw [← comm]
  simp only [Category.assoc, Iso.inv_hom_id_map_assoc]
  rw [reassoc_of% key]
  -- the twist by the identity of the orientation line of `E_(J ∖ I)` is the identity
  simp only [ContinuousLinearEquiv.toLinearEquiv_refl, LinearEquiv.orientationModuleEquiv_refl]
  have hM : (LinearEquiv.baseChange ℤ k _ _ (LinearEquiv.refl ℤ
      (orientationModule ((α : (J \ I : Finset A)) → E α)))).symm.toLinearMap = LinearMap.id := by
    rw [← LinearEquiv.one_eq_refl, LinearEquiv.baseChange_one]
    rfl
  simp only [hM, ModuleCat.ofHom_id, MonoidalClosed.pre_id, sheafCompose_id,
    NatTrans.id_app, Category.id_comp, CategoryTheory.Functor.map_comp,
    Category.assoc]
  -- `erw`: the identity left on the right, the image of `eqToHom` of `orientationSheaf_def` of
  -- `∂Y_J^t`, is not matched syntactically by `Functor.map_id` in `rw` or `simp`
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- **The footprint map on the boundary slice restricts that of the slice.** Let `I ⊆ J` with
`f_I = halfSpaceFunctionalOrZero (dim t + m_I).toNat ≠ 0`, `C' = Y_J^t ↓∩ C_IJ` charted on the
half-space of `f_I` by `isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners`, and
`β : S ≃ₜ ∂C'` the homeomorphism `SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph`
from the boundary slice `S`. The restriction to the manifold boundaries
(`IsLocalHomeomorph.restrictModelWithCornersBoundary`) of the footprint map `C' → Y_I^t`, at
`β x`, is `regStratumSliceFootprintBoundary` at `x`. -/
theorem restrictModelWithCornersBoundary_boundarySliceHomeomorph_apply {I J : Finset A}
    (h : I ⊆ J) (t : S) (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0)
    (x : letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
      {x : ((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat
        ).halfSpaceModelWithCorners
          (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)).boundary
        (σ.regStratumIic J t) |
          (x : σ.regStratumIic J t) ∈ σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h}) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t hf).chartedSpace
    (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)).restrictModelWithCornersBoundary
        ((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
          ).halfSpaceModelWithCorners hf)
        ((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
          ).halfSpaceModelWithCorners hf) rfl
        ((σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
          hf).boundarySliceHomeomorph x) =
      σ.regStratumSliceFootprintBoundary h t hf x := by
  let := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
  let := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t hf).chartedSpace
  have hx : ((σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
      hf).boundarySliceHomeomorph x : σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h) =
        ⟨x, x.property⟩ :=
    Subtype.ext (IsNormalCoordinate.coe_coe_boundarySliceHomeomorph_apply _ x)
  apply Subtype.ext
  rw [IsLocalHomeomorph.coe_restrictModelWithCornersBoundary_apply, hx,
    coe_regStratumSliceFootprintBoundary_apply]

/-- **The footprint map on the boundary slice restricts that of the slice**, in `TopCat`: the
homeomorphism `β : S ≃ₜ ∂C'` of `SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph`,
as the isomorphism `TopCat.isoOfHomeo`, followed by the restriction to the manifold boundaries of
the footprint map `C' → Y_I^t`, is `regStratumSliceFootprintBoundary`. -/
theorem isoOfHomeo_hom_boundarySliceHomeomorph_comp_ofHom_restrictModelWithCornersBoundary
    {I J : Finset A} (h : I ⊆ J) (t : S) (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t hf).chartedSpace
    (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
        (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
          hf).boundarySliceHomeomorph).hom ≫
        ofHom ((𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)).restrictModelWithCornersBoundary
          ((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
            ).halfSpaceModelWithCorners hf)
          ((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
            ).halfSpaceModelWithCorners hf) rfl) =
      ofHom (σ.regStratumSliceFootprintBoundary h t hf) := by
  ext x : 1
  exact σ.restrictModelWithCornersBoundary_boundarySliceHomeomorph_apply h t hf x

/-- **The orientation sheaf comparison on the boundary slice.** Let `I ⊆ J` with
`f_I = halfSpaceFunctionalOrZero (dim t + m_I).toNat ≠ 0`, `C' = Y_J^t ↓∩ C_IJ` charted on the
half-space of `f_I` by `isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners`, `∂C'` its
manifold boundary charted on `ker f_I`, `S` the boundary slice charted on `ker f_I` by the normal
coordinate `SymplecticGeometry.IsNormalCoordinate.boundary`, `β : S ≃ₜ ∂C'` the homeomorphism
`SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph` and
`ψ' = regStratumSliceFootprintBoundary`. This is the isomorphism of sheaves of `k`-modules on `S`
from `β^* o_(∂C')` to `ψ'^* o_(∂Y_I^t)`, `∂Y_I^t` being the manifold boundary of `Y_I^t` for the
half-space model of `f_I`, charted on `ker f_I`: the transport
`SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` along `β`, followed by the inverse of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for `ψ'`
(`regStratumBoundarySliceOrientationSheafIso_def`). -/
def regStratumBoundarySliceOrientationSheafIso {I J : Finset A} (h : I ⊆ J) (t : S)
    (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t hf).chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
      hf).boundary.chartedSpace
    (Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
          hf).boundarySliceHomeomorph.toContinuousMap)).obj
        (orientationSheaf k
          (((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
            ).halfSpaceModelWithCorners hf).boundary (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h))
          (modelWithCornersSelf ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{u}
            (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat :
              ULift.{u} (EuclideanSpace ℝ
                (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)) →ₗ[ℝ] ℝ)))) ≅
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceFootprintBoundary h t hf))).obj
        (orientationSheaf k
          (((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
            ).halfSpaceModelWithCorners hf).boundary (σ.regStratumIic I t))
          (modelWithCornersSelf ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{u}
            (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat :
              ULift.{u} (EuclideanSpace ℝ
                (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)) →ₗ[ℝ] ℝ)))) :=
  letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
  letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
  letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t hf).chartedSpace
  letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
    hf).boundary.chartedSpace
  orientationSheafPullbackIsoOfFinrankEq k
      (modelWithCornersSelf ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{u}
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat :
          ULift.{u} (EuclideanSpace ℝ
            (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)) →ₗ[ℝ] ℝ)))
      (modelWithCornersSelf ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{u}
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat :
          ULift.{u} (EuclideanSpace ℝ
            (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)) →ₗ[ℝ] ℝ))) rfl
      (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
        hf).boundarySliceHomeomorph ≪≫
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k
      (modelWithCornersSelf ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{u}
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat :
          ULift.{u} (EuclideanSpace ℝ
            (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)) →ₗ[ℝ] ℝ)))
      (modelWithCornersSelf ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{u}
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat :
          ULift.{u} (EuclideanSpace ℝ
            (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)) →ₗ[ℝ] ℝ)))
      (σ.regStratumSliceFootprintBoundary h t hf)
      (σ.isLocalHomeomorph_regStratumSliceFootprintBoundary h t hf)).symm

/-- `regStratumBoundarySliceOrientationSheafIso` is the transport
`SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` along `β`, followed by the inverse of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for
`regStratumSliceFootprintBoundary`. -/
theorem regStratumBoundarySliceOrientationSheafIso_def {I J : Finset A} (h : I ⊆ J) (t : S)
    (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    σ.regStratumBoundarySliceOrientationSheafIso k h t hf =
      letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
      letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
      letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t hf).chartedSpace
      letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
        hf).boundary.chartedSpace
      orientationSheafPullbackIsoOfFinrankEq k
          (modelWithCornersSelf ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{u}
            (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat :
              ULift.{u} (EuclideanSpace ℝ
                (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)) →ₗ[ℝ] ℝ)))
          (modelWithCornersSelf ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{u}
            (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat :
              ULift.{u} (EuclideanSpace ℝ
                (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)) →ₗ[ℝ] ℝ))) rfl
          (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
            hf).boundarySliceHomeomorph ≪≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          (modelWithCornersSelf ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{u}
            (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat :
              ULift.{u} (EuclideanSpace ℝ
                (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)) →ₗ[ℝ] ℝ)))
          (modelWithCornersSelf ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{u}
            (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat :
              ULift.{u} (EuclideanSpace ℝ
                (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)) →ₗ[ℝ] ℝ)))
          (σ.regStratumSliceFootprintBoundary h t hf)
          (σ.isLocalHomeomorph_regStratumSliceFootprintBoundary h t hf)).symm :=
  (rfl)

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
