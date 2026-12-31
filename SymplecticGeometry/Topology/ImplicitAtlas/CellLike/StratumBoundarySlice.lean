/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation.Basic

/-!
# The slice in the boundary of a closed stratum along the footprint maps

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a preorder `S`
with dimension function `dim` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`), and
let `I ⊆ J`. Write `Y_I^t = σ.regStratumIic I t` for the closed stratum of `t` in the regular
locus `X_I^reg`, and `∂Y_I^t = σ.regStratumIio I t` for its boundary, a manifold of dimension
`dim t + m_I - 1` without boundary (`TauCeti.IsManifoldBoundaryPair.boundary` of
`isManifoldBoundaryPair_regStratumIic`), charted by `TauCeti.IsManifoldBoundaryPair.chartedSpace`.
Write `C_IJ = regLocusSlice h` for the slice of `X_J^reg` over `X_I^reg` and
`ψ_IJ = regLocusSliceFootprint h` for its footprint map. This file does for `∂Y_J^t` what
`CellLike/SliceOrientation/Basic.lean` does for `Y_J^t`.

* `regLocusSliceFootprint_mem_regStratumIio_iff`: `C_IJ ∩ ∂Y_J^t` is the part of `C_IJ` that
  `ψ_IJ` sends into `∂Y_I^t`, since `ψ_IJ` preserves the strata (`stratum_regLocusSliceFootprint`).
  So the footprint map `regLocusSliceInterFootprint` of `ImplicitAtlas/NormalCoordinate.lean`, for
  `Y = ∂Y_J^t` and `Y' = ∂Y_I^t`, maps the slice `σ.regStratumIio J t ↓∩ regLocusSlice h` into
  `∂Y_I^t`, and is a local homeomorphism.
* `isNormalCoordinate_regStratumIioSlice`: `s_(J ∖ I)` is a normal coordinate of
  `C_IJ ∩ ∂Y_J^t` in `∂Y_J^t`, for the charts of `∂Y_J^t` and the model of `∂Y_I^t`: the case
  `(Iio t, ∅)` of `isNormalCoordinate_of_eq_preimage_stratum`, since in a cell-like
  stratification `X^<t` is a manifold without boundary (`TauCeti.IsManifoldBoundaryPair.boundary`)
  of dimension `dim t + m_I - 1`.
* `regStratumIioSliceOrientationSheaf h t` and `regStratumIioSliceTwistedOrientationSheaf h t`
  name the sheaves `i^* o_(∂Y_J^t)` and `Hom(k ⊗ o(E_(J∖I)), i^* o_(∂Y_J^t))` on
  `C_IJ ∩ ∂Y_J^t`, for its inclusion `i` into `∂Y_J^t`.
* `regStratumIioSliceNormalOrientationIso h t`: the isomorphism
  `Hom(k ⊗ o(E_(J∖I)), i^* o_(∂Y_J^t)) ≅ ψ^* o_(∂Y_I^t)` of sheaves of `k`-modules on
  `C_IJ ∩ ∂Y_J^t`, for its inclusion `i` into `∂Y_J^t` and its footprint map `ψ`, built as
  `regStratumSliceNormalOrientationIso` is.

The dimensions need no case split: when `dim t + m_I - 1` or `dim t + m_J - 1` is negative, the
models are those of dimension `0` (`Int.toNat`), and then the boundaries are empty, since the
charts of `TauCeti.IsManifoldBoundaryPair` have nonnegative dimension.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6, conditions 2 and 3).
-/

public section

noncomputable section

open CategoryTheory Set Topology TopCat SymplecticGeometry TensorProduct Set.Notation

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

section Slice

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)

/-- A point of the slice `C_IJ` has its footprint in the boundary `∂Y_I^t` of the closed stratum
of `t` exactly when it lies in the boundary `∂Y_J^t`. -/
theorem regLocusSliceFootprint_mem_regStratumIio_iff {I J : Finset A} (h : I ⊆ J) (t : S)
    (y : 𝒜.regLocusSlice h) :
    𝒜.regLocusSliceFootprint h y ∈ σ.regStratumIio I t ↔
      (y : 𝒜.regLocus J) ∈ σ.regStratumIio J t := by
  rw [mem_regStratumIio_iff, mem_regStratumIio_iff, stratum_regLocusSliceFootprint]

/-- **`s_(J ∖ I)` is a normal coordinate of the slice in the boundary of a closed stratum.** For
`I ⊆ J`, the map `s_(J ∖ I) : ∂Y_J^t → E_(J ∖ I)` is a normal coordinate, in the sense of
`IsNormalCoordinate`, of `C_IJ ∩ ∂Y_J^t`, for the charts of the manifold `∂Y_J^t` without
boundary (`TauCeti.IsManifoldBoundaryPair.boundary` of `isManifoldBoundaryPair_regStratumIic`)
and the model of `∂Y_I^t`. -/
theorem isNormalCoordinate_regStratumIioSlice {I J : Finset A} (h : I ⊆ J) (t : S) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).boundary.chartedSpace
    IsNormalCoordinate
      (modelWithCornersHalfSpaceOrSelf.{u}
        (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
      (modelWithCornersHalfSpaceOrSelf.{u}
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
      (fun y : σ.regStratumIio J t ↦ kuranishiSdiff 𝒜.kuranishi I J ((y : 𝒜.regLocus J) : T J))
      (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h) :=
  letI := (σ.isManifoldBoundaryPair_regStratumIic J t).boundary.chartedSpace
  σ.isNormalCoordinate_of_eq_preimage_stratum h (Iio t) ∅ _
    (fun _ _ _ hτ ↦ by simpa using (hτ.isManifoldBoundaryPair t).boundary) _
    (σ.regStratumIio_eq_preimage J t)
    fun y ↦ by simp [(σ.isManifoldBoundaryPair_regStratumIic J t).boundary.interior_chartedSpace]

end Slice

section OrientationIso

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  (k : Type u) [CommRing k]

/-- **The orientation sheaf of the boundary of a closed stratum, restricted to the slice.** For
`I ⊆ J`, with `i : C_IJ ∩ ∂Y_J^t → ∂Y_J^t` the inclusion, this is the pullback `i^* o_(∂Y_J^t)`
(`TopCat.Sheaf.pullback`) of the orientation sheaf of the manifold `∂Y_J^t` without boundary
(`TauCeti.IsManifoldBoundaryPair.boundary` of `isManifoldBoundaryPair_regStratumIic`). Twisted
by the orientation line of the normal factor, it gives
`regStratumIioSliceTwistedOrientationSheaf`. -/
-- Reducible: it only names the sheaf in statements, and `rw` and `simp` must still see it as a
-- pullback, as for `regLocusSliceOrientationSheaf`.
abbrev regStratumIioSliceOrientationSheaf {I J : Finset A} (h : I ⊆ J) (t : S) :
    (TopCat.of (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)).Sheaf (ModuleCat.{u} k) :=
  (Sheaf.pullback (ModuleCat.{u} k)
    (ofHom (ContinuousMap.subtypeVal (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))).obj
    ((σ.isManifoldBoundaryPair_regStratumIic J t).boundary.orientationSheaf k)

theorem regStratumIioSliceOrientationSheaf_def {I J : Finset A} (h : I ⊆ J) (t : S) :
    σ.regStratumIioSliceOrientationSheaf k h t =
      (Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))).obj
        ((σ.isManifoldBoundaryPair_regStratumIic J t).boundary.orientationSheaf k) :=
  (rfl)

/-- **The twisted orientation sheaf on the slice in the boundary of a closed stratum.** For
`I ⊆ J`, with `i : C_IJ ∩ ∂Y_J^t → ∂Y_J^t` the inclusion and `E_(J∖I) = ∏_(α ∈ J∖I) E_α`, this
is the sheaf `Hom(k ⊗ o(E_(J∖I)), i^* o_(∂Y_J^t))` of `k`-modules on `C_IJ ∩ ∂Y_J^t`: the sheaf
`regStratumIioSliceOrientationSheaf` twisted by the orientation line of the normal factor. It is
the source of the slice comparison `regStratumIioSliceNormalOrientationIso`. -/
-- Reducible: it only names the sheaf in statements, and `rw` and `simp` must still see it as a
-- `sheafCompose` of an internal hom of a pullback, as for `regLocusSliceTwistedOrientationSheaf`.
abbrev regStratumIioSliceTwistedOrientationSheaf {I J : Finset A} (h : I ⊆ J) (t : S) :
    (TopCat.of (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)).Sheaf (ModuleCat.{u} k) :=
  (sheafCompose _ (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
    (σ.regStratumIioSliceOrientationSheaf k h t)

theorem regStratumIioSliceTwistedOrientationSheaf_def {I J : Finset A} (h : I ⊆ J) (t : S) :
    σ.regStratumIioSliceTwistedOrientationSheaf k h t =
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
        (σ.regStratumIioSliceOrientationSheaf k h t) :=
  (rfl)

/-- **The slice comparison of orientation sheaves on the slice in the boundary of a closed
stratum.** For `I ⊆ J`, with `i : C_IJ ∩ ∂Y_J^t → ∂Y_J^t` the inclusion,
`ψ : C_IJ ∩ ∂Y_J^t → ∂Y_I^t` the footprint map `regLocusSliceInterFootprint` and
`E_(J∖I) = ∏_(α ∈ J∖I) E_α`, this is the isomorphism
`Hom(k ⊗ o(E_(J∖I)), i^* o_(∂Y_J^t)) ≅ ψ^* o_(∂Y_I^t)` of sheaves of `k`-modules on
`C_IJ ∩ ∂Y_J^t`, for the charts of `C_IJ ∩ ∂Y_J^t` as the slice of the normal coordinate
`s_(J∖I)` (`isNormalCoordinate_regStratumIioSlice`). The orientation sheaves of `∂Y_J^t` and
`∂Y_I^t` are those of the manifolds without boundary
`TauCeti.IsManifoldBoundaryPair.boundary`, read in their charts through
`TauCeti.IsManifoldBoundaryPair.orientationSheaf_def`; between them, this is the slice isomorphism
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso`, followed by the inverse of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the local homeomorphism
`ψ` (`isLocalHomeomorph_regLocusSliceInterFootprint`). -/
def regStratumIioSliceNormalOrientationIso {I J : Finset A} (h : I ⊆ J) (t : S) :
    σ.regStratumIioSliceTwistedOrientationSheaf k h t ≅
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)))).obj
        ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf k) :=
  letI := (σ.isManifoldBoundaryPair_regStratumIic J t).boundary.chartedSpace
  letI := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
  letI := (σ.isNormalCoordinate_regStratumIioSlice h t).chartedSpace
  (sheafCompose _ (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).mapIso
      ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))).mapIso
        (eqToIso ((σ.isManifoldBoundaryPair_regStratumIic J t).boundary.orientationSheaf_def k))) ≪≫
    (σ.isNormalCoordinate_regStratumIioSlice h t).sliceOrientationSheafIso k ≪≫
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k
      (modelWithCornersHalfSpaceOrSelf
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
      (modelWithCornersHalfSpaceOrSelf
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
      (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t))
      (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t))).symm ≪≫
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)))).mapIso
      (eqToIso ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf_def k)).symm

theorem regStratumIioSliceNormalOrientationIso_def {I J : Finset A} (h : I ⊆ J) (t : S) :
    σ.regStratumIioSliceNormalOrientationIso k h t =
      letI := (σ.isManifoldBoundaryPair_regStratumIic J t).boundary.chartedSpace
      letI := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
      letI := (σ.isNormalCoordinate_regStratumIioSlice h t).chartedSpace
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).mapIso
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))).mapIso
            (eqToIso
              ((σ.isManifoldBoundaryPair_regStratumIic J t).boundary.orientationSheaf_def k))) ≪≫
        (σ.isNormalCoordinate_regStratumIioSlice h t).sliceOrientationSheafIso k ≪≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          (modelWithCornersHalfSpaceOrSelf
            (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
          (modelWithCornersHalfSpaceOrSelf
            (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
          (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t))
          (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
              (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t))).symm ≪≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)))).mapIso
          (eqToIso
            ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf_def k)).symm :=
  (rfl)

/-- The forward map of `regStratumIioSliceNormalOrientationIso`: read the orientation sheaf of
`∂Y_J^t` in its charts, apply the slice isomorphism, then the inverse of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the footprint map of the
slice in the boundary of the closed stratum, and read the orientation sheaf of `∂Y_I^t` back. -/
theorem regStratumIioSliceNormalOrientationIso_hom {I J : Finset A} (h : I ⊆ J) (t : S) :
    (σ.regStratumIioSliceNormalOrientationIso k h t).hom =
      letI := (σ.isManifoldBoundaryPair_regStratumIic J t).boundary.chartedSpace
      letI := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
      letI := (σ.isNormalCoordinate_regStratumIioSlice h t).chartedSpace
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))).map
            (eqToHom
              ((σ.isManifoldBoundaryPair_regStratumIic J t).boundary.orientationSheaf_def k))) ≫
        ((σ.isNormalCoordinate_regStratumIioSlice h t).sliceOrientationSheafIso k).hom ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          (modelWithCornersHalfSpaceOrSelf
            (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
          (modelWithCornersHalfSpaceOrSelf
            (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
          (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t))
          (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
              (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t))).inv ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)))).map
          (eqToHom ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf_def
            k).symm) := by
  simp only [regStratumIioSliceNormalOrientationIso_def, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, eqToIso.hom, eqToIso.inv]

end OrientationIso

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
