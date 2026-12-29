/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation

/-!
# The slice in a closed stratum, read in half-space models

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜`, let `I ⊆ J`, and
write `m_I = ∑ α ∈ I, finrank ℝ (E α)`. The closed stratum `Y_I^s = σ.regStratumIic I s` is a
manifold with boundary of dimension `dim s + m_I`, charted on `HalfSpaceOrSelf (dim s + m_I)`.
Where the functional `halfSpaceFunctionalOrZero (dim s + m_I).toNat` is nonzero, these charts are
read on the half-space model `ContinuousLinearMap.halfSpaceModelWithCorners` of that functional
(`SymplecticGeometry.halfSpaceModelWithCorners_halfSpaceFunctionalOrZero`), which is the form in
which the slice sign theorem of `OrientationSheaf/Slice/Boundary/Sign.lean`,
`IsNormalCoordinate.pullback_map_sliceOrientationSheafIso_hom_comp_orientationSheafBoundaryIso_hom`,
applies. This file restates the slice `C_IJ ∩ Y_J^s = σ.regStratumSlice h s` and its slice
comparison of orientation sheaves in those models, as `Boundary/SliceFootprint.lean` does for the
slice of the regular loci (`isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners`).

* `SymplecticGeometry.halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset`: the
  functional at `J` is nonzero when the one at `I ⊆ J` is, since `m_I ≤ m_J`.
* `isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners`: `s_(J ∖ I)` is a normal
  coordinate of `C_IJ ∩ Y_J^s` for the half-space models of `Y_J^s` and `Y_I^s`.
* `regStratumSliceNormalOrientationIso_eq_halfSpaceModelWithCorners`: the isomorphism
  `regStratumSliceNormalOrientationIso` is the slice isomorphism
  `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso` of that normal coordinate,
  between the orientation sheaves of `Y_J^s` and `Y_I^s` read in the half-space models
  (`TauCeti.IsManifoldBoundaryPair.orientationSheaf_eq_halfSpaceModelWithCorners`), followed by
  the inverse of `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the
  footprint map; `regStratumSliceNormalOrientationIso_hom_eq_halfSpaceModelWithCorners` is its
  forward map.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6) and Definition A.6.2.
-/

public section

noncomputable section

open CategoryTheory Set Topology TopCat SymplecticGeometry TensorProduct

universe u

namespace SymplecticGeometry

/-- For `I ⊆ J` and an integer `a`, if the functional `halfSpaceFunctionalOrZero` of dimension
`(a + ∑ α ∈ I, finrank ℝ (E α)).toNat` is nonzero, then so is the one of dimension
`(a + ∑ α ∈ J, finrank ℝ (E α)).toNat`. -/
theorem halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset {A : Type*}
    {E : A → Type*} [∀ α, AddCommGroup (E α)] [∀ α, Module ℝ (E α)] {I J : Finset A}
    (h : I ⊆ J) (a : ℤ)
    (hf : halfSpaceFunctionalOrZero.{u} (a + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    halfSpaceFunctionalOrZero.{u} (a + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0 := by
  rw [halfSpaceFunctionalOrZero_ne_zero_iff] at hf ⊢
  have : ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) ≤ ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ) :=
    Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Int.natCast_nonneg _
  omega

end SymplecticGeometry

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

/-- **The normal coordinate of the slice in a closed stratum, for the half-space models.** For
`I ⊆ J`, where `halfSpaceFunctionalOrZero (dim s + m_I).toNat` is nonzero, so is the functional
at `J`, and `s_(J ∖ I)` is a normal coordinate of `C_IJ ∩ Y_J^s = σ.regStratumSlice h s`, for the
charts of `Y_J^s` and the half-space models of these two functionals
(`isNormalCoordinate_regStratumSlice`, through
`halfSpaceModelWithCorners_halfSpaceFunctionalOrZero`). -/
theorem isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners {I J : Finset A}
    (h : I ⊆ J) (s : S)
    (hf : halfSpaceFunctionalOrZero.{u}
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
    IsNormalCoordinate
      ((halfSpaceFunctionalOrZero (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat
        ).halfSpaceModelWithCorners
        (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim s) hf))
      ((halfSpaceFunctionalOrZero (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
        ).halfSpaceModelWithCorners hf)
      (fun y : σ.regStratumIic J s ↦ kuranishiSdiff 𝒜.kuranishi I J ((y : 𝒜.regLocus J) : T J))
      (σ.regStratumSlice h s) := by
  rw [halfSpaceModelWithCorners_halfSpaceFunctionalOrZero,
    halfSpaceModelWithCorners_halfSpaceFunctionalOrZero]
  exact σ.isNormalCoordinate_regStratumSlice h s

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

/-- **The slice comparison in a closed stratum, read in half-space models.** For `I ⊆ J`, where
`halfSpaceFunctionalOrZero (dim s + m_I).toNat` is nonzero, `regStratumSliceNormalOrientationIso`
is: the orientation sheaf of `Y_J^s` read in the half-space model
(`TauCeti.IsManifoldBoundaryPair.orientationSheaf_eq_halfSpaceModelWithCorners`), the slice
isomorphism `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso` of the normal
coordinate `isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners`, the inverse of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the footprint map
`regStratumSliceFootprint h s`, and the orientation sheaf of `Y_I^s` read back from its
half-space model. -/
theorem regStratumSliceNormalOrientationIso_eq_halfSpaceModelWithCorners {I J : Finset A}
    (h : I ⊆ J) (s : S)
    (hf : halfSpaceFunctionalOrZero.{u}
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    σ.regStratumSliceNormalOrientationIso k h s =
      letI := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
      letI := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
      letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h s hf).chartedSpace
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).mapIso
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumSlice h s)))).mapIso
            (eqToIso (IsManifoldBoundaryPair.orientationSheaf_eq_halfSpaceModelWithCorners k
              (σ.isManifoldBoundaryPair_regStratumIic J s)
              (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim s)
                hf)))) ≪≫
        (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h s
          hf).sliceOrientationSheafIso k ≪≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          ((halfSpaceFunctionalOrZero (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
            ).halfSpaceModelWithCorners hf)
          ((halfSpaceFunctionalOrZero (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
            ).halfSpaceModelWithCorners hf)
          (σ.regStratumSliceFootprint h s)
          (σ.isLocalHomeomorph_regStratumSliceFootprint h s)).symm ≪≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceFootprint h s))).mapIso
          (eqToIso (IsManifoldBoundaryPair.orientationSheaf_eq_halfSpaceModelWithCorners k
            (σ.isManifoldBoundaryPair_regStratumIic I s) hf)).symm := by
  let := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
  -- Both sides are the same composite for models equal to `modelWithCornersHalfSpaceOrSelf`;
  -- generalize the models over these equations, so that substituting them turns the right side
  -- into the definition, up to proof irrelevance.
  have key : ∀ (MJ : ModelWithCorners ℝ
        (ULift.{u} (EuclideanSpace ℝ (Fin (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat)))
        (HalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat))
      (_ : modelWithCornersHalfSpaceOrSelf _ = MJ)
      (MI : ModelWithCorners ℝ
        (ULift.{u} (EuclideanSpace ℝ (Fin (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)))
        (HalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat))
      (_ : modelWithCornersHalfSpaceOrSelf _ = MI)
      (hν : IsNormalCoordinate MJ MI
        (fun y : σ.regStratumIic J s ↦ kuranishiSdiff 𝒜.kuranishi I J ((y : 𝒜.regLocus J) : T J))
        (σ.regStratumSlice h s))
      (eJ : (σ.isManifoldBoundaryPair_regStratumIic J s).orientationSheaf k =
        SymplecticGeometry.orientationSheaf k _ MJ)
      (eI : (σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k =
        SymplecticGeometry.orientationSheaf k _ MI),
      σ.regStratumSliceNormalOrientationIso k h s =
        letI := hν.chartedSpace
        (sheafCompose _ (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).mapIso
            ((Sheaf.pullback (ModuleCat.{u} k)
              (ofHom (ContinuousMap.subtypeVal (σ.regStratumSlice h s)))).mapIso (eqToIso eJ)) ≪≫
          hν.sliceOrientationSheafIso k ≪≫
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k MI MI
            (σ.regStratumSliceFootprint h s)
            (σ.isLocalHomeomorph_regStratumSliceFootprint h s)).symm ≪≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceFootprint h s))).mapIso
            (eqToIso eI).symm := by
    rintro _ rfl _ rfl _ _ _
    exact σ.regStratumSliceNormalOrientationIso_def k h s
  exact key _ (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero _).symm
    _ (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero _).symm _ _ _


/-- The forward map of `regStratumSliceNormalOrientationIso`, read in half-space models: the
orientation sheaf of `Y_J^s` read in its half-space model, the forward map of the slice
isomorphism of `isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners`, the inverse of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the footprint map, and the
orientation sheaf of `Y_I^s` read back from its half-space model. -/
theorem regStratumSliceNormalOrientationIso_hom_eq_halfSpaceModelWithCorners {I J : Finset A}
    (h : I ⊆ J) (s : S)
    (hf : halfSpaceFunctionalOrZero.{u}
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    (σ.regStratumSliceNormalOrientationIso k h s).hom =
      letI := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
      letI := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
      letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h s hf).chartedSpace
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumSlice h s)))).map
            (eqToHom (IsManifoldBoundaryPair.orientationSheaf_eq_halfSpaceModelWithCorners k
              (σ.isManifoldBoundaryPair_regStratumIic J s)
              (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim s)
                hf)))) ≫
        ((σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h s
          hf).sliceOrientationSheafIso k).hom ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          ((halfSpaceFunctionalOrZero (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
            ).halfSpaceModelWithCorners hf)
          ((halfSpaceFunctionalOrZero (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
            ).halfSpaceModelWithCorners hf)
          (σ.regStratumSliceFootprint h s)
          (σ.isLocalHomeomorph_regStratumSliceFootprint h s)).inv ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceFootprint h s))).map
          (eqToHom (IsManifoldBoundaryPair.orientationSheaf_eq_halfSpaceModelWithCorners k
            (σ.isManifoldBoundaryPair_regStratumIic I s) hf).symm) := by
  simp only [σ.regStratumSliceNormalOrientationIso_eq_halfSpaceModelWithCorners k h s hf,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, eqToIso.hom, eqToIso.inv]

end OrientationIso

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
