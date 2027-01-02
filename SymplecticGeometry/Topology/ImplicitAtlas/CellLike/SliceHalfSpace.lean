/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.LocalHomeomorph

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
applies. This file restates the slice `C_IJ ∩ Y_J^s = σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h`
and its slice comparison of orientation sheaves in those models, as
`Boundary/Slice/Footprint.lean` does for the slice of the regular loci
(`isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners`).

* `SymplecticGeometry.halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset`: the
  functional at `J` is nonzero when the one at `I ⊆ J` is, since `m_I ≤ m_J`
  (`SymplecticGeometry.halfSpaceFunctionalOrZero_ne_zero_of_le`).
* `isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners`: `s_(J ∖ I)` is a normal
  coordinate of `C_IJ ∩ Y_J^s` for the half-space models of `Y_J^s` and `Y_I^s`.
* `regStratumSliceNormalOrientationIso_hom_eq_halfSpaceModelWithCorners`: the forward map of
  `regStratumSliceNormalOrientationIso` is that of the slice isomorphism
  `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso` of that normal coordinate,
  between the orientation sheaves of `Y_J^s` and `Y_I^s` read in the half-space models
  (`TauCeti.IsManifoldBoundaryPair.orientationSheaf_eq_halfSpaceModelWithCorners`), followed by
  the inverse of `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the
  footprint map; `regStratumSliceNormalOrientationIso_eq_halfSpaceModelWithCorners` is the same
  equation of isomorphisms. The change of models moves past the inverse pullback isomorphism
  (`orientationSheafPullbackIsoOfIsLocalHomeomorph_inv_comp_pullback_map_eqToHom_congr`) and then
  past the slice isomorphism (`sliceOrientationSheafIso_hom_comp_eqToHom_orientationSheaf_congr`),
  both of the namespace `SymplecticGeometry.IsNormalCoordinate`, as in
  `Boundary/Slice/Footprint.lean`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6) and Definition A.6.2.
-/

public section

noncomputable section

open CategoryTheory Set Topology TopCat SymplecticGeometry TensorProduct Set.Notation

universe u

namespace SymplecticGeometry

/-- For `I ⊆ J` and an integer `a`, if the functional `halfSpaceFunctionalOrZero` of dimension
`(a + ∑ α ∈ I, finrank ℝ (E α)).toNat` is nonzero, then so is the one of dimension
`(a + ∑ α ∈ J, finrank ℝ (E α)).toNat`. -/
theorem halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset {A : Type*}
    {E : A → Type*} [∀ α, AddCommGroup (E α)] [∀ α, Module ℝ (E α)] {I J : Finset A}
    (h : I ⊆ J) (a : ℤ)
    (hf : halfSpaceFunctionalOrZero.{u} (a + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    halfSpaceFunctionalOrZero.{u} (a + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0 :=
  halfSpaceFunctionalOrZero_ne_zero_of_le (Int.toNat_le_toNat ((add_le_add_iff_left a).2
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Int.natCast_nonneg _))) hf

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
at `J`, and `s_(J ∖ I)` is a normal coordinate of
`C_IJ ∩ Y_J^s = σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h`, for the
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
      (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) := by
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

open SymplecticGeometry.IsNormalCoordinate in
/-- **The slice comparison in a closed stratum, read in half-space models.** For `I ⊆ J`, where
`halfSpaceFunctionalOrZero (dim s + m_I).toNat` is nonzero, the forward map of
`regStratumSliceNormalOrientationIso` is: the orientation sheaf of `Y_J^s` read in the half-space
model (`TauCeti.IsManifoldBoundaryPair.orientationSheaf_eq_halfSpaceModelWithCorners`), the
forward map of the slice isomorphism
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso` of the normal coordinate
`isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners`, the
inverse of `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the footprint
map `regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)`, and
the orientation sheaf of `Y_I^s` read back from its half-space model. -/
theorem regStratumSliceNormalOrientationIso_hom_eq_halfSpaceModelWithCorners {I J : Finset A}
    (h : I ⊆ J) (s : S)
    (hf : halfSpaceFunctionalOrZero.{u}
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    (σ.regStratumSliceNormalOrientationIso k h s).hom =
      letI := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
      letI := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
      letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h s hf).chartedSpace
      (sheafCompose _ 𝕆[k, E](I, J)).map
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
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
          (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s))
          (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s))).inv ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
          (eqToHom (IsManifoldBoundaryPair.orientationSheaf_eq_halfSpaceModelWithCorners k
            (σ.isManifoldBoundaryPair_regStratumIic I s) hf).symm) := by
  let := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
  -- The change from the models `modelWithCornersHalfSpaceOrSelf` to the half-space models.
  have hP := orientationSheafPullbackIsoOfIsLocalHomeomorph_inv_comp_pullback_map_eqToHom_congr k
    (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero
      (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim s) hf)).symm
    (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf).symm
    (σ.isNormalCoordinate_regStratumSlice h s)
    (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h s hf)
    _ (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
      (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s))
  have hS := sliceOrientationSheafIso_hom_comp_eqToHom_orientationSheaf_congr k
    (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero
      (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim s) hf)).symm
    (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf).symm
    (σ.isNormalCoordinate_regStratumSlice h s)
    (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h s hf)
  rw [regStratumSliceNormalOrientationIso_hom, ← cancel_mono
    ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
      (eqToHom (IsManifoldBoundaryPair.orientationSheaf_eq_halfSpaceModelWithCorners k
        (σ.isManifoldBoundaryPair_regStratumIic I s) hf)))]
  simp only [Category.assoc, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id, Category.comp_id]
  rw [hP, reassoc_of% hS, ← Category.assoc]
  congr 1
  simp only [eqToHom_map, eqToHom_trans]

/-- **The slice comparison in a closed stratum, read in half-space models**, as an equation of
isomorphisms (`regStratumSliceNormalOrientationIso_hom_eq_halfSpaceModelWithCorners`). -/
theorem regStratumSliceNormalOrientationIso_eq_halfSpaceModelWithCorners {I J : Finset A}
    (h : I ⊆ J) (s : S)
    (hf : halfSpaceFunctionalOrZero.{u}
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    σ.regStratumSliceNormalOrientationIso k h s =
      letI := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
      letI := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
      letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h s hf).chartedSpace
      (sheafCompose _ 𝕆[k, E](I, J)).mapIso
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).mapIso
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
          (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s))
          (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s))).symm ≪≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).mapIso
          (eqToIso (IsManifoldBoundaryPair.orientationSheaf_eq_halfSpaceModelWithCorners k
            (σ.isManifoldBoundaryPair_regStratumIic I s) hf)).symm :=
  Iso.ext (by
    simp only [σ.regStratumSliceNormalOrientationIso_hom_eq_halfSpaceModelWithCorners k h s hf,
      Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, eqToIso.hom, eqToIso.inv])

end OrientationIso

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
