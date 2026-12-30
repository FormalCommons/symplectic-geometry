/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Restrict.Basic
import SymplecticGeometry.Topology.Sheaves.SheafCondition.Sites

/-!
# The slice comparisons of the closed strata and their boundary maps

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a preorder `S`
with dimension function `dim` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`), let
`I ⊆ J`, and let `s < t` with `dim t = dim s + 1`. Write `Y_I^s = σ.regStratumIic I s` for the
closed strata, `C_IJ = 𝒜.regLocusSlice h` for the slice of `X_J^reg` over `X_I^reg`,
`D = Y_J^s ↓∩ C_IJ` and `D_t = Y_J^t ↓∩ C_IJ` for its parts in the closed strata of `s` and `t`,
`i : D → Y_J^s` and `i_t : D_t → Y_J^t` for their inclusions, `ι : D → D_t` for the inclusion
`regStratumIicSliceInclusionOfLE`, `ψ : D → Y_I^s` and `ψ_t : D_t → Y_I^t` for the footprint maps,
`incl : Y^s → Y^t` for the inclusions of the closed strata, and `Λ = k ⊗ o(E_(J∖I))`.

The slice comparisons `regStratumSliceNormalOrientationIso` of `D` and `D_t` should commute with
the boundary maps `regStratumBoundaryMap` of `J` and of `I` (Pardon, Definition 6.1.6,
condition 3), up to the sign `(-1) ^ dim E_(J∖I)`. This file names the two sides of that square,
morphisms of sheaves of `k`-modules on `D` from `Hom(Λ, i^* incl^* o_(Y_J^t))` to
`ψ^* o_(Y_I^s)`:

* `regStratumSliceFootprintOrientationSheafMap`: the move of the twist past `ι^*`, `ι^*` of the
  slice comparison of `D_t`, the identification of inverse images along the square
  `ψ_t ∘ ι = incl ∘ ψ` (`ofHom_regLocusSliceInterFootprint_comp_ofHom_inclusion`), and `ψ^*` of
  the boundary map of `I`;
* `regStratumSliceBoundaryOrientationSheafMap`: the twist of `i^*` of the boundary map of `J`,
  then the slice comparison of `D`.

They play the part that `regLocusFootprintBoundarySliceOrientationSheafMap` and
`regLocusBoundarySliceOrientationSheafMap` (`ImplicitAtlas/Boundary/SliceSign.lean`) play for the
slices of the regular loci.

Where `f_I = halfSpaceFunctionalOrZero (dim t + m_I).toNat` vanishes, with
`m_I = ∑ α ∈ I, dim E_α`, the boundary `∂Y_I^t` is empty, hence so are `Y_I^s ⊆ ∂Y_I^t` and `D`,
and the square holds because any two morphisms of sheaves on `D` agree
(`regStratumSliceFootprintOrientationSheafMap_eq_zsmul_of_eq_zero`). This is the argument of
`regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap_of_eq_zero` for the
regular loci.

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

/-- **The boundary map at `I` carried to the slice of a closed stratum.** Let `I ⊆ J` and `s < t`
with `dim t = dim s + 1`, let `D = Y_J^s ↓∩ C_IJ` and `D_t = Y_J^t ↓∩ C_IJ`, and write
`i : D → Y_J^s`, `i_t : D_t → Y_J^t`, `ι : D → D_t` and `incl : Y^s → Y^t` for the inclusions,
`ψ : D → Y_I^s` and `ψ_t : D_t → Y_I^t` for the footprint maps, and `Λ = k ⊗ o(E_(J∖I))`. This
is the morphism of sheaves of `k`-modules on `D`, from `Hom(Λ, i^* incl^* o_(Y_J^t))` to
`ψ^* o_(Y_I^s)`, made of the identification `i^* incl^* ≅ ι^* i_t^*` with the twist moved past
`ι^*` (`TopCat.Sheaf.pullbackSheafComposeIso`), `ι^*` of the forward map of the slice comparison
`regStratumSliceNormalOrientationIso` of `D_t`, the identification `ι^* ψ_t^* ≅ ψ^* incl^*` of
the square `ofHom_regLocusSliceInterFootprint_comp_ofHom_inclusion`, and `ψ^*` of the boundary map
`regStratumBoundaryMap` of `I` (`regStratumSliceFootprintOrientationSheafMap_def`). -/
def regStratumSliceFootprintOrientationSheafMap {I J : Finset A} (h : I ⊆ J) {s t : S}
    (hst : s < t) (hdim : dim t = dim s + 1) :
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).obj
          ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := J) hst.le)))).obj
            ((σ.isManifoldBoundaryPair_regStratumIic J t).orientationSheaf k))) ⟶
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).obj
        ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k) :=
  (sheafCompose _ (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
      ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (ofHom_preimageValInclusionOfSubset_comp_subtypeVal
          (regStratumIic_subset_regStratumIic (σ := σ) (I := J) hst.le)
          (𝒜.regLocusSlice h))).inv.app _) ≫
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
      (ofHom (σ.regStratumIicSliceInclusionOfLE h hst.le))).inv.app _ ≫
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumIicSliceInclusionOfLE h hst.le))).map
      (σ.regStratumSliceNormalOrientationIso k h t).hom ≫
    (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
      (σ.ofHom_regLocusSliceInterFootprint_comp_ofHom_inclusion h t ⟨s, hst.le⟩).symm).hom.app
      ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k) ≫
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
      (σ.regStratumBoundaryMap I k hst hdim)

/-- `regStratumSliceFootprintOrientationSheafMap` is the identification of `i^* incl^*` with
`ι^* i_t^*`, with the twist moved past `ι^*`, followed by `ι^*` of the slice comparison of `D_t`,
the identification of the square of footprint maps and `ψ^*` of the boundary map of `I`. -/
theorem regStratumSliceFootprintOrientationSheafMap_def {I J : Finset A} (h : I ⊆ J) {s t : S}
    (hst : s < t) (hdim : dim t = dim s + 1) :
    σ.regStratumSliceFootprintOrientationSheafMap k h hst hdim =
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
            (ofHom_preimageValInclusionOfSubset_comp_subtypeVal
              (regStratumIic_subset_regStratumIic (σ := σ) (I := J) hst.le)
              (𝒜.regLocusSlice h))).inv.app _) ≫
        (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
          (ofHom (σ.regStratumIicSliceInclusionOfLE h hst.le))).inv.app _ ≫
        (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (σ.regStratumIicSliceInclusionOfLE h hst.le))).map
          (σ.regStratumSliceNormalOrientationIso k h t).hom ≫
        (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
          (σ.ofHom_regLocusSliceInterFootprint_comp_ofHom_inclusion h t ⟨s, hst.le⟩).symm).hom.app
          ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k) ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
          (σ.regStratumBoundaryMap I k hst hdim) :=
  (rfl)

/-- **The boundary map at `J` followed by the slice comparison of a closed stratum.** With the
notation of `regStratumSliceFootprintOrientationSheafMap`, this is the morphism of sheaves of
`k`-modules on `D`, from `Hom(Λ, i^* incl^* o_(Y_J^t))` to `ψ^* o_(Y_I^s)`, made of the twist
`Hom(Λ, i^* -)` of the boundary map `regStratumBoundaryMap` of `J`, followed by the forward map of
the slice comparison `regStratumSliceNormalOrientationIso` of `D`
(`regStratumSliceBoundaryOrientationSheafMap_def`). -/
def regStratumSliceBoundaryOrientationSheafMap {I J : Finset A} (h : I ⊆ J) {s t : S}
    (hst : s < t) (hdim : dim t = dim s + 1) :
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).obj
          ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := J) hst.le)))).obj
            ((σ.isManifoldBoundaryPair_regStratumIic J t).orientationSheaf k))) ⟶
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).obj
        ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k) :=
  (sheafCompose _ (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
      ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
        (σ.regStratumBoundaryMap J k hst hdim)) ≫
    (σ.regStratumSliceNormalOrientationIso k h s).hom

/-- `regStratumSliceBoundaryOrientationSheafMap` is the twist of `i^*` of the boundary map of
`J`, followed by the slice comparison of `D`. -/
theorem regStratumSliceBoundaryOrientationSheafMap_def {I J : Finset A} (h : I ⊆ J) {s t : S}
    (hst : s < t) (hdim : dim t = dim s + 1) :
    σ.regStratumSliceBoundaryOrientationSheafMap k h hst hdim =
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
            (σ.regStratumBoundaryMap J k hst hdim)) ≫
        (σ.regStratumSliceNormalOrientationIso k h s).hom :=
  (rfl)

/-- Where `f_I = halfSpaceFunctionalOrZero (dim t + m_I).toNat` vanishes, the slice
`Y_J^s ↓∩ C_IJ` of the closed stratum of `s < t` is empty: its footprints lie in `Y_I^s`, which is
contained in the boundary `∂Y_I^t` of the closed stratum of `t`, and that boundary is empty since
`Y_I^t` has dimension `dim t + m_I ≤ 0`. -/
theorem isEmpty_regStratumIic_inter_regLocusSlice_of_eq_zero {I J : Finset A} (h : I ⊆ J)
    {s t : S} (hst : s < t) (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat = 0) :
    IsEmpty (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) := by
  have hB := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary_eq_empty_of_nonpos
    (by have := halfSpaceFunctionalOrZero_ne_zero_iff.not.1 (not_not.2 hf); omega)
  refine ⟨fun y ↦ ?_⟩
  have hy := regStratumIic_subset_regStratumIio hst (𝒜.regLocusSliceInterFootprint h
    (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s) y).property
  rw [hB] at hy
  exact hy

/-- **The slice comparisons of the closed strata and the boundary maps, where `f_I = 0`.** Let
`I ⊆ J`, `s < t` with `dim t = dim s + 1`, and `r = dim E_(J∖I)`. Where
`halfSpaceFunctionalOrZero (dim t + m_I).toNat = 0`, the morphism
`regStratumSliceFootprintOrientationSheafMap`, made of the slice comparison of `Y_J^t ↓∩ C_IJ` and
the boundary map of `I`, is `(-1) ^ r` times `regStratumSliceBoundaryOrientationSheafMap`, made of
the boundary map of `J` and the slice comparison of `Y_J^s ↓∩ C_IJ`. In this case
`Y_J^s ↓∩ C_IJ` is empty (`isEmpty_regStratumIic_inter_regLocusSlice_of_eq_zero`), so any two
morphisms of sheaves on it agree. -/
theorem regStratumSliceFootprintOrientationSheafMap_eq_zsmul_of_eq_zero {I J : Finset A}
    (h : I ⊆ J) {s t : S} (hst : s < t) (hdim : dim t = dim s + 1)
    (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat = 0) :
    σ.regStratumSliceFootprintOrientationSheafMap k h hst hdim =
      (-1 : ℤ) ^ Module.finrank ℝ ((α : (J \ I : Finset A)) → E α) •
        σ.regStratumSliceBoundaryOrientationSheafMap k h hst hdim := by
  have : IsEmpty (TopCat.of (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)) :=
    σ.isEmpty_regStratumIic_inter_regLocusSlice_of_eq_zero h hst hf
  exact Sheaf.hom_ext_of_isEmpty _ _

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
