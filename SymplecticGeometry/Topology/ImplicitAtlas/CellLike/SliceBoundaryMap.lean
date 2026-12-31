/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.HalfSpaceBoundarySlice.Footprint
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Restrict.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceRestrictMap
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.HalfSpaceBoundarySlice.Sign
import SymplecticGeometry.Topology.Sheaves.Pullback.Basic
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
`regLocusBoundarySliceOrientationSheafMap` (`ImplicitAtlas/Boundary/Slice/Sign.lean`) play for the
slices of the regular loci.

Where `f_I = halfSpaceFunctionalOrZero (dim t + m_I).toNat` vanishes, with
`m_I = ∑ α ∈ I, dim E_α`, the boundary `∂Y_I^t` is empty, hence so are `Y_I^s ⊆ ∂Y_I^t`
(`isEmpty_regStratumIic_of_lt_of_eq_zero`) and `D`
(`isEmpty_regStratumIic_inter_regLocusSlice_of_eq_zero`, `CellLike/Restrict/Basic.lean`), and the
square holds because any two morphisms of sheaves on `D` agree
(`regStratumSliceFootprintOrientationSheafMap_eq_zsmul_of_eq_zero`). This is the argument of
`regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap_of_eq_zero` for the
regular loci.

Where `f_I ≠ 0`, the square holds with the sign
(`regStratumSliceFootprintOrientationSheafMap_eq_zsmul_of_ne_zero`). Write
`ι' : D → D' = ∂Y_J^t ↓∩ C_IJ` for `regStratumSliceToRegStratumIioSlice`, so that `ι` is `ι'`
followed by the inclusion `D' → D_t`
(`ofHom_regStratumSliceToRegStratumIioSlice_comp_regStratumIioSliceInclusion`). Each boundary map
is the boundary isomorphism of the orientation sheaf followed by the restriction map from the
boundary of the larger closed stratum (`regStratumBoundaryMap_def`,
`TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryMap_def`). The commutation of the slice
comparisons with those restriction maps (`sliceNormalOrientationIso_restrictMap`) turns both
sides into `ι'^*` of the two sides of the sign on `D'`
(`pullback_map_regStratumSliceNormalOrientationIso_hom_comp_eq_zsmul`), between the same
identifications of inverse images, and followed by the same restriction map at `I`.

The two cases give the square for all such `s` and `t`
(`regStratumSliceFootprintOrientationSheafMap_eq_zsmul`).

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


/-! ### The case `f_I ≠ 0` -/

/-- For `s < t`, the inclusion `D → ∂Y_J^t ↓∩ C_IJ` (`regStratumSliceToRegStratumIioSlice`)
followed by the inclusion `∂Y_J^t ↓∩ C_IJ → D_t` (`regStratumIioSliceInclusion`) is the inclusion
`ι : D → D_t` (`regStratumIicSliceInclusionOfLE`), as morphisms of `TopCat`. -/
theorem ofHom_regStratumSliceToRegStratumIioSlice_comp_regStratumIioSliceInclusion
    {I J : Finset A} (h : I ⊆ J) {s t : S} (hst : s < t) :
    ofHom (σ.regStratumSliceToRegStratumIioSlice h hst) ≫
        ofHom (σ.regStratumIioSliceInclusion h t) =
      ofHom (σ.regStratumIicSliceInclusionOfLE h hst.le) :=
  (rfl)

/-- A step of the proof of `regStratumSliceFootprintOrientationSheafMap_eq_zsmul_of_ne_zero`: the
footprint side is the inverse image along `D → ∂Y_J^t ↓∩ C_IJ` of
`regStratumIioSliceFootprintOrientationSheafMap`, between identifications of inverse images,
followed by `ψ^*` of the restriction map of `Y_I^s` from `∂Y_I^t`. -/
private theorem regStratumSliceFootprintOrientationSheafMap_eq_comp {I J : Finset A} (h : I ⊆ J)
    {s t : S} (hst : s < t) (hdim : dim t = dim s + 1) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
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
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (σ.ofHom_regStratumSliceToRegStratumIioSlice_comp_regStratumIioSliceInclusion h
            hst)).inv.app _ ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceToRegStratumIioSlice h hst))).map
          (σ.regStratumIioSliceFootprintOrientationSheafMap k h t) ≫
        (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
          (σ.ofHom_regStratumSliceToRegStratumIioSlice_comp_regLocusSliceInterFootprint h
            hst)).hom.app _ ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
          ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
            (regStratumIic_subset_regStratumIio hst)))).map
            (eqToHom
              ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf_def k)) ≫
          (σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheafRestrictMap k
            (modelWithCornersHalfSpaceOrSelf.{u}
              (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
            (regStratumIic_subset_regStratumIio hst)
            (isOpen_regStratumIic_diff_regStratumIio hst hdim)
            (by rw [Module.finrank_ulift_euclideanSpace_fin]; congr 1; omega)) := by
  rw [regStratumSliceFootprintOrientationSheafMap_def, regStratumBoundaryMap_def,
    IsManifoldBoundaryPair.orientationSheafBoundaryMap_def,
    regStratumIioSliceFootprintOrientationSheafMap_def]
  simp only [Functor.map_comp, Category.assoc]
  congr 2
  -- move the slice comparison of `D_t` past the identification `ι^* ≅ ι'^* ι_t^*`
  have hN := (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
    (σ.ofHom_regStratumSliceToRegStratumIioSlice_comp_regStratumIioSliceInclusion h
      hst)).inv.naturality (σ.regStratumSliceNormalOrientationIso k h t).hom
  simp only [Functor.comp_map] at hN
  rw [← reassoc_of% hN]
  congr 1
  -- move the boundary isomorphism of `Y_I^t` past the square of footprint maps
  have hB := (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
    (σ.ofHom_regStratumSliceToRegStratumIioSlice_comp_regLocusSliceInterFootprint h
      hst)).hom.naturality ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheafBoundaryIso
        k).hom
  simp only [Functor.comp_map] at hB
  rw [reassoc_of% hB]
  simp only [← Category.assoc]
  congr 3
  -- what is left are identifications of inverse images of the orientation sheaf of `Y_I^t`
  rw [← cancel_mono ((Sheaf.pullbackCompCompIsoOfEq (ModuleCat.{u} k)
    (f := ofHom (𝒜.regLocusSliceInterFootprint h
      (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))
    (g := ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIio (σ := σ) (I := I)
      hst)))
    (h := ofHom (ContinuousMap.inclusion (σ.isManifoldBoundaryPair_regStratumIic I t).subset))
    rfl).hom.app _)]
  simp only [Functor.comp_obj, Sheaf.pullbackCompIsoOfComm_hom_app, Iso.app_inv, Category.assoc,
    Sheaf.pullback_map_pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app,
    Functor.map_comp, Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app,
    Sheaf.pullbackCompIsoOfEq_hom_app_comp_hom_app,
    Sheaf.pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app]
  rw [Sheaf.pullbackCompIsoOfEq_inv_app_comp_hom_app_of_eq _ _
    (σ.ofHom_regLocusSliceInterFootprint_comp_ofHom_inclusion h t ⟨s, hst.le⟩).symm ?_,
    Iso.hom_inv_id_app_assoc]

/-- A step of the proof of `regStratumSliceFootprintOrientationSheafMap_eq_zsmul_of_ne_zero`: the
boundary side is the inverse image along `D → ∂Y_J^t ↓∩ C_IJ` of
`regStratumIioSliceBoundaryOrientationSheafMap`, between the same identifications as in
`regStratumSliceFootprintOrientationSheafMap_eq_comp`, followed by `ψ^*` of the restriction map of
`Y_I^s` from `∂Y_I^t`. It rests on `sliceNormalOrientationIso_restrictMap`. -/
private theorem regStratumSliceBoundaryOrientationSheafMap_eq_comp {I J : Finset A} (h : I ⊆ J)
    {s t : S} (hst : s < t) (hdim : dim t = dim s + 1) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
    σ.regStratumSliceBoundaryOrientationSheafMap k h hst hdim =
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
            (ofHom_preimageValInclusionOfSubset_comp_subtypeVal
              (regStratumIic_subset_regStratumIic (σ := σ) (I := J) hst.le)
              (𝒜.regLocusSlice h))).inv.app _) ≫
        (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
          (ofHom (σ.regStratumIicSliceInclusionOfLE h hst.le))).inv.app _ ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (σ.ofHom_regStratumSliceToRegStratumIioSlice_comp_regStratumIioSliceInclusion h
            hst)).inv.app _ ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceToRegStratumIioSlice h hst))).map
          (σ.regStratumIioSliceBoundaryOrientationSheafMap k h t) ≫
        (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
          (σ.ofHom_regStratumSliceToRegStratumIioSlice_comp_regLocusSliceInterFootprint h
            hst)).hom.app _ ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
          ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
            (regStratumIic_subset_regStratumIio hst)))).map
            (eqToHom
              ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf_def k)) ≫
          (σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheafRestrictMap k
            (modelWithCornersHalfSpaceOrSelf.{u}
              (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
            (regStratumIic_subset_regStratumIio hst)
            (isOpen_regStratumIic_diff_regStratumIio hst hdim)
            (by rw [Module.finrank_ulift_euclideanSpace_fin]; congr 1; omega)) := by
  rw [regStratumSliceBoundaryOrientationSheafMap_def, regStratumBoundaryMap_def,
    IsManifoldBoundaryPair.orientationSheafBoundaryMap_def,
    regStratumIioSliceBoundaryOrientationSheafMap_def]
  simp only [Functor.map_comp, Category.assoc]
  -- move the restriction map of `Y_J^s` past the slice comparison of `D`
  rw [sliceNormalOrientationIso_restrictMap σ k h hst hdim]
  simp only [Functor.map_comp, Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  -- merge the moves of the twist past `ι^*`, `ι_t^*` and `ι'^*`
  rw [Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullback_map_pullbackSheafComposeIso_hom_app_assoc,
    Iso.inv_hom_id_app_assoc, Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    Sheaf.pullbackSheafComposeIso_inv_naturality_assoc]
  simp only [Sheaf.pullbackCompIsoOfComm_hom_app, Category.assoc, ← Functor.map_comp_assoc]
  congr 1
  congr 1
  simp only [Functor.map_comp, Category.assoc, Iso.app_inv]
  -- move the boundary isomorphism of `Y_J^t` to the end
  rw [Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc, Sheaf.pullbackCompIsoOfEq_inv_naturality]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  -- what is left are identifications of inverse images of the orientation sheaf of `Y_J^t`
  rw [← cancel_mono ((Sheaf.pullbackCompCompIsoOfEq (ModuleCat.{u} k)
    (f := ofHom (σ.regStratumSliceToRegStratumIioSlice h hst))
    (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))
    (h := ofHom (ContinuousMap.inclusion (σ.isManifoldBoundaryPair_regStratumIic J t).subset))
    rfl).hom.app _)]
  simp only [Functor.comp_obj, Category.assoc,
    Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app,
    Sheaf.pullbackCompIsoOfEq_hom_app_comp_hom_app,
    Sheaf.pullback_map_pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app,
    Sheaf.pullbackCompIsoOfComm_inv_app,
    Sheaf.pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app]
  rw [Sheaf.pullbackCompIsoOfEq_inv_app_comp_hom_app_of_eq _ _ ?_ ?_, Iso.hom_inv_id_app_assoc]
  -- the factorization `D → Y_J^s → Y_J^t` of the inclusion, which the rewrite leaves open
  rfl

/-- **The slice comparisons of the closed strata and the boundary maps, where `f_I ≠ 0`.** Let
`I ⊆ J`, `s < t` with `dim t = dim s + 1`, and `r = dim E_(J∖I)`. Where
`halfSpaceFunctionalOrZero (dim t + m_I).toNat ≠ 0`, the morphism
`regStratumSliceFootprintOrientationSheafMap`, made of the slice comparison of `Y_J^t ↓∩ C_IJ` and
the boundary map of `I`, is `(-1) ^ r` times `regStratumSliceBoundaryOrientationSheafMap`, made of
the boundary map of `J` and the slice comparison of `Y_J^s ↓∩ C_IJ`. Both are inverse images
along `Y_J^s ↓∩ C_IJ → ∂Y_J^t ↓∩ C_IJ` of the two sides of
`pullback_map_regStratumSliceNormalOrientationIso_hom_comp_eq_zsmul`, the sign at the boundary of
the closed stratum of `t`, followed by the same maps; for the boundary side this uses the
commutation `sliceNormalOrientationIso_restrictMap` of the slice comparisons with the restriction
maps. -/
theorem regStratumSliceFootprintOrientationSheafMap_eq_zsmul_of_ne_zero {I J : Finset A}
    (h : I ⊆ J) {s t : S} (hst : s < t) (hdim : dim t = dim s + 1)
    (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    σ.regStratumSliceFootprintOrientationSheafMap k h hst hdim =
      (-1 : ℤ) ^ Module.finrank ℝ ((α : (J \ I : Finset A)) → E α) •
        σ.regStratumSliceBoundaryOrientationSheafMap k h hst hdim := by
  rw [regStratumSliceFootprintOrientationSheafMap_eq_comp,
    regStratumSliceBoundaryOrientationSheafMap_eq_comp,
    pullback_map_regStratumSliceNormalOrientationIso_hom_comp_eq_zsmul σ k h t hf]
  simp only [Functor.map_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp]

/-- **The slice comparisons of the closed strata and the boundary maps.** Let `I ⊆ J`, `s < t`
with `dim t = dim s + 1`, and `r = dim E_(J∖I)`. The morphism
`regStratumSliceFootprintOrientationSheafMap`, made of the slice comparison
`regStratumSliceNormalOrientationIso` of `Y_J^t ↓∩ C_IJ` and the boundary map
`regStratumBoundaryMap` of `I`, is `(-1) ^ r` times `regStratumSliceBoundaryOrientationSheafMap`,
made of the boundary map of `J` and the slice comparison of `Y_J^s ↓∩ C_IJ`. This is the analogue
for the closed strata of
`regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap`. Pardon
(Definition 6.1.6, condition 3) works with graded orientation lines, in which the boundary maps
are odd, and does not write this sign.

The proof is by cases on whether `halfSpaceFunctionalOrZero (dim t + m_I).toNat` vanishes
(`regStratumSliceFootprintOrientationSheafMap_eq_zsmul_of_eq_zero` and
`regStratumSliceFootprintOrientationSheafMap_eq_zsmul_of_ne_zero`). -/
theorem regStratumSliceFootprintOrientationSheafMap_eq_zsmul {I J : Finset A} (h : I ⊆ J)
    {s t : S} (hst : s < t) (hdim : dim t = dim s + 1) :
    σ.regStratumSliceFootprintOrientationSheafMap k h hst hdim =
      (-1 : ℤ) ^ Module.finrank ℝ ((α : (J \ I : Finset A)) → E α) •
        σ.regStratumSliceBoundaryOrientationSheafMap k h hst hdim := by
  by_cases hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat = 0
  · exact σ.regStratumSliceFootprintOrientationSheafMap_eq_zsmul_of_eq_zero k h hst hdim hf
  · exact σ.regStratumSliceFootprintOrientationSheafMap_eq_zsmul_of_ne_zero k h hst hdim hf

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
