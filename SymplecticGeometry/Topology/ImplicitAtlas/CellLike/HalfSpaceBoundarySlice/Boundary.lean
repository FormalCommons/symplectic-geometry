/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Boundary.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.HalfSpaceBoundarySlice.Footprint
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.BoundaryIsoPullback
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Boundary.InverseImage
import SymplecticGeometry.Topology.Sheaves.Pullback.Prism

/-!
# The boundary side of the sign of the slice comparison on the boundary slice

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜`, let `I ⊆ J`, and
use the notation of `CellLike/HalfSpaceBoundarySlice/Footprint.lean`: `Y_J^t`, `∂Y_J^t`,
`C_IJ`, `C' = Y_J^t ↓∩ C_IJ` charted on the half-space of the nonzero functional `f_I`, its
manifold boundary `∂C'` with inclusion `j`, the boundary slice `S`, `β : S ≃ₜ ∂C'`,
`D = ∂Y_J^t ↓∩ C_IJ` with inclusion `ι : D → C'`, `φ_C : S ≃ₜ D` and the footprint map `ψ'`.

This file reads, on `S`, the move of the twist past `ι^*`, followed by the boundary isomorphism
`TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso` of `Y_J^t` restricted to `D` and by
the slice comparison `regStratumIioSliceNormalOrientationIso` of `D`, as the inverse image along
`β` of the adjoint transpose of
`SymplecticGeometry.IsNormalCoordinate.boundarySliceOrientationSheafMap` of the half-space normal
coordinate of `C'`, followed by the comparison `regStratumBoundarySliceOrientationSheafIso` of the
boundary slice. It is the counterpart, for the boundary isomorphism of `Y_J^t`, of the footprint
side of `Footprint.lean`, which uses the boundary isomorphism of `Y_I^t`.

## Main definitions and results

* `regStratumIioSliceBoundaryOrientationSheafMap`: the morphism of sheaves on `D` made of the
  boundary isomorphism of `Y_J^t` restricted to `D` and the slice comparison of `D`.
* `pullback_map_regStratumIioSliceNormalOrientationIso_hom_comp_eq`: the statement above, as an
  equation of morphisms of sheaves of `k`-modules on `S`.

The proof follows
`TauCeti.ImplicitAtlasWithBoundary.regLocusBoundarySliceOrientationSheafMap_eq` of
`ImplicitAtlas/Boundary/SliceOrientationSheaf.lean`, which does the same for the slices of the
regular loci. It reads the slice comparison of `D` in the charts of the boundary slice
(`pullback_map_regStratumIioSliceNormalOrientationIso_hom`), reads the adjoint transpose of
`boundarySliceOrientationSheafMap` in inverse-image form (`SymplecticGeometry.IsNormalCoordinate`'s
lemma `pullback_map_homEquiv_symm_boundarySliceOrientationSheafMap_comp`),
moves the boundary isomorphism of `Y_J^t` to the manifold boundary
(`TauCeti.IsManifoldBoundaryPair.pullback_map_orientationSheafBoundaryIso_hom_comp`), and
moves it around the identifications of iterated inverse images that are left
(`TopCat.Sheaf.pullback_map_comp_pullbackCompIsoOfEq_of_comm`).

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

/-- **The boundary isomorphism at `J`, followed by the slice comparison of the boundary of a
closed stratum.** Let `I ⊆ J`, `C' = Y_J^t ↓∩ C_IJ` and `D = ∂Y_J^t ↓∩ C_IJ`, write
`ι : D → C'`, `i_C : C' → Y_J^t`, `i_D : D → ∂Y_J^t` and `i_J : ∂Y_J^t → Y_J^t` for the
inclusions, `ψ_D` for the footprint map of `D`, and `Λ = k ⊗ o(E_(J∖I))`. This is the morphism of
sheaves of `k`-modules on `D`, from `ι^* Hom(Λ, i_C^* o_(Y_J^t))` to `ψ_D^* o_(∂Y_I^t)`, made of
the move of the twist past `ι^*` (`TopCat.Sheaf.pullbackSheafComposeIso`), the twist of the
identification `ι^* i_C^* ≅ i_D^* i_J^*` of the square
`ofHom_regStratumIioSliceInclusion_comp_subtypeVal` and of `i_D^*` of the boundary isomorphism
`TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso` of `Y_J^t`, and the forward map of
the slice comparison `regStratumIioSliceNormalOrientationIso` of `D`
(`regStratumIioSliceBoundaryOrientationSheafMap_def`). -/
def regStratumIioSliceBoundaryOrientationSheafMap {I J : Finset A} (h : I ⊆ J) (t : S) :
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumIioSliceInclusion h t))).obj
        ((sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).obj
            ((σ.isManifoldBoundaryPair_regStratumIic J t).orientationSheaf k))) ⟶
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)))).obj
        ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf k) :=
  (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
      (ofHom (σ.regStratumIioSliceInclusion h t))).hom.app
      ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).obj
        ((σ.isManifoldBoundaryPair_regStratumIic J t).orientationSheaf k)) ≫
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
      ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
          (σ.ofHom_regStratumIioSliceInclusion_comp_subtypeVal h t)).hom.app
          ((σ.isManifoldBoundaryPair_regStratumIic J t).orientationSheaf k) ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
            (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))).map
          ((σ.isManifoldBoundaryPair_regStratumIic J t).orientationSheafBoundaryIso k).hom) ≫
    (σ.regStratumIioSliceNormalOrientationIso k h t).hom

/-- `regStratumIioSliceBoundaryOrientationSheafMap` is the move of the twist past `ι^*`, followed
by the twist of the identification of the square of inclusions and of `i_D^*` of the boundary
isomorphism of `Y_J^t`, and by the slice comparison of `D`. -/
theorem regStratumIioSliceBoundaryOrientationSheafMap_def {I J : Finset A} (h : I ⊆ J) (t : S) :
    σ.regStratumIioSliceBoundaryOrientationSheafMap k h t =
      (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
          (ofHom (σ.regStratumIioSliceInclusion h t))).hom.app
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).obj
            ((σ.isManifoldBoundaryPair_regStratumIic J t).orientationSheaf k)) ≫
        (sheafCompose _ (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
              (σ.ofHom_regStratumIioSliceInclusion_comp_subtypeVal h t)).hom.app
              ((σ.isManifoldBoundaryPair_regStratumIic J t).orientationSheaf k) ≫
            (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))).map
              ((σ.isManifoldBoundaryPair_regStratumIic J t).orientationSheafBoundaryIso k).hom) ≫
        (σ.regStratumIioSliceNormalOrientationIso k h t).hom :=
  (rfl)

/-- **The boundary side of the sign of the slice comparison on the boundary slice.** Let
`I ⊆ J` with `f_I = halfSpaceFunctionalOrZero (dim t + m_I).toNat ≠ 0`, and let `C'`, `∂C'`,
`j`, `S`, `β`, `D`, `ι`, `φ_C` and `ψ'` be as in the module docstring; write `i_C : C' → Y_J^t`,
`i_D : D → ∂Y_J^t` and `i_J : ∂Y_J^t → Y_J^t` for the inclusions, `ψ_D` for the footprint map
`regLocusSliceInterFootprint` of `D`, `φ_I` for `boundaryHomeomorph` of `Y_I^t`, `h'` for the
half-space normal coordinate of `C'`, and `Λ = k ⊗ o(E_(J∖I))`. Then two
morphisms of sheaves of `k`-modules on `S`, from `φ_C^* ι^* Hom(Λ, i_C^* o_(Y_J^t))` to
`ψ'^* o_(∂Y_I^t)`, agree, `o_(∂Y_I^t)` being the orientation sheaf of the manifold boundary of
`Y_I^t` for the half-space model of `f_I`, charted on `ker f_I`:

* `φ_C^*` of `regStratumIioSliceBoundaryOrientationSheafMap`, that is, of the move of the twist
  past `ι^*`, then the twist of the identification
  `ι^* i_C^* ≅ i_D^* i_J^*` and of `i_D^*` of the boundary isomorphism
  `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso` of `Y_J^t`, then the forward map of
  `regStratumIioSliceNormalOrientationIso`; then the identification `φ_C^* ψ_D^* ≅ ψ'^* φ_I^*`
  and `ψ'^*` of the transport `orientationSheafPullbackIsoOfFinrankEq` along `φ_I`;
* the identification `φ_C^* ι^* ≅ β^* j^*`, then `β^*` of the twist of the reading
  `TauCeti.IsManifoldBoundaryPair.orientationSheaf_eq_halfSpaceModelWithCorners` of the
  orientation sheaf of `Y_J^t`, followed by the morphism `j^* Hom(Λ, i_C^* o_(Y_J^t)) ⟶ o_(∂C')`
  that the adjunction between `j^*` and `j_*` attaches to
  `SymplecticGeometry.IsNormalCoordinate.boundarySliceOrientationSheafMap` of `h'`; and last the
  comparison `regStratumBoundarySliceOrientationSheafIso`.

There is no sign. -/
theorem pullback_map_regStratumIioSliceNormalOrientationIso_hom_comp_eq
    {I J : Finset A} (h : I ⊆ J) (t : S) (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t hf).chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
      hf).boundary.chartedSpace
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((σ.isManifoldBoundaryPair_regStratumIic J
        t).boundaryPreimageHomeomorph
          (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)
          (𝒜.regLocusSlice h)).toContinuousMap)).map
        (σ.regStratumIioSliceBoundaryOrientationSheafMap k h t) ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
          (f := ofHom ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryPreimageHomeomorph
            (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)
            (𝒜.regLocusSlice h)).toContinuousMap)
          (g := ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)))
          (f' := ofHom (σ.regStratumSliceFootprintBoundary h t hf))
          (g' := ofHom ((σ.isManifoldBoundaryPair_regStratumIic I t).boundaryHomeomorph
            hf).toContinuousMap)
          (by ext x : 1; exact (σ.boundaryHomeomorph_regStratumSliceFootprintBoundary_apply h t hf
            x).symm)).hom.app
          ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf k) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceFootprintBoundary h t hf))).map
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom ((σ.isManifoldBoundaryPair_regStratumIic I
            t).boundaryHomeomorph hf).toContinuousMap)).map
            (eqToHom ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf_def
              k)) ≫
          (orientationSheafPullbackIsoOfFinrankEq k _
            (modelWithCornersHalfSpaceOrSelf.{u}
              (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
            (finrank_ker_halfSpaceFunctionalOrZero_toNat
              (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)))
            ((σ.isManifoldBoundaryPair_regStratumIic I t).boundaryHomeomorph hf)).hom) =
    (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (f := ofHom ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryPreimageHomeomorph
          (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)
          (𝒜.regLocusSlice h)).toContinuousMap)
        (g := ofHom (σ.regStratumIioSliceInclusion h t))
        (f' := ofHom (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
          hf).boundarySliceHomeomorph.toContinuousMap)
        (g' := ofHom (ContinuousMap.subtypeVal
          (((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
            ).halfSpaceModelWithCorners hf).boundary (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h))))
        (by
          ext x : 1
          refine Subtype.ext (Subtype.ext ?_)
          simp)).hom.app
        ((sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).obj
            ((σ.isManifoldBoundaryPair_regStratumIic J t).orientationSheaf k))) ≫
      (Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
            hf).boundarySliceHomeomorph.toContinuousMap)).map
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
            (((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
              ).halfSpaceModelWithCorners hf).boundary
                (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h))))).map
            ((sheafCompose _ (ihom (ModuleCat.of k
                (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
              ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                  (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).map
                (eqToHom (IsManifoldBoundaryPair.orientationSheaf_eq_halfSpaceModelWithCorners k
                  (σ.isManifoldBoundaryPair_regStratumIic J t)
                  (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t)
                    hf))))) ≫
          ((Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) (ofHom
              (ContinuousMap.subtypeVal
                (((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
                  ).halfSpaceModelWithCorners hf).boundary
                    (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h))))).homEquiv _ _).symm
            ((σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
              hf).boundarySliceOrientationSheafMap k
              (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)
              (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero
                (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t)
                  hf)))) ≫
      (σ.regStratumBoundarySliceOrientationSheafIso k h t hf).hom := by
  have hS := σ.pullback_map_regStratumIioSliceNormalOrientationIso_hom k h t hf
  have hB := letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
    hf).pullback_map_homEquiv_symm_boundarySliceOrientationSheafMap_comp k
    (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)
    (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero
      (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf))
  -- read the slice comparison of `D` and the adjoint of `boundarySliceOrientationSheafMap` in the
  -- charts of the boundary slice
  simp only [Functor.map_comp, Category.assoc] at hS hB
  rw [regStratumIioSliceBoundaryOrientationSheafMap_def,
    regStratumBoundarySliceOrientationSheafIso_def, Iso.trans_hom, Iso.symm_hom]
  simp only [Functor.map_comp, Category.assoc]
  -- `refine` and not `rw`: the factors of `hS` agree with those of the goal only up to unfolding
  -- the names of the sheaves, which `rw` does not see through
  refine (whisker_eq _ (whisker_eq _ (whisker_eq _ hS))).trans ?_
  rw [reassoc_of% hB]
  -- the slice isomorphism of the boundary slice and the footprint isomorphism end both sides
  simp only [← Category.assoc]
  refine eq_whisker (eq_whisker ?_ _) _
  simp only [Category.assoc]
  -- move the twist past `φ_C^*` to the front; `erw` here and below, for the same reason as above
  erw [Sheaf.pullbackSheafComposeIso_hom_naturality_assoc,
    Sheaf.pullbackSheafComposeIso_hom_naturality_assoc]
  -- compose with `φ_C^* ι^* ≅ (β ≫ j)^*`; then both sides start with the move of the twist past
  -- `(β ≫ j)^*`
  rw [← cancel_epi (letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t hf).chartedSpace
    (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
    (f := ofHom ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryPreimageHomeomorph
      (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)
      (𝒜.regLocusSlice h)).toContinuousMap)
    (g := ofHom (σ.regStratumIioSliceInclusion h t))
    (h := ofHom (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
      hf).boundarySliceHomeomorph.toContinuousMap ≫ ofHom (ContinuousMap.subtypeVal
        (((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
          ).halfSpaceModelWithCorners hf).boundary (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h))))
    (by
      ext x : 1
      refine Subtype.ext (Subtype.ext ?_)
      simp)).inv.app _)]
  erw [Sheaf.pullbackSheafComposeIso_hom_app_of_comp_eq_assoc]
  simp only [Sheaf.pullbackCompIsoOfComm_hom_app, Category.assoc, Iso.inv_hom_id_app_assoc]
  erw [Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc, Iso.inv_hom_id_app_assoc,
    Sheaf.pullbackSheafComposeIso_hom_naturality_assoc]
  refine whisker_eq _ ?_
  -- both sides are now the twist of a morphism of sheaves on `S`; compare those
  simp only [← Functor.map_comp]
  congr 1
  -- what is left: the boundary isomorphism of `Y_J^t`, read back on its manifold boundary, moved
  -- around the identifications of iterated inverse images
  have hJ := letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    IsManifoldBoundaryPair.pullback_map_orientationSheafBoundaryIso_hom_comp k
      (σ.isManifoldBoundaryPair_regStratumIic J t)
      (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)
  rw [Functor.map_comp, Category.assoc] at hJ
  exact Sheaf.pullback_map_comp_pullbackCompIsoOfEq_of_comm _ _ _ _ _ _ _ _ hJ

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
