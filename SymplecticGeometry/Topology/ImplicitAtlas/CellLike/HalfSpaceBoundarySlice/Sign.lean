/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.HalfSpaceBoundarySlice.Footprint
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Boundary.Sign
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.HalfSpaceBoundarySlice.Boundary
import SymplecticGeometry.Topology.Sheaves.Pullback.Basic
import SymplecticGeometry.Topology.Sheaves.Stalks

/-!
# The sign of the slice comparison at the boundary of a closed stratum

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜`, let `I ⊆ J`, and
use the notation of `CellLike/HalfSpaceBoundarySlice/Footprint.lean`: `Y_J^t`, `∂Y_J^t`,
`C_IJ`, `C' = Y_J^t ↓∩ C_IJ`, `D = ∂Y_J^t ↓∩ C_IJ` with inclusion `ι : D → C'`, the boundary
slice `S` and `φ_C : S ≃ₜ D`. Write `r = dim E_(J∖I)`.

Where `f_I = halfSpaceFunctionalOrZero (dim t + m_I).toNat` is nonzero, this file proves that on
`D` the inverse image along `ι` of the slice comparison `regStratumSliceNormalOrientationIso` of
`C'`, followed by the boundary isomorphism
`TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso` of `Y_I^t`, is `(-1) ^ r` times the
boundary isomorphism of `Y_J^t` restricted to `D`, followed by the slice comparison
`regStratumIioSliceNormalOrientationIso` of `D`.

## Main results

* `pullback_map_regStratumSliceNormalOrientationIso_hom_comp_eq_zsmul`:
  the statement above, as an equation of morphisms of sheaves of `k`-modules on `D`.

Both sides are read on `S`, through `φ_C`, by the footprint side
(`pullback_map_regStratumSliceNormalOrientationIso_hom_comp_orientationSheafBoundaryIso_hom`,
`Footprint.lean`) and the boundary side
(`pullback_map_regStratumIioSliceNormalOrientationIso_hom_comp_eq`, `Boundary.lean`). They then
differ by the sign of
`IsNormalCoordinate.pullback_map_sliceOrientationSheafIso_hom_comp_orientationSheafBoundaryIso_hom`
(`OrientationSheaf/Slice/Boundary/Sign.lean`) for the half-space normal coordinate of `C'`. The
argument is that of `regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap`
(`ImplicitAtlas/Boundary/SliceOrientationSheaf.lean`) for the slices of the regular loci.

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

/-- **The sign of the slice comparison at the boundary of a closed stratum.** Let `I ⊆ J` with
`f_I = halfSpaceFunctionalOrZero (dim t + m_I).toNat ≠ 0`, let `C' = Y_J^t ↓∩ C_IJ` and
`D = ∂Y_J^t ↓∩ C_IJ`, and write `ι : D → C'`, `i_C : C' → Y_J^t`, `i_D : D → ∂Y_J^t`,
`i_J : ∂Y_J^t → Y_J^t` and `i_I : ∂Y_I^t → Y_I^t` for the inclusions, `ψ_C` and `ψ_D` for the
footprint maps of `C'` and `D`, `Λ = k ⊗ o(E_(J∖I))` and `r = dim E_(J∖I)`. Of the following two
morphisms of sheaves of `k`-modules on `D`, from `ι^* Hom(Λ, i_C^* o_(Y_J^t))` to
`ψ_D^* o_(∂Y_I^t)`, the first is `(-1) ^ r` times the second:

* `ι^*` of the forward map of `regStratumSliceNormalOrientationIso`, followed by the
  identification `ι^* ψ_C^* ≅ ψ_D^* i_I^*` and by `ψ_D^*` of the boundary isomorphism
  `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso` of `Y_I^t`;
* the move of the twist past `ι^*`, then the twist of the identification
  `ι^* i_C^* ≅ i_D^* i_J^*` and of `i_D^*` of the boundary isomorphism of `Y_J^t`, and last the
  forward map of `regStratumIioSliceNormalOrientationIso`.

Here `o_(∂Y_J^t)` and `o_(∂Y_I^t)` are the targets of
`TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso`, the boundary isomorphism with which
`regStratumBoundaryMap` begins. -/
theorem pullback_map_regStratumSliceNormalOrientationIso_hom_comp_eq_zsmul
    {I J : Finset A} (h : I ⊆ J) (t : S) (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumIioSliceInclusion h t))).map
          (σ.regStratumSliceNormalOrientationIso k h t).hom ≫
        (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
            (f := ofHom (σ.regStratumIioSliceInclusion h t))
            (g := ofHom (𝒜.regLocusSliceInterFootprint h
              (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))
            (f' := ofHom (𝒜.regLocusSliceInterFootprint h
              (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)))
            (g' := ofHom (ContinuousMap.inclusion
              (σ.isManifoldBoundaryPair_regStratumIic I t).subset))
            (by
              ext x : 1
              apply Subtype.ext
              simp only [hom_comp, hom_ofHom, ContinuousMap.comp_apply,
                coe_regLocusSliceInterFootprint_apply, ContinuousMap.coe_inclusion,
                Set.coe_inclusion]
              exact congrArg (𝒜.regLocusSliceFootprint h)
                (Subtype.ext (σ.coe_coe_regStratumIioSliceInclusion_apply h t x)))).hom.app
          ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k) ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)))).map
          ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheafBoundaryIso k).hom =
      (-1 : ℤ) ^ Module.finrank ℝ ((α : (J \ I : Finset A)) → E α) •
        ((Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
            (ofHom (σ.regStratumIioSliceInclusion h t))).hom.app
            ((Sheaf.pullback (ModuleCat.{u} k)
              (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).obj
              ((σ.isManifoldBoundaryPair_regStratumIic J t).orientationSheaf k)) ≫
          (sheafCompose _ (ihom (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
            ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
                (f := ofHom (σ.regStratumIioSliceInclusion h t))
                (g := ofHom (ContinuousMap.subtypeVal
                  (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))
                (f' := ofHom (ContinuousMap.subtypeVal
                  (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))
                (g' := ofHom (ContinuousMap.inclusion
                  (σ.isManifoldBoundaryPair_regStratumIic J t).subset))
                (by ext x : 1; exact Subtype.ext (by simp))).hom.app
                ((σ.isManifoldBoundaryPair_regStratumIic J t).orientationSheaf k) ≫
              (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                  (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))).map
                ((σ.isManifoldBoundaryPair_regStratumIic J t).orientationSheafBoundaryIso k).hom) ≫
          (σ.regStratumIioSliceNormalOrientationIso k h t).hom) := by
  let := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
  -- the two sides, read on the boundary slice `S` through `φ_C`
  have hF :=
    σ.pullback_map_regStratumSliceNormalOrientationIso_hom_comp_orientationSheafBoundaryIso_hom k h
      t hf
  have hB := σ.pullback_map_regStratumIioSliceNormalOrientationIso_hom_comp_eq k h t hf
  -- the sign of the slice isomorphism against the boundary isomorphism of `C'`
  have hS := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
    hf).pullback_map_sliceOrientationSheafIso_hom_comp_orientationSheafBoundaryIso_hom k
    (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero
      (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf))
    (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)
  have hS' := congrArg (Sheaf.pullback (ModuleCat.{u} k)
    (ofHom (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
      hf).boundarySliceHomeomorph.toContinuousMap)).map hS
  rw [Functor.map_comp] at hS'
  -- put the sign of `hS'` into the footprint side, and pull it to the front
  conv at hF => rhs; simp only [Functor.map_comp, Category.assoc]
  conv at hB => rhs; simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hS'] at hF
  conv at hF => rhs; simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Functor.map_zsmul]
  -- what the sign multiplies is the boundary side
  rw [← hB, ← Preadditive.zsmul_comp, ← Functor.map_zsmul] at hF
  -- `φ_C^*` is faithful since `φ_C` is surjective; then cancel the trailing isomorphism
  refine (Sheaf.jointlyFaithful_pullback (A := ModuleCat.{u} k)
    (fun _ : Unit ↦ ofHom ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryPreimageHomeomorph
      (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)
      (𝒜.regLocusSlice h)).toContinuousMap)
    fun x ↦ ⟨(), _, Homeomorph.apply_symm_apply _ x⟩).map_injective fun _ ↦ ?_
  exact (cancel_mono _).1 hF

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
