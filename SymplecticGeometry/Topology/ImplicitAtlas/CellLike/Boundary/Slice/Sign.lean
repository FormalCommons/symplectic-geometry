/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Slice.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.RegLocusOrientation.BoundaryMap
public import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Slice.OrientationSheaf
import SymplecticGeometry.Topology.Sheaves.Pullback.Prism

/-!
# The sign of the slice comparisons on the slices of the closed strata of a boundary face

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by `(S, ∂S)`,
`𝒜' = 𝒜.boundaryAtlas` its boundary atlas, `σ' = σ.boundaryStratification` the stratification of
`𝒜'` by the boundary faces, `I ⊆ J`, `s` a boundary face, and `r = dim E_(J∖I)`. Write `C` and
`C'` for the slices `regLocusSlice h` of `𝒜` and `𝒜'`, `Y_J^s`, `Y_I^s` for the closed strata of
`s` of `σ` and `Y'_J`, `Y'_I` for those of `σ'`, and
`φ = boundaryRegStratumSliceHomeomorph h s : Y'_J ↓∩ C' ≃ₜ Y_J^s ↓∩ C`
(`CellLike/Boundary/Slice/Basic.lean`).

This file proves
`pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryIso`:
on `Y'_J ↓∩ C'`, the pullback along `φ` of the slice comparison
`regLocusSliceInterNormalOrientationIso` of `𝒜` on `Y_J^s ↓∩ C`, followed by the boundary
isomorphism `regLocusOrientationSheafBoundaryIso k I` of the regular loci at `I`, is `(-1) ^ r`
times the boundary isomorphism `regLocusOrientationSheafBoundaryIso k J` inside the twist,
followed by the slice comparison `regLocusSliceInterNormalOrientationIso` of `𝒜'` on
`Y'_J ↓∩ C'`. Both are read between the identifications of iterated pullbacks of the squares of
`CellLike/Boundary/Slice/Basic.lean` and `CellLike/Boundary/ClosedStratum.lean`.

It is the same statement on the slices of the regular loci,
`pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryIso`
(`ImplicitAtlas/Boundary/Slice/OrientationSheaf.lean`), restricted to the slices of the closed
strata by `TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm_id`
(`Sheaves/Pullback/Prism.lean`), with the factor `(-1) ^ r`. That statement holds for every
`I ⊆ J`, including those for which the slice of the boundary atlas is empty, so no case
distinction is needed here.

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

/-- **The sign of the slice comparisons on the slices of the closed strata of a boundary face.**
Let `I ⊆ J`, `s` a boundary face, `r = dim E_(J∖I)`, `𝒜'` the boundary atlas and `σ'` the
boundary stratification, and use the notation of the module docstring.
Of the following two morphisms of sheaves of `k`-modules on `Y'_J ↓∩ C'`, the first is
`(-1) ^ r` times the second:

* `φ^*` of the forward map of `regLocusSliceInterNormalOrientationIso` of `𝒜` for `Y_J^s` and
  `Y_I^s`, followed by the identifications of the footprint square
  (`ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph`) and of the square
  of the inclusions of `Y'_I` and `Y_I^s` in the regular loci
  (`ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion`), and by the pullback
  of `regLocusOrientationSheafBoundaryIso k I`;
* the move of the twist past `φ^*`, then inside the twist the identifications of the squares
  `ofHom_subtypeVal_comp_boundaryRegStratumIicHomeomorph` and
  `ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion` and the pullback of
  `regLocusOrientationSheafBoundaryIso k J`, and last the forward map of
  `regLocusSliceInterNormalOrientationIso` of `𝒜'` for `Y'_J` and `Y'_I`. -/
theorem
    pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryIso
    {I J : Finset A} (h : I ⊆ J) (s : bdS) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
    (Sheaf.pullback (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
        (σ.boundaryRegStratumSliceHomeomorph h s)).hom).map
        (𝒜.regLocusSliceInterNormalOrientationIso k h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (σ.ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph h s)).inv.app
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
          (σ.regStratumIic I s)))).obj
          (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) ≫
      (Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterFootprint h
            (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
          (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion (I := I) s)).inv.app
          (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
            (σ.boundaryStratification.regStratumIic I s)))).map
          (𝒜.regLocusOrientationSheafBoundaryIso k I).hom) =
    (-1 : ℤ) ^ Module.finrank ℝ ((α : (J \ I : Finset A)) → E α) •
      ((Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
          (isoOfHomeo (X := of _) (Y := of _)
            (σ.boundaryRegStratumSliceHomeomorph h s)).hom).hom.app
          ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
            (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).obj
            ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
              (σ.regStratumIic J s)))).obj
              (orientationSheaf k (𝒜.regLocus J)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))))) ≫
        (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
            (σ.ofHom_subtypeVal_comp_boundaryRegStratumIicHomeomorph h s)).inv.app
            ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
              (σ.regStratumIic J s)))).obj
              (orientationSheaf k (𝒜.regLocus J)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J)))) ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
              (σ.boundaryStratification.regStratumIic J s ↓∩
                𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)))).map
            ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
              (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion (I := J) s)).inv.app
              (orientationSheaf k (𝒜.regLocus J)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))) ≫
            (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                (σ.boundaryStratification.regStratumIic J s)))).map
              (𝒜.regLocusOrientationSheafBoundaryIso k J).hom)) ≫
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterNormalOrientationIso k h
          (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s)).hom) := by
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
  rw [regLocusSliceInterNormalOrientationIso_hom, regLocusSliceInterNormalOrientationIso_hom]
  simp only [Iso.app_hom, Iso.app_inv]
  -- read the squares in the orientation of the restriction lemma
  -- `TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm_id`
  have hc {P Q R Z : TopCat.{u}} {f : P ⟶ Q} {g : Q ⟶ Z} {f' : P ⟶ R} {g' : R ⟶ Z}
      (w : f ≫ g = f' ≫ g') (F : Z.Sheaf (ModuleCat.{u} k)) :
      (Sheaf.pullbackCompIsoOfComm _ w).inv.app F =
        (Sheaf.pullbackCompIsoOfComm _ w.symm).hom.app F :=
    congrArg Iso.hom (Sheaf.pullbackCompIsoOfComm_symm_app w F)
  rw [hc (σ.ofHom_subtypeVal_comp_boundaryRegStratumIicHomeomorph h s),
    hc (σ.ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph h s),
    ← Sheaf.pullbackCompIsoOfComm_inv_app (w := ofHom_preimageValInclusion_comp_subtypeVal _ _),
    ← Sheaf.pullbackCompIsoOfComm_inv_app (w := ofHom_preimageValInclusion_comp_subtypeVal _ _),
    hc (ofHom_preimageValInclusion_comp_subtypeVal _ _),
    hc (ofHom_preimageValInclusion_comp_subtypeVal _ _),
    Sheaf.pullbackCompIsoOfComm_hom_app
      (w := (ofHom_preimageValInclusion_comp_subtypeVal _ _).symm),
    Sheaf.pullbackCompIsoOfComm_hom_app
      (w := (ofHom_preimageValInclusion_comp_subtypeVal _ _).symm)]
  have H :=
    pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryIso
      (𝒜 := 𝒜) k h
  rw [Sheaf.pullbackCompIsoOfComm_hom_app
    (w := (𝒜.ofHom_subtypeVal_regLocusSlice_comp_regLocusBoundaryAtlasInclusion h).symm)] at H
  exact TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm_id _ _
    (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion J s)
    (σ.ofHom_subtypeVal_comp_boundaryRegStratumIicHomeomorph h s).symm
    (σ.ofHom_regStratumIicSliceInclusion_comp_regLocusSliceBoundaryAtlasInclusion h s).symm
    (𝒜.ofHom_subtypeVal_regLocusSlice_comp_regLocusBoundaryAtlasInclusion h).symm _ _
    (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I s)
    (σ.ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph h s).symm
    (𝒜.ofHom_regLocusSliceFootprint_comp_regLocusBoundaryAtlasInclusion h).symm
    _ _ _ _ _ _ _ _ _ _ H

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end

end
