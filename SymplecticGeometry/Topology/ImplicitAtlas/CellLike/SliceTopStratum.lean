/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.TopStratum
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.InteriorLocalHomeomorph

/-!
# The slice comparisons and the orientation sheaves of closed strata of full dimension

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` of virtual dimension
`d` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`), let `I ⊆ J`, and let `t` be a
stratum with `dim t = d`. Write `Y_I^t = σ.regStratumIic I t` for the closed stratum of `t` in the
regular locus `X_I^reg`, `C_IJ = regLocusSlice h` for the slice of `X_J^reg` over `X_I^reg`, and
`D = Y_J^t ↓∩ C_IJ` for its part in `Y_J^t`.

* `sliceNormalOrientationIso_regStratumIicOrientationIso`: the slice comparison
  `regStratumSliceNormalOrientationIso` of `D` and the slice comparison
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceNormalOrientationIso` of `C_IJ` commute with the
  identifications `regStratumIicOrientationIso` of the orientation sheaves of `Y_J^t` and `Y_I^t`
  with the inverse images of those of `X_J^reg` and `X_I^reg`, with no sign. This is the analogue,
  with `X^reg` in place of the boundary of a closed stratum one dimension up, of
  `sliceNormalOrientationIso_restrictMap` (`CellLike/SliceRestrictMap.lean`). It is the case of the
  inclusions `Y_J^t → X_J^reg` and `Y_I^t → X_I^reg` of
  `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso_comm_of_isLocalHomeomorph`
  (`OrientationSheaf/Slice/InteriorLocalHomeomorph.lean`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6, conditions 2 and 3).
-/

public section

noncomputable section

open CategoryTheory Set Topology TopCat SymplecticGeometry TensorProduct Set.Notation Manifold
  Module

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

variable (k : Type u) [CommRing k]

/-! The proof of `sliceNormalOrientationIso_regStratumIicOrientationIso` names the same dimensions
and twist many times; these local notations abbreviate them. -/

/-- The dimension `dim t + ∑ α ∈ I, dim E_α` of the closed stratum `Y_I^t`. -/
local notation "𝔡 " t:max I:max => dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)
/-- The twist by `k ⊗ o(E_(J∖I))`. -/
local notation3:max "𝕆 " I:max J:max =>
  ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))

open IsManifoldBoundaryPair in
/-- **The slice comparisons commute with the orientation sheaves of closed strata of full
dimension.** For `I ⊆ J` and a stratum `t` with `dim t = d`, write `D = Y_J^t ↓∩ C_IJ`,
`i : D → Y_J^t` and `ι : D → C_IJ` (`regStratumIicSliceInclusion`) for its inclusions,
`ψ : D → Y_I^t` for its footprint map and `ψ_IJ : C_IJ → X_I^reg` for that of the slice, and
`j_I : Y_I^t → X_I^reg`, `j_J : Y_J^t → X_J^reg` for the inclusions. Two morphisms of sheaves of
`k`-modules on `D`, from `Hom(k ⊗ o(E_(J∖I)), i^* j_J^* o_(X_J^reg))` to `ψ^* o_(Y_I^t)`, agree:

* the twist of the inverse image along `i` of the identification `regStratumIicOrientationIso` of
  `j_J^* o_(X_J^reg)` with `o_(Y_J^t)`, followed by the slice comparison
  `regStratumSliceNormalOrientationIso` of `D`;
* the inverse image along `ι` of the slice comparison
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceNormalOrientationIso` of `C_IJ`, followed by the
  inverse image along `ψ` of the identification `regStratumIicOrientationIso` of
  `j_I^* o_(X_I^reg)` with `o_(Y_I^t)`, with the identifications of inverse images along equal
  composites (`TopCat.Sheaf.pullbackCompIsoOfEq`) and of the twist moved past `ι^*`
  (`TopCat.Sheaf.pullbackSheafComposeIso`) that make the composites typecheck.

There is no sign. -/
theorem sliceNormalOrientationIso_regStratumIicOrientationIso {I J : Finset A} (h : I ⊆ J)
    {t : S} (hdim : dim t = d) :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    (sheafCompose _ (𝕆 I J)).map ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).map
          (regStratumIicOrientationIso (σ := σ) J k hdim).hom) ≫
      (σ.regStratumSliceNormalOrientationIso k h t).hom =
    (sheafCompose _ (𝕆 I J)).map
        (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) rfl).app _).hom ≫
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
            (f := ofHom (σ.regStratumIicSliceInclusion h t))
            (g := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))
            (TopCat.ofHom_preimageValInclusion_comp_subtypeVal _ _)).app _).inv) ≫
      (Sheaf.pullbackSheafComposeIso (𝕆 I J)
        (ofHom (σ.regStratumIicSliceInclusion h t))).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumIicSliceInclusion h t))).map
        (𝒜.regLocusSliceNormalOrientationIso k h).hom ≫
      ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
        (σ.regLocusSliceFootprint_comp_regStratumIicSliceInclusion h t)).app _).hom ≫
      ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) rfl).app _).inv ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).map
        (regStratumIicOrientationIso (σ := σ) I k hdim).hom := by
  have hM := σ.isManifoldBoundaryPair_regStratumIic
  have hfp := σ.regLocusSliceFootprint_mem_regStratumIic_iff h t
  have hopen (I : Finset A) := isOpen_regStratumIic_diff_regStratumIio_of_dim_eq (σ := σ) I hdim
  have hd (I : Finset A) :
      finrank ℝ (ULift.{u} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))) = (𝔡 t I).toNat := by
    rw [Module.finrank_ulift_euclideanSpace_fin, regLocusDim_def, hdim]
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  let := (hM J t).chartedSpace
  let := (hM I t).chartedSpace
  -- the shared lemma, for the inclusions `Y_J^t → X_J^reg` and `Y_I^t → X_I^reg`, whose
  -- comparison maps `regStratumIicOrientationIso` are on the manifold interiors the comparisons
  -- along the open embeddings `Y_J^t° → X_J^reg` and `Y_I^t° → X_I^reg`
  have key := IsNormalCoordinate.sliceOrientationSheafIso_comm_of_isLocalHomeomorph k
    ((hd J).trans Module.finrank_ulift_euclideanSpace_fin.symm)
    ((hd I).trans Module.finrank_ulift_euclideanSpace_fin.symm)
    (ContinuousMap.subtypeVal (σ.regStratumIic J t))
    (isOpenEmbedding_subtypeVal_comp_subtypeVal_interior (hM J t) (hopen J)).isLocalHomeomorph
    (ContinuousMap.subtypeVal (σ.regStratumIic I t))
    (isOpenEmbedding_subtypeVal_comp_subtypeVal_interior (hM I t) (hopen I)).isLocalHomeomorph
    (((hM J t).pullbackOrientationSheafIso k _ (hopen J) (hd J)).hom ≫
      eqToHom ((hM J t).orientationSheaf_def k))
    (((hM I t).pullbackOrientationSheafIso k _ (hopen I) (hd I)).hom ≫
      eqToHom ((hM I t).orientationSheaf_def k))
    ((hM J t).interiorChartedSpace (hd J)) ((hM I t).interiorChartedSpace (hd I))
    (pullback_map_pullbackOrientationSheafIso_hom_comp_pullbackIsoOfIsLocalHomeomorph k _ (hM J t)
      (hopen J) (hd J))
    (pullback_map_pullbackOrientationSheafIso_hom_comp_pullbackIsoOfIsLocalHomeomorph k _ (hM I t)
      (hopen I) (hd I))
    (𝒜.isNormalCoordinate_regLocusSlice h) (σ.isNormalCoordinate_regStratumSlice h t)
    (𝒜.regLocusSliceFootprint h) (𝒜.isLocalHomeomorph_regLocusSliceFootprint h)
    (𝒜.regLocusSliceInterFootprint h hfp) (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h hfp)
    (fun x ↦ (ConcreteCategory.congr_hom
      (σ.regLocusSliceFootprint_comp_regStratumIicSliceInclusion h t) x).symm)
  -- unfold the slice comparisons and the identifications of the orientation sheaves of the
  -- closed strata, and cancel the identification `orientationSheaf_def` of `Y_I^t` at the end
  rw [regStratumSliceNormalOrientationIso_hom, regLocusSliceNormalOrientationIso_hom,
    regStratumIicOrientationIso_def, regStratumIicOrientationIso_def,
    ← cancel_mono ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
      hfp))).map (eqToHom ((hM I t).orientationSheaf_def k)))]
  simp only [Category.assoc, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id, Category.comp_id, Iso.app_hom, Iso.app_inv] at key ⊢
  rw [← Functor.map_comp_assoc, ← Functor.map_comp]
  exact key

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
