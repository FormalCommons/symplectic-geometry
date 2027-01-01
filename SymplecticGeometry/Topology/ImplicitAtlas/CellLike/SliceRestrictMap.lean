/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.StratumBoundarySlice
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.InteriorLocalHomeomorph
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.RestrictMapStalk
import TauCeti.Topology.Category.TopCat.Subspace

/-!
# The slice comparisons of the closed strata and the restriction maps of orientation sheaves

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a preorder `S`
with dimension function `dim` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`), and
let `I ⊆ J` and `s < t` with `dim t = dim s + 1`. Write `Y_I^s = σ.regStratumIic I s` for the closed
stratum of `s` in the regular locus `X_I^reg` and `∂Y_I^t = σ.regStratumIio I t` for the boundary of
the closed stratum of `t`, so that `Y_I^s ⊆ ∂Y_I^t`. Write `C_IJ = regLocusSlice h` for the slice of
`X_J^reg` over `X_I^reg`.

* `regStratumSliceToRegStratumIioSlice h hst`: the inclusion of the slice `C_IJ ∩ Y_J^s` in the
  slice `C_IJ ∩ ∂Y_J^t`.
* `ofHom_regStratumSliceToRegStratumIioSlice_comp_regLocusSliceInterFootprint`: the footprint maps
  of the two slices commute with these inclusions and the inclusion `Y_I^s → ∂Y_I^t`, as a square
  of `TopCat`; it is the case of these inclusions of
  `TauCeti.ImplicitAtlasWithBoundary.comp_ofHom_regLocusSliceInterFootprint`
  (`NormalCoordinate.lean`). `regLocusSliceInterFootprint_comp_regStratumSliceToRegStratumIioSlice`
  is the same square as an equality of continuous maps.
* `preimage_inclusion_comp_regStratumIio_inter_regLocusSlice`: under a map to `Y_J^s`, the
  preimages of `C_IJ ∩ ∂Y_J^t` and of `C_IJ ∩ Y_J^s` agree.
* `sliceNormalOrientationIso_restrictMap`: the slice comparisons
  `regStratumSliceNormalOrientationIso` of `C_IJ ∩ Y_J^s` and
  `regStratumIioSliceNormalOrientationIso` of `C_IJ ∩ ∂Y_J^t` commute with the restriction maps
  `TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap` of `Y_J^s` and `Y_I^s` from
  `∂Y_J^t` and `∂Y_I^t`, the last factors of `regStratumBoundaryMap`, with no sign. It is the case
  of the inclusions `Y_J^s → ∂Y_J^t` and `Y_I^s → ∂Y_I^t` of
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

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

section Inclusion

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)

/-- For `s < t`, the inclusion of the slice `C_IJ ∩ Y_J^s` in the closed stratum of `s` into the
slice `C_IJ ∩ ∂Y_J^t` in the boundary of the closed stratum of `t`: the restriction of the
inclusion `Y_J^s → ∂Y_J^t` to the preimage of `C_IJ ∩ ∂Y_J^t`. That preimage equals
`C_IJ ∩ Y_J^s` only by unfolding, and the source is stated as the slice `C_IJ ∩ Y_J^s` because
`regStratumSliceNormalOrientationIso` lives on that set. -/
abbrev regStratumSliceToRegStratumIioSlice {I J : Finset A} (h : I ⊆ J) {s t : S} (hst : s < t) :
    C(σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h, σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h) :=
  (ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).restrictPreimage
    (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)

@[simp]
theorem coe_coe_regStratumSliceToRegStratumIioSlice_apply {I J : Finset A} (h : I ⊆ J) {s t : S}
    (hst : s < t) (y : σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) :
    ((σ.regStratumSliceToRegStratumIioSlice h hst y : σ.regStratumIio J t) : 𝒜.regLocus J) =
      (y : σ.regStratumIic J s) :=
  (rfl)

/-- The footprint maps of the slices `C_IJ ∩ Y_J^s` and `C_IJ ∩ ∂Y_J^t` commute with the inclusion
`D → ∂Y_J^t ↓∩ C_IJ` of the first slice in the second and the inclusion `Y_I^s → ∂Y_I^t`, as a
square of `TopCat`: the inclusion followed by the footprint map to `∂Y_I^t` is the footprint map
`ψ : D → Y_I^s` followed by the inclusion `Y_I^s → ∂Y_I^t`. -/
theorem ofHom_regStratumSliceToRegStratumIioSlice_comp_regLocusSliceInterFootprint
    {I J : Finset A} (h : I ⊆ J) {s t : S} (hst : s < t) :
    ofHom (σ.regStratumSliceToRegStratumIioSlice h hst) ≫
        ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)) =
      ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)) ≫
        ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)) :=
  𝒜.comp_ofHom_regLocusSliceInterFootprint h _ _
    (ofHom_inclusion_comp_ofHom_subtypeVal (regStratumIic_subset_regStratumIio hst))
    (ofHom_inclusion_comp_ofHom_subtypeVal (regStratumIic_subset_regStratumIio hst))
    (ofHom_preimageValInclusionOfSubset_comp_subtypeVal (regStratumIic_subset_regStratumIio hst)
      (𝒜.regLocusSlice h))

/-- `ofHom_regStratumSliceToRegStratumIioSlice_comp_regLocusSliceInterFootprint` as an equality of
continuous maps: the footprint maps of the slices `C_IJ ∩ Y_J^s` and `C_IJ ∩ ∂Y_J^t` agree along the
inclusion of the first slice in the second and the inclusion `Y_I^s → ∂Y_I^t`. -/
theorem regLocusSliceInterFootprint_comp_regStratumSliceToRegStratumIioSlice {I J : Finset A}
    (h : I ⊆ J) {s t : S} (hst : s < t) :
    (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)).comp
        (σ.regStratumSliceToRegStratumIioSlice h hst) =
      (ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp
        (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)) := by
  have := congrArg Hom.hom
    (σ.ofHom_regStratumSliceToRegStratumIioSlice_comp_regLocusSliceInterFootprint h hst)
  rwa [← ofHom_comp, ← ofHom_comp, hom_ofHom, hom_ofHom] at this

/-- For `s < t` and a map `f` to `Y_J^s`, the preimage of the slice `C_IJ ∩ ∂Y_J^t` under `f`
followed by the inclusion `Y_J^s → ∂Y_J^t` is the preimage of the slice `C_IJ ∩ Y_J^s` under
`f`. -/
theorem preimage_inclusion_comp_regStratumIio_inter_regLocusSlice {I J : Finset A} (h : I ⊆ J)
    {s t : S} (hst : s < t) {Z : Type*} [TopologicalSpace Z] (f : C(Z, σ.regStratumIic J s)) :
    ⇑((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp f) ⁻¹'
        (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h) =
      ⇑f ⁻¹' (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) :=
  rfl

end Inclusion

section RestrictMap

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  (k : Type u) [CommRing k]

/-! The statement and proof of `sliceNormalOrientationIso_restrictMap` name the same dimensions
many times; these local notations abbreviate them. -/

/-- The dimension `dim s + ∑ α ∈ I, dim E_α` of the closed stratum `Y_I^s`. -/
local notation "𝔡 " s:max I:max => dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)
/-- The dimension `dim t + ∑ α ∈ I, dim E_α - 1` of the boundary `∂Y_I^t`. -/
local notation "𝔡' " t:max I:max => dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1

/-- Proves `finrank ℝ ℝ^(𝔡' t I).toNat = (𝔡 s I).toNat`: the dimensions of `∂Y_I^t` and `Y_I^s`
agree, by `hdim`. -/
local macro "finrank_tac" : tactic =>
  `(tactic| (simp only [finrank_ulift, finrank_euclideanSpace_fin]; congr 1; omega))

open IsManifoldBoundaryPair IsNormalCoordinate in
/-- **The slice comparisons of the closed strata commute with the restriction maps.** For
`I ⊆ J` and `s < t` with `dim t = dim s + 1`, write `D = C_IJ ∩ Y_J^s`, `D' = C_IJ ∩ ∂Y_J^t`,
`ι : D → D'` for the inclusion (`regStratumSliceToRegStratumIioSlice`), and `ψ : D → Y_I^s`,
`ψ' : D' → ∂Y_I^t` for the footprint maps, and `i : D → Y_J^s`, `r : Y_J^s → ∂Y_J^t` for the
inclusions. Two morphisms of sheaves of `k`-modules on `D`, from
`Hom(k ⊗ o(E_(J∖I)), i^* r^* o_(∂Y_J^t))` to `ψ^* o_(Y_I^s)`, agree:

* the twist of the inverse image of the restriction map
  `TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap` of `Y_J^s` from `∂Y_J^t`,
  followed by the slice comparison `regStratumSliceNormalOrientationIso` of `D`;
* the inverse image along `ι` of the slice comparison `regStratumIioSliceNormalOrientationIso`
  of `D'`, followed by the inverse image along `ψ` of the restriction map of `Y_I^s` from
  `∂Y_I^t`, with the identifications of inverse images along equal composites
  (`TopCat.Sheaf.pullbackCompIsoOfEq`) and of the twist moved past `ι^*`
  (`TopCat.Sheaf.pullbackSheafComposeIso`) that make the composites typecheck.

There is no sign. -/
theorem sliceNormalOrientationIso_restrictMap {I J : Finset A} (h : I ⊆ J) {s t : S}
    (hst : s < t) (hdim : dim t = dim s + 1) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).boundary.chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
    (sheafCompose _ (𝕆[k, E](I, J))).map ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
          ((σ.isManifoldBoundaryPair_regStratumIic J s).orientationSheafRestrictMap k
            (modelWithCornersHalfSpaceOrSelf.{u} (𝔡' t J).toNat)
            (regStratumIic_subset_regStratumIio hst)
            (isOpen_regStratumIic_diff_regStratumIio hst hdim) (by finrank_tac))) ≫
      (σ.regStratumSliceNormalOrientationIso k h s).hom =
    (sheafCompose _ (𝕆[k, E](I, J))).map ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
          ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
            (regStratumIic_subset_regStratumIio hst)))).map (eqToHom
            ((σ.isManifoldBoundaryPair_regStratumIic J t).boundary.orientationSheaf_def k).symm)) ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) rfl).hom.app _ ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (by ext; rfl)).inv.app _) ≫
      (Sheaf.pullbackSheafComposeIso (𝕆[k, E](I, J))
        (ofHom (σ.regStratumSliceToRegStratumIioSlice h hst))).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceToRegStratumIioSlice h hst))).map
        (σ.regStratumIioSliceNormalOrientationIso k h t).hom ≫
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
        (σ.ofHom_regStratumSliceToRegStratumIioSlice_comp_regLocusSliceInterFootprint h
          hst)).hom.app _ ≫
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) rfl).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIio hst)))).map
          (eqToHom ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf_def k)) ≫
        (σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheafRestrictMap k
          (modelWithCornersHalfSpaceOrSelf.{u} (𝔡' t I).toNat)
          (regStratumIic_subset_regStratumIio hst)
          (isOpen_regStratumIic_diff_regStratumIio hst hdim) (by finrank_tac)) := by
  have hM := σ.isManifoldBoundaryPair_regStratumIic
  have hsub (I : Finset A) := σ.regStratumIic_subset_regStratumIio (I := I) hst
  have hopen (I : Finset A) := σ.isOpen_regStratumIic_diff_regStratumIio (I := I) hst hdim
  have hd (I : Finset A) :
      Module.finrank ℝ (ULift.{u} (EuclideanSpace ℝ (Fin (𝔡' t I).toNat))) = (𝔡 s I).toNat := by
    finrank_tac
  have hfp := σ.regLocusSliceFootprint_mem_regStratumIic_iff h s
  have hfp' := σ.regLocusSliceFootprint_mem_regStratumIio_iff h t
  let := (hM J s).chartedSpace
  let := (hM I s).chartedSpace
  let := (hM J t).boundary.chartedSpace
  let := (hM I t).boundary.chartedSpace
  -- the shared lemma, for the inclusions `Y_J^s → ∂Y_J^t` and `Y_I^s → ∂Y_I^t`, whose restriction
  -- maps `orientationSheafRestrictMap` are on the manifold interiors the comparisons along the
  -- open embeddings `Y_J^s° → ∂Y_J^t` and `Y_I^s° → ∂Y_I^t`
  have key := IsNormalCoordinate.sliceOrientationSheafIso_comm_of_isLocalHomeomorph k
    ((hd J).trans Module.finrank_ulift_euclideanSpace_fin.symm)
    ((hd I).trans Module.finrank_ulift_euclideanSpace_fin.symm)
    (ContinuousMap.inclusion (hsub J))
    (isOpenEmbedding_inclusion_comp_subtypeVal (hM J s) (hsub J) (hopen J)).isLocalHomeomorph
    (ContinuousMap.inclusion (hsub I))
    (isOpenEmbedding_inclusion_comp_subtypeVal (hM I s) (hsub I) (hopen I)).isLocalHomeomorph
    ((hM J s).orientationSheafRestrictMap k (modelWithCornersHalfSpaceOrSelf.{u} (𝔡' t J).toNat)
      (hsub J) (hopen J) (hd J) ≫ eqToHom ((hM J s).orientationSheaf_def k))
    ((hM I s).orientationSheafRestrictMap k (modelWithCornersHalfSpaceOrSelf.{u} (𝔡' t I).toNat)
      (hsub I) (hopen I) (hd I) ≫ eqToHom ((hM I s).orientationSheaf_def k))
    ((hM J s).interiorChartedSpace (hd J)) ((hM I s).interiorChartedSpace (hd I))
    (pullback_map_orientationSheafRestrictMap_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph
      k _ (hM J s) (hsub J) (hopen J) (hd J))
    (pullback_map_orientationSheafRestrictMap_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph
      k _ (hM I s) (hsub I) (hopen I) (hd I))
    (σ.isNormalCoordinate_regStratumIioSlice h t) (σ.isNormalCoordinate_regStratumSlice h s)
    (𝒜.regLocusSliceInterFootprint h hfp') (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h hfp')
    (𝒜.regLocusSliceInterFootprint h hfp) (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h hfp)
    (fun x ↦ (DFunLike.congr_fun
      (σ.regLocusSliceInterFootprint_comp_regStratumSliceToRegStratumIioSlice h hst) x).symm)
  -- unfold the slice comparisons, and follow both sides by the identification
  -- `orientationSheaf_def` of `Y_I^s`, which ends `θ'` in the shared lemma; on the left it cancels
  -- the inverse that ends the slice comparison of `D`
  rw [regStratumSliceNormalOrientationIso_hom, regStratumIioSliceNormalOrientationIso_hom,
    ← cancel_mono ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
      hfp))).map (eqToHom ((hM I s).orientationSheaf_def k)))]
  simp only [Functor.map_comp, Category.assoc] at key ⊢
  conv_lhs => rw [← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id,
    Category.comp_id]
  -- on the right, move the inverse of the identification `orientationSheaf_def` of `∂Y_J^t` past
  -- the identifications of inverse images and the twist, where it meets that identification at the
  -- start of the slice comparison of `D'`, and cancels
  rw [Sheaf.map_pullbackCompIsoOfEq_hom_naturality_assoc (A := ModuleCat.{u} k)
      (sheafCompose _ (𝕆[k, E](I, J))),
    Sheaf.map_pullbackCompIsoOfEq_inv_naturality_assoc (A := ModuleCat.{u} k)
      (sheafCompose _ (𝕆[k, E](I, J))),
    ← Sheaf.pullbackSheafComposeIso_inv_naturality_assoc]
  conv_rhs => rw [← Functor.map_comp_assoc (Sheaf.pullback (ModuleCat.{u} k)
    (ofHom (σ.regStratumSliceToRegStratumIioSlice h hst))), ← Functor.map_comp,
    ← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
  -- on the right, the same for the identification `orientationSheaf_def` of `∂Y_I^t` at the end of
  -- the slice comparison of `D'` and its inverse before the restriction map of `Y_I^s`
  rw [Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc,
    Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc]
  conv_rhs => rw [← Functor.map_comp_assoc (Sheaf.pullback (ModuleCat.{u} k)
    (ofHom (𝒜.regLocusSliceInterFootprint h hfp))), ← Functor.map_comp, eqToHom_trans,
    eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
  -- what is left is `key`: its preimage of `D'` under `Y_J^s → ∂Y_J^t` is `D` and its
  -- restriction of that inclusion is `ι`, both by definition
  -- (`preimage_inclusion_comp_regStratumIio_inter_regLocusSlice` is `rfl`, and
  -- `regStratumSliceToRegStratumIioSlice` is an `abbrev`)
  exact key

end RestrictMap

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
