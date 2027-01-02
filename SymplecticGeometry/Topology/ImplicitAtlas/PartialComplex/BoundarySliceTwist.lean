/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.ConeSliceBoundary
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.ConeSliceTwist
import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.BoundarySliceShift
import SymplecticGeometry.LinearAlgebra.Dimension.Constructions
import TauCeti.Topology.Homeomorph.IsEmbedding
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.LineTwist

/-!
# The slice isomorphism of the boundary slice, read in the boundary atlas

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on a Hausdorff space `X`,
`k` a commutative ring and `I ⊆ J ⊆ B` finite sets of indices. Write `F = E_(B ∖ I)`,
`Y_IJ = regLocusSlice hIJ`, `∂Y_IJ ⊆ Y_IJ` for the range of the inclusion
`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceBoundaryAtlasInclusion` of the slice `Y'_IJ` of
the boundary atlas, `N ⊆ F × Y_IJ` for the boundary slice `deformationSliceBoundary` and
`o_S = k ⊗ o(E_S)`. Take natural numbers `q + 1 = d + dim E_I` and `n + 1 = d + dim E_B`, so that
`q` and `n` are the corresponding numbers for the boundary atlas, of virtual dimension `d - 1`.

For a compact set `K ⊆ X` there are two ways to go from
`H_n(N, N ∖ deformationSlice⁻¹ Z_K; o_B^∨)`
to `H_q(Y'_IJ, Y'_IJ ∖ L'; k) ⊗ o_I^∨`, where `L'` is the support of the boundary atlas at
`K ∩ ∂X`:

* the slice isomorphism of the boundary slice,
  `TauCeti.ImplicitAtlasWithBoundary.deformationSliceBoundaryLocalHomologyIso`, with values in
  `H_q(∂Y_IJ, ∂Y_IJ ∖ L_K; k) ⊗ o_I^∨`, followed by the map of local homology induced by the
  inverse of the homeomorphism `Y'_IJ ≃ₜ ∂Y_IJ` (the map that
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceRelativeConeHomologyδ` uses);
* the map of local homology induced by the inverse of the homeomorphism
  `TauCeti.ImplicitAtlasWithBoundary.deformationSliceBoundaryHomeomorph : F × Y'_IJ ≃ₜ N`,
  followed by the slice isomorphism
  `TauCeti.ImplicitAtlasWithBoundary.deformationSliceLocalHomologyIso`
  of the boundary atlas.

`deformationSliceBoundaryLocalHomologyIso_hom_app_comp_localHomologyMap`
shows that they agree. Both are the cross product with the orientation line of `F` and the same
Koszul-signed splitting of `o_B`, so this is the naturality of
`SymplecticGeometry.orientationLineCrossTensorIso` in the space
(`SymplecticGeometry.orientationLineCrossTensorIso_hom_app_naturality`, for the identity of `F`
and the inverse of `Y'_IJ ≃ₜ ∂Y_IJ`), together with the fact that the inverse of
`deformationSliceBoundaryHomeomorph` is the identity of `F` times that inverse, after the map
`F × ∂Y_IJ → univ ×ˢ ∂Y_IJ = N`. No sign enters.

`preimage_deformationSliceBoundaryHomeomorph_symm_deformationSliceSupportHom`
is the equality of supports that the second map needs.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.B (naturality of the relative cross
  product).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.3 (the
  local computation of the partial virtual complexes).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Set Module TopologicalSpace Topology
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core SymplecticGeometry

variable {A : Type w} [DecidableEq A] {Γ : A → Type w} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- **The supports on the boundary slice, through the inverse of its homeomorphism.** The
preimage under the inverse of `deformationSliceBoundaryHomeomorph : F × Y'_IJ ≃ₜ N` of the
support of the boundary atlas at `K ∩ ∂X` is the support `deformationSlice⁻¹ Z_K` of `K` on the
boundary slice `N`. -/
theorem preimage_deformationSliceBoundaryHomeomorph_symm_deformationSliceSupportHom
    {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) (K : Compacts (TopCat.of X)) :
    (𝒜.deformationSliceBoundaryHomeomorph hIJ hJB).symm ⁻¹'
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSliceSupportHom hIJ hJB
          (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K) =
      relativeConeSupportOf (𝒜.deformationSliceBoundary hIJ hJB)
        (𝒜.deformationSliceSupportHom hIJ hJB) K := by
  ext y
  rw [mem_preimage, ← not_iff_not, ← mem_compl_iff, ← mem_compl_iff,
    mem_compl_deformationSliceSupportHom_boundaryAtlas_iff, Homeomorph.apply_symm_apply]

variable (k : Type w) [CommRing k]

/-- The component of the slice isomorphism `orientationLineCrossTensorIso` for `∂Y_IJ`, followed by
the map induced by `ι⁻¹ : ∂Y_IJ → Y'_IJ`, is the map induced by the identity of `F` times `ι⁻¹`,
followed by the component of `orientationLineCrossTensorIso` for the slice of the boundary atlas
at `K ∩ ∂X`. A step of `deformationSliceBoundaryLocalHomologyIso_hom_app_comp_localHomologyMap`. -/
private theorem orientationLineCrossTensorIso_hom_app_comp_localHomologyMap_boundaryAtlas
    [T2Space X] {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) (q : ℕ)
    (K : Compacts (TopCat.of X)) :
    (orientationLineCrossTensorIso k ((α : ↥(B \ I)) → E α)
        (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ)) q
        (relativeConeSupportOf (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (𝒜.deformationSliceZeroSupportHom hIJ hJB))
        (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
        (fun K ↦ isClosed_relativeConeSupportOf
          (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB K))).hom.app (op K) ≫
      (localHomologyMap (𝟙_ (ModuleCat.{w} k))
          (𝒜.isEmbedding_regLocusSliceBoundaryAtlasInclusion hIJ).toHomeomorph.symm.toContinuousMap
          (𝒜.preimage_regLocusSliceBoundaryAtlasInclusion_toHomeomorph_symm_subset hIJ hJB K) q ▷
        ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) =
      localHomologyMap
          (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α))))
          ((ContinuousMap.ofClass (ContinuousLinearEquiv.refl ℝ ((α : ↥(B \ I)) → E α) :
            ((α : ↥(B \ I)) → E α) →L[ℝ] ((α : ↥(B \ I)) → E α))).prodMap
            (𝒜.isEmbedding_regLocusSliceBoundaryAtlasInclusion
              hIJ).toHomeomorph.symm.toContinuousMap)
          (Set.preimage_prodMap_prod_subset
            ((ContinuousLinearEquiv.refl ℝ _).toHomeomorph.preimage_singleton_subset_of_apply_eq
              (map_zero (ContinuousLinearEquiv.refl ℝ ((α : ↥(B \ I)) → E α))))
            (𝒜.preimage_regLocusSliceBoundaryAtlasInclusion_toHomeomorph_symm_subset hIJ hJB K))
          (finrank ℝ ((α : ↥(B \ I)) → E α) + q) ≫
        (orientationLineCrossTensorIso k ((α : ↥(B \ I)) → E α)
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice hIJ) q
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSliceZeroSupportHom hIJ hJB)
          (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isClosed_deformationSliceZeroSupportHom
            hIJ hJB)).hom.app
          (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K)) := by
  let e := Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB)
  -- The splitting commutes with the identity of the coefficients and of `o_F`.
  have he : ∀ H : ModuleCat.{w} k, H ◁ 𝟙 _ ≫ e.hom.app H =
      e.hom.app H ≫ ((pre (ModuleCat.ofHom ((ContinuousLinearEquiv.refl ℝ
        ((α : ↥(B \ I)) → E α)).toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _
          _).symm.toLinearMap)).app H ⊗ₘ 𝟙 _) := by
    intro H
    have hL : (ContinuousLinearEquiv.refl ℝ ((α : ↥(B \ I)) → E α)).toLinearEquiv =
      LinearEquiv.refl ℝ _ := rfl
    rw [hL, LinearEquiv.ofHom_baseChange_orientationModuleEquiv_refl_symm, pre_id,
      NatTrans.id_app, id_tensorHom_id]
    simp
  -- The naturality of the cross product for the identity of `F` and `ι⁻¹`, along the supports of
  -- the boundary atlas composed with `K ↦ K ∩ ∂X`.
  have h := orientationLineCrossTensorIso_hom_app_naturality k ((α : ↥(B \ I)) → E α)
    (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ)) q
    (relativeConeSupportOf (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
      (𝒜.deformationSliceZeroSupportHom hIJ hJB))
    ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSliceZeroSupportHom hIJ hJB).comp
      (Compacts.properPreimageOrderHom 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal)) e e
    (fun K ↦ isClosed_relativeConeSupportOf (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB K))
    (fun K ↦ 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isClosed_deformationSliceZeroSupportHom
      hIJ hJB _)
    (ContinuousLinearEquiv.refl ℝ _)
    (𝒜.isEmbedding_regLocusSliceBoundaryAtlasInclusion hIJ).toHomeomorph.symm.toContinuousMap
    (𝒜.preimage_regLocusSliceBoundaryAtlasInclusion_toHomeomorph_symm_subset hIJ hJB) (𝟙 _)
    (𝟙 _) he K
  rw [TopPair.singularHomologyCoefficientMap_id] at h
  -- The supports are written once through the composite support map and once at `K ∩ ∂X`, so
  -- the steps are combined by `Eq.trans` rather than by `rw`.
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg (_ ≫ ·) (tensorHom_id _ _).symm
  · exact congrArg (_ ≫ ·) ((Category.id_comp _).trans
      (orientationLineCrossTensorIso_comp_hom_app ..))

/-- The identification of the local homology of `N` along `deformationSlice⁻¹ Z_K` with that of
`univ ×ˢ ∂Y_IJ` along `{0} × L_K`, followed by the inverse of the map induced by
`F × ∂Y_IJ → univ ×ˢ ∂Y_IJ` and by the map induced by the identity of `F` times `ι⁻¹`, is the map
induced by the inverse of `deformationSliceBoundaryHomeomorph` followed by the restriction of
the boundary atlas from its support at `K ∩ ∂X` to `{0} × L'`, stated with the equalities of
sets generalized so that they can be substituted. A step of
`deformationSliceBoundaryLocalHomologyIso_hom_app_comp_localHomologyMap`. -/
private theorem eqToHom_comp_localHomologyMap_comp_localHomologyRestriction_boundaryAtlas
    {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) (q : ℕ) (K : Compacts (TopCat.of X))
    (N' : Set (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ))
    (hN : univ ×ˢ range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ) = N')
    (S' : Compacts (TopCat.of X) →o Set (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ))
    (hS : prodSupportOf {(0 : (α : ↥(B \ I)) → E α)}
      (𝒜.deformationSliceZeroSupportHom hIJ hJB) = S')
    (hobj : ((relativeConeSupportOf N' S').monotone.functor.op ⋙
        localHomologyFunctor ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _)) N'
          (finrank ℝ ((α : ↥(B \ I)) → E α) + q)).obj (op K) =
      ((relativeConeSupportOf (univ ×ˢ range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
        (prodSupportOf {(0 : (α : ↥(B \ I)) → E α)}
          (𝒜.deformationSliceZeroSupportHom hIJ hJB))).monotone.functor.op ⋙
        localHomologyFunctor
          ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
          (univ ×ˢ range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ) :
            Set (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ))
          (finrank ℝ ((α : ↥(B \ I)) → E α) + q)).obj (op K))
    (j : C(N', ((α : ↥(B \ I)) → E α) ×
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice hIJ))
    (hj : j ⁻¹' 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSliceSupportHom hIJ hJB
        (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K) ⊆
      relativeConeSupportOf N' S' K)
    (hjc : j.comp ((Homeomorph.setCongr hN).toContinuousMap.comp
        (prodSubtypeToSubtypeProd (X := (α : ↥(B \ I)) → E α)
          (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ)))) =
      (ContinuousMap.ofClass (ContinuousLinearEquiv.refl ℝ ((α : ↥(B \ I)) → E α) :
        ((α : ↥(B \ I)) → E α) →L[ℝ] ((α : ↥(B \ I)) → E α))).prodMap
          (𝒜.isEmbedding_regLocusSliceBoundaryAtlasInclusion
            hIJ).toHomeomorph.symm.toContinuousMap) :
    eqToHom hobj.symm ≫
        localHomologyMap ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _)) j hj
          (finrank ℝ ((α : ↥(B \ I)) → E α) + q) ≫
        localHomologyRestriction ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
          (singleton_zero_prod_deformationSliceZeroSupportHom
            𝒜.boundaryAtlas.toImplicitAtlasWithBoundary hIJ hJB _).subset
          (finrank ℝ ((α : ↥(B \ I)) → E α) + q) =
      (localHomologyProdSubtypeToSubtypeProdIso
        (X := (α : ↥(B \ I)) → E α) (T := {(0 : (α : ↥(B \ I)) → E α)})
        (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
        (𝒜.deformationSliceZeroSupportHom hIJ hJB)
        ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _)) K
        (finrank ℝ ((α : ↥(B \ I)) → E α) + q)).inv ≫
      localHomologyMap
        ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
        ((ContinuousMap.ofClass (ContinuousLinearEquiv.refl ℝ ((α : ↥(B \ I)) → E α) :
          ((α : ↥(B \ I)) → E α) →L[ℝ] ((α : ↥(B \ I)) → E α))).prodMap
          (𝒜.isEmbedding_regLocusSliceBoundaryAtlasInclusion hIJ).toHomeomorph.symm.toContinuousMap)
        (Set.preimage_prodMap_prod_subset
          ((ContinuousLinearEquiv.refl ℝ _).toHomeomorph.preimage_singleton_subset_of_apply_eq
            (map_zero (ContinuousLinearEquiv.refl ℝ ((α : ↥(B \ I)) → E α))))
          (𝒜.preimage_regLocusSliceBoundaryAtlasInclusion_toHomeomorph_symm_subset hIJ hJB K))
        (finrank ℝ ((α : ↥(B \ I)) → E α) + q) := by
  subst hN hS
  rw [eqToHom_refl, Category.id_comp]
  refine (Iso.eq_inv_comp _).2 ?_
  refine Eq.trans (congrArg (_ ≫ _ ≫ ·) (localHomologyMap_id _
    (S := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSliceSupportHom hIJ hJB _)
    (T := {(0 : (α : ↥(B \ I)) → E α)} ×ˢ
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSliceZeroSupportHom hIJ hJB _)
    (singleton_zero_prod_deformationSliceZeroSupportHom
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary hIJ hJB _).subset _).symm) ?_
  rw [localHomologyProdSubtypeToSubtypeProdIso_hom]
  refine ((congrArg (_ ≫ ·) (localHomologyMap_comp _ _ _ _ _ _)).trans
    (localHomologyMap_comp _ _ _ _ _ _)).trans ?_
  exact localHomologyMap_congr _ (Eq.trans (ContinuousMap.ext fun _ ↦ rfl) hjc) _ _

/-- **The slice isomorphism of the boundary slice agrees with that of the boundary atlas.** Let
`F = E_(B ∖ I)`, `N ⊆ F × Y_IJ` the boundary slice, `Y'_IJ` the slice of the boundary atlas and
`ι : Y'_IJ ≃ₜ ∂Y_IJ` the homeomorphism onto the boundary of `Y_IJ` given by
`regLocusSliceBoundaryAtlasInclusion`, and take natural numbers `q + 1 = d + dim E_I` and
`n + 1 = d + dim E_B`. At a compact set `K ⊆ X`, the component of
`deformationSliceBoundaryLocalHomologyIso`, followed by the map of local homology induced by
`ι⁻¹`, tensored with `o_I^∨`, is the map of local homology induced by the inverse of
`deformationSliceBoundaryHomeomorph : F × Y'_IJ ≃ₜ N`, followed by the component of the boundary
atlas's `deformationSliceLocalHomologyIso` at `K ∩ ∂X`. -/
theorem deformationSliceBoundaryLocalHomologyIso_hom_app_comp_localHomologyMap [T2Space X]
    {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) {q n : ℕ}
    (ha : ((q + 1 : ℕ) : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : ((n + 1 : ℕ) : ℤ) = d + finrank ℝ ((α : B) → E α)) (K : Compacts (TopCat.of X)) :
    (𝒜.deformationSliceBoundaryLocalHomologyIso k hIJ hJB ha hn).hom.app (op K) ≫
        (localHomologyMap (𝟙_ (ModuleCat.{w} k))
          (𝒜.isEmbedding_regLocusSliceBoundaryAtlasInclusion hIJ).toHomeomorph.symm.toContinuousMap
          (𝒜.preimage_regLocusSliceBoundaryAtlasInclusion_toHomeomorph_symm_subset hIJ hJB K) q ▷
          ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) =
      localHomologyMap ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
          (𝒜.deformationSliceBoundaryHomeomorph hIJ hJB).symm.toContinuousMap
          (𝒜.preimage_deformationSliceBoundaryHomeomorph_symm_deformationSliceSupportHom hIJ hJB
            K).subset n ≫
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSliceLocalHomologyIso k hIJ hJB
          (a := q) (n := n) (by push_cast at ha; omega) (by push_cast at hn; omega)).hom.app
          (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K)) := by
  obtain rfl : n = finrank ℝ ((α : ↥(B \ I)) → E α) + q := by
    have := finrank_pi_sdiff_add_eq_of_intCast_eq (hIJ.trans hJB) ha hn
    omega
  -- The inverse of `deformationSliceBoundaryHomeomorph`, after `F × ∂Y_IJ → univ ×ˢ ∂Y_IJ = N`,
  -- is the identity of `F` times `ι⁻¹`.
  have hjc : (𝒜.deformationSliceBoundaryHomeomorph hIJ hJB).symm.toContinuousMap.comp
      ((Homeomorph.setCongr (𝒜.univ_prod_range_regLocusSliceBoundaryAtlasInclusion hIJ
        hJB)).toContinuousMap.comp (prodSubtypeToSubtypeProd (X := (α : ↥(B \ I)) → E α)
          (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ)))) =
      (ContinuousMap.ofClass (ContinuousLinearEquiv.refl ℝ ((α : ↥(B \ I)) → E α) :
        ((α : ↥(B \ I)) → E α) →L[ℝ] ((α : ↥(B \ I)) → E α))).prodMap
        (𝒜.isEmbedding_regLocusSliceBoundaryAtlasInclusion
          hIJ).toHomeomorph.symm.toContinuousMap := by
    ext1 x
    rw [ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap, Homeomorph.symm_apply_eq]
    refine Subtype.ext ?_
    rw [coe_deformationSliceBoundaryHomeomorph_apply]
    simp [(𝒜.isEmbedding_regLocusSliceBoundaryAtlasInclusion hIJ).apply_toHomeomorph_symm]
  -- The first component is an `eqToHom` along `N = univ ×ˢ ∂Y_IJ` and
  -- `deformationSlice⁻¹ Z_K = {0} × L_K`.
  have hdag := 𝒜.eqToHom_comp_localHomologyMap_comp_localHomologyRestriction_boundaryAtlas k
    hIJ hJB q K _ (𝒜.univ_prod_range_regLocusSliceBoundaryAtlasInclusion hIJ hJB) _
    (prodSupportOf_deformationSliceZeroSupportHom ..)
    (Functor.congr_obj (𝒜.deformationSliceBoundary_localHomologyFunctor_eq k hIJ hJB ha hn) (op K))
    _ (𝒜.preimage_deformationSliceBoundaryHomeomorph_symm_deformationSliceSupportHom hIJ hJB
      K).subset hjc
  rw [deformationSliceBoundaryLocalHomologyIso_hom_app, deformationSliceLocalHomologyIso_hom_app]
  -- The objects between the maps are written in several ways, so the steps are combined by
  -- `Eq.trans` rather than by `rw`.
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·)
      (𝒜.orientationLineCrossTensorIso_hom_app_comp_localHomologyMap_boundaryAtlas k hIJ hJB
        q K)))).trans ?_)
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg (fun t ↦ _ ≫ t ≫ _) hdag.symm).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((eqToHom_trans_assoc _ _ _).trans ?_)
  refine (congrArg (· ≫ _) (eqToHom_refl _ _)).trans ((Category.id_comp _).trans ?_)
  exact Category.assoc _ _ _

end TauCeti.ImplicitAtlasWithBoundary

end
