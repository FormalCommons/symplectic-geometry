/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Local
public import TauCeti.Topology.ImplicitAtlas.Boundary.Shift
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Iso
import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Reindex

/-!
# The boundary slice complex as the pushforward of the boundary atlas's slice complex

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on `(X, ∂X)` and
`I ⊆ J ⊆ B` finite sets of indices, `m_B = dim E_B`. The absolute partial slice complex of
`PartialComplex/Local.lean` is a mapping cone whose boundary term is the boundary slice complex
`boundaryPartialSliceComplex` shifted by `1`: on a compact set `K ⊆ X`, the invariant chains of
the pair `(N, N ∖ {0} × L_K)` on the boundary slice `N ⊆ E_(B ∖ I) × Y_IJ`, in cochain degrees
`d + m_B - •`, shifted by one. This file identifies it with the pushforward along `∂X ⊆ X` of the
partial slice complex of the boundary atlas `𝒜.boundaryAtlas`, of virtual dimension `d - 1`, in
the same way as Tau Ceti's `boundaryPartialVirtualComplexShiftIso` identifies the pushforward of
the boundary atlas's partial virtual complex with the shift of the physical boundary chains.

* `deformationSliceBoundaryPairIso`: the isomorphism of K-presheaves of pairs with actions of
  `Γ_B`, from the pairs on the slice of the boundary atlas over `K ∩ ∂X` to the pairs
  `(N, N ∖ {0} × L_K)`. It is the isomorphism of pairs along supports
  `TauCeti.ImplicitAtlas.supportPairPresheafIso` induced by the equivariant homeomorphism
  `deformationSliceBoundaryHomeomorph` of `E_(B ∖ I)` times the slice of the boundary atlas onto
  `N` (`deformationSliceBoundaryHomeomorph_smul`), which matches the supports
  (`mem_compl_deformationSliceSupportHom_boundaryAtlas_iff`, from
  `preimage_deformationSliceBoundaryHomeomorph_deformationSupport`).
* `preimage_deformationSliceBoundaryHomeomorph_symm_deformationSliceSupportHom`: the same
  matching of supports as an equality of sets: the inverse of `deformationSliceBoundaryHomeomorph`
  pulls the support of `K ∩ ∂X` on the slice of the boundary atlas back to the support
  `{0} × L_K` on `N`.
* `boundaryPartialSliceComplexShiftIso`: the isomorphism of K-presheaves of cochain complexes on
  `X` from the shift by `1` of the boundary slice complex to the pushforward of the boundary
  atlas's `partialVirtualSliceComplex`. It is the map of invariant chains induced by the inverse
  of `deformationSliceBoundaryPairIso`, after undoing Tau Ceti's signed reindexing
  `boundaryInvariantChainsShiftIso`.
* `boundaryPartialSliceComplexShiftIso_hom_app_f` and
  `boundaryPartialSliceComplexShiftIso_inv_app_f`: in cochain degree `q` the components of the
  isomorphism and of its inverse are `(-1)^(q + 1)` times the maps of invariant chains of the
  same dimension induced by the inverse of the isomorphism of pairs and by the isomorphism of
  pairs. The sign is that of the reindexing
  (`invariantChainsFunctorReindexIso_inv_app_comp_invariantChainsFunctor_map_f`,
  `invariantChainsFunctor_map_comp_invariantChainsFunctorReindexIso_hom_app_f`).
  On `H⁰` the sign is `-1`:
  `homologyMap_boundaryInvariantChainsShiftIso_inv_app_comp_extendHomologyIso_hom` reads Tau
  Ceti's `homologyMap_invariantChainsFunctorReindexIso_hom_app_comp_shiftIso_hom_app` for the
  reindexing by `-1` in degree `0`.
* `singularChainComplexMap_deformationSliceBoundaryPairIso_inv_app_app`: on relative chains, the
  inverse of `deformationSliceBoundaryPairIso` induces the map of local chains `localChainMap`
  along the inverse of `deformationSliceBoundaryHomeomorph`.
* `boundaryPartialSliceComplexShiftIso_hom_comp_pushforward_map`: the isomorphism followed by the
  pushforward of the slice map `partialVirtualSliceComplexHom` of the boundary atlas and of the
  identification `TauCeti.ImplicitAtlas.Core.partialVirtualComplexIso` of the partial virtual
  complexes of `𝒜.boundaryAtlas.toImplicitAtlasWithBoundary` and of `𝒜.boundaryAtlas` (along
  `TauCeti.ImplicitAtlas.Core.Iso.ofEq`) is the shift of `boundaryPartialSliceComplexHom` followed
  by the inverse of Tau Ceti's `boundaryPartialVirtualComplexShiftIso`. On pairs this is
  `deformationSliceBoundaryPairIso_inv_app_comp_deformationSlicePairHom_app_comp`, which reads
  `restrictMapsTo_deformationSlice_comp_deformationSliceBoundaryHomeomorph` pointwise; the signed
  reindexings of both sides cancel by naturality.
* `quasiIso_boundaryPartialSliceComplexShiftIso_hom_app_comp`: on a Hausdorff `X`, when the orders
  of the isotropy groups are units of `k`, the isomorphism followed by the pushforward of the
  boundary atlas's slice map is a quasi-isomorphism at every compact set, by
  `quasiIso_partialVirtualSliceComplexHom_app` for the boundary atlas.
* `absolutePartialVirtualSliceComplexHom_comp_toBoundary_eq_comp_pushforward_map`: the
  slice map of the absolute partial complexes followed by Tau Ceti's projection
  `absolutePartialVirtualComplexToBoundary` is the projection of the slice cone onto its boundary
  term followed by the isomorphism above and the pushforward of the boundary atlas's slice map
  and of `TauCeti.ImplicitAtlas.Core.partialVirtualComplexIso`.
  It combines the square of `PartialComplex/Local.lean` with the one above, so that the boundary
  projection can be computed on the slices of the boundary atlas.

The construction follows that of Tau Ceti's
`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualComplexShiftIso` and
`TauCeti.ImplicitAtlasWithBoundary.boundaryPairIso`, with the slice in place of the deformation
space.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.2.5
  (the boundary partial complexes) and Section 4.3 (their local computation).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Module Set

universe u

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core
open SymplecticGeometry (relativeConeSupportOf relativeConeSupportOf_apply)

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-! ### The pairs on the boundary slice and on the slice of the boundary atlas -/

/-- The homeomorphism `deformationSliceBoundaryHomeomorph` carries the complement of the support
of `K ∩ ∂X` on the slice of the boundary atlas onto the complement of the support `{0} × L_K` on
the boundary slice. -/
theorem mem_compl_deformationSliceSupportHom_boundaryAtlas_iff {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : Compacts (TopCat.of X))
    (q : ((α : ↥(B \ I)) → E α) × 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice hIJ) :
    q ∈ (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSliceSupportHom hIJ hJB
        (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K))ᶜ ↔
      𝒜.deformationSliceBoundaryHomeomorph hIJ hJB q ∈
        (relativeConeSupportOf (𝒜.deformationSliceBoundary hIJ hJB)
          (𝒜.deformationSliceSupportHom hIJ hJB) K)ᶜ := by
  rw [mem_compl_iff, mem_compl_iff, not_iff_not, deformationSliceSupportHom_apply,
    deformationSupport_toImplicitAtlasWithBoundary, ← preimage_comp, ← coe_deformationSlice,
    relativeConeSupportOf_apply, deformationSliceSupportHom_apply, Compacts.coe_properPreimage]
  exact Iff.of_eq (congrArg (q ∈ ·)
    (preimage_deformationSliceBoundaryHomeomorph_deformationSupport hIJ hJB K).symm)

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

variable {𝒜}

variable (𝒜) in
/-- **The pairs on the boundary slice are the pushforward of the pairs on the slice of the
boundary atlas**: the isomorphism of K-presheaves on `X` of pairs with actions of `Γ_B`, from the
pairs on the slice of `𝒜.boundaryAtlas` over the compact sets `K ∩ ∂X` to the pairs
`(N, N ∖ {0} × L_K)` on the boundary slice, induced by the equivariant homeomorphism
`deformationSliceBoundaryHomeomorph` (`TauCeti.ImplicitAtlas.supportPairPresheafIso`). -/
def deformationSliceBoundaryPairIso {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    (Compacts.properPreimage_mono 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal).functor.op ⋙
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSlicePairPresheaf hIJ hJB ≅
      𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB :=
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSliceMulAction hIJ hJB
  haveI :=
    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.continuousConstSMul_deformationSliceMulAction
      hIJ hJB
  letI := 𝒜.deformationSliceMulAction hIJ hJB
  letI := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
  haveI := 𝒜.continuousConstSMul_deformationSliceBoundaryMulAction hIJ hJB
  -- The source is the K-presheaf of pairs along the supports of the boundary atlas's slice read
  -- along `K ↦ K ∩ ∂X`, by definition of the composite.
  supportPairPresheafIso
    (Z := (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSliceSupportHom hIJ hJB).comp
      (Compacts.properPreimageOrderHom 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal))
    (hZ := fun g _ ↦
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.mapsTo_smul_compl_deformationSliceSupportHom
        hIJ hJB g _)
    (𝒜.deformationSliceBoundaryHomeomorph hIJ hJB) deformationSliceBoundaryHomeomorph_smul
    fun K ↦ 𝒜.mem_compl_deformationSliceSupportHom_boundaryAtlas_iff hIJ hJB K

/-- The isomorphism of pairs on the boundary slice is the isomorphism of pairs along supports
induced by `deformationSliceBoundaryHomeomorph`. -/
theorem deformationSliceBoundaryPairIso_def {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.deformationSliceBoundaryPairIso hIJ hJB =
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSliceMulAction hIJ hJB
      haveI :=
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.continuousConstSMul_deformationSliceMulAction
          hIJ hJB
      letI := 𝒜.deformationSliceMulAction hIJ hJB
      letI := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
      haveI := 𝒜.continuousConstSMul_deformationSliceBoundaryMulAction hIJ hJB
      supportPairPresheafIso
        (Z := (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSliceSupportHom hIJ
          hJB).comp
            (Compacts.properPreimageOrderHom 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal))
        (hZ := fun g _ ↦
          𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.mapsTo_smul_compl_deformationSliceSupportHom
            hIJ hJB g _)
        (𝒜.deformationSliceBoundaryHomeomorph hIJ hJB) deformationSliceBoundaryHomeomorph_smul
        fun K ↦ 𝒜.mem_compl_deformationSliceSupportHom_boundaryAtlas_iff hIJ hJB K :=
  (rfl)

/-- The inverse of the isomorphism of pairs on the boundary slice is the inverse of the
homeomorphism `deformationSliceBoundaryHomeomorph`. -/
theorem deformationSliceBoundaryPairIso_inv_app_app_fst_apply {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : B) → Γ α))
    (q : 𝒜.deformationSliceBoundary hIJ hJB) :
    -- Stated in the type of the right side: the ambient space of the target pair is that type
    -- only by definition.
    Eq (α := ((α : ↥(B \ I)) → E α) ×
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice hIJ)
      (TopPair.Hom.fst (((𝒜.deformationSliceBoundaryPairIso hIJ hJB).inv.app K).app Y) q)
      ((𝒜.deformationSliceBoundaryHomeomorph hIJ hJB).symm q) := by
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSliceMulAction hIJ hJB
  have :=
    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.continuousConstSMul_deformationSliceMulAction
      hIJ hJB
  let := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
  have := 𝒜.continuousConstSMul_deformationSliceBoundaryMulAction hIJ hJB
  rw [deformationSliceBoundaryPairIso_def]
  -- The supports of the source are those of the boundary atlas read along `K ↦ K ∩ ∂X` only by
  -- definition of the composite, so `rw` cannot match `supportPairPresheafIso_inv`.
  erw [supportPairPresheafIso_inv]
  exact supportPairPresheafHom_app_app_fst_apply ..

/-- The chain map of relative chains with coefficients `o_B^∨` induced by the inverse of the
isomorphism of pairs `deformationSliceBoundaryPairIso` is the map of local chains
`localChainMap` induced by the inverse of `deformationSliceBoundaryHomeomorph`. -/
theorem singularChainComplexMap_deformationSliceBoundaryPairIso_inv_app_app {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) (k : Type u) [CommRing k] (K : (Compacts (TopCat.of X))ᵒᵖ) :
    TopPair.singularChainComplexMap
        (((𝒜.deformationSliceBoundaryPairIso hIJ hJB).inv.app K).app (SingleObj.star _))
        ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _)) =
      localChainMap ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
          (𝒜.deformationSliceBoundaryHomeomorph hIJ hJB).symm.toContinuousMap
          (𝒜.preimage_deformationSliceBoundaryHomeomorph_symm_deformationSliceSupportHom hIJ hJB
            K.unop).subset := by
  refine Eq.trans ?_ (localChainMap_def _ _ _).symm
  refine congrArg (TopPair.singularChainComplexMap · _) ?_
  refine TopPair.hom_ext_of_fst _ (ConcreteCategory.ext_apply fun q ↦ ?_)
  refine (𝒜.deformationSliceBoundaryPairIso_inv_app_app_fst_apply hIJ hJB K _ q).trans ?_
  -- The point `q` has the type of the pair at `K` of `deformationSliceBoundaryPairPresheaf`,
  -- which is the first space of the pair of `TopPair.ofSubsetMap` only by definition, so `rw`
  -- cannot match `TopPair.ofSubsetMap_fst_apply`; the two sides then agree by definition of
  -- the restriction of the inverse homeomorphism.
  erw [TopPair.ofSubsetMap_fst_apply]
  rfl

/-- **The slice on the boundary slice, read on the boundary atlas.** Going back from the pairs on
the boundary slice to the pairs on the slice of the boundary atlas over `K ∩ ∂X`, then along the
slice of the boundary atlas and the identification of the deformation pairs of
`𝒜.boundaryAtlas.toImplicitAtlasWithBoundary` and of `𝒜.boundaryAtlas`, is the slice on the
boundary slice followed by the inverse of Tau Ceti's comparison of pairs `boundaryPairIso`. -/
theorem deformationSliceBoundaryPairIso_inv_app_comp_deformationSlicePairHom_app_comp
    {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.deformationSliceBoundaryPairIso hIJ hJB).inv.app K ≫
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSlicePairHom hIJ hJB).app
          (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)) ≫
        ((ImplicitAtlas.Core.Shrinking.ofIso
          (ImplicitAtlas.Core.Iso.ofEq 𝒜.boundaryAtlas.toCore_toImplicitAtlasWithBoundary)
          (ImplicitAtlas.Core.Iso.ofEq_groupEquiv _)
          (ImplicitAtlas.Core.Iso.ofEq_obstructionEquiv _)).deformationPairHom I hJB).app
          (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)) =
      (𝒜.deformationSliceBoundaryPairHom hIJ hJB).app K ≫ (𝒜.boundaryPairIso I hJB K).inv := by
  refine NatTrans.ext (funext fun Y ↦ TopPair.hom_ext_of_fst _ (ConcreteCategory.ext_apply
    fun (q : 𝒜.deformationSliceBoundary hIJ hJB) ↦ Subtype.ext ?_))
  simp only [NatTrans.comp_app, TopPair.Hom.fst_comp]
  erw [ImplicitAtlas.Core.Shrinking.deformationPairHom_app_app_fst_apply,
    ImplicitAtlas.Core.Shrinking.val_deformationEmbedding_apply,
    deformationSlicePairHom_app_app_fst_apply,
    deformationSliceBoundaryPairIso_inv_app_app_fst_apply,
    ConcreteCategory.comp_apply, deformationSliceBoundaryPairHom_app_app_fst_apply,
    boundaryPairIso_inv_app_fst_apply, ImplicitAtlas.Core.Shrinking.ofIso_thickeningMap,
    ImplicitAtlas.Core.Iso.ofEq_thickeningHomeomorph, Homeomorph.refl_apply]
  have h := DFunLike.congr_fun
    (restrictMapsTo_deformationSlice_comp_deformationSliceBoundaryHomeomorph hIJ hJB)
    ((𝒜.deformationSliceBoundaryHomeomorph hIJ hJB).symm q)
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
    Homeomorph.apply_symm_apply, Homeomorph.coe_toContinuousMap] at h
  rw [h, Homeomorph.symm_apply_apply, coe_deformationSlice]
  -- The inclusion of deformation spaces and the identity of the thickening keep the point of
  -- the ambient product.
  rfl

/-! ### The boundary slice complex -/

variable (k : Type u) [CommRing k]

variable (𝒜) in
/-- **The boundary term of the absolute slice cone is the pushforward of the boundary atlas's
slice complex.** For `I ⊆ J ⊆ B`, the isomorphism of K-presheaves of cochain complexes on `X`
from the shift by `1` of the boundary slice complex `boundaryPartialSliceComplex` to the
pushforward along `∂X ⊆ X` of the partial slice complex of `𝒜.boundaryAtlas` in virtual dimension
`d - 1`. It undoes Tau Ceti's signed reindexing `boundaryInvariantChainsShiftIso`, then maps the
invariant chains along the inverse of the isomorphism of pairs `deformationSliceBoundaryPairIso`.
-/
def boundaryPartialSliceComplexShiftIso {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.boundaryPartialSliceComplex k hIJ hJB ⋙ shiftFunctor _ (1 : ℤ) ≅
      (TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
        𝒜.isClosed_baseBoundary.isProperMap_subtypeVal).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.partialVirtualSliceComplex k hIJ hJB) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB)
      (boundaryInvariantChainsShiftIso ρ k B d).symm ≪≫
    Functor.isoWhiskerRight (𝒜.deformationSliceBoundaryPairIso hIJ hJB).symm
      (invariantChainsFunctor ρ k B (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) ≪≫
    Functor.associator _ _ _

/-- At `K` the isomorphism first undoes the signed reindexing with parameter `-1`, then maps the
invariant chains along the inverse of the isomorphism of pairs. -/
theorem boundaryPartialSliceComplexShiftIso_hom_app {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialSliceComplexShiftIso k hIJ hJB).hom.app K =
      (boundaryInvariantChainsShiftIso ρ k B d).inv.app
          ((𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB).obj K) ≫
        (invariantChainsFunctor ρ k B (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map
          ((𝒜.deformationSliceBoundaryPairIso hIJ hJB).inv.app K) :=
  -- The associators and the whiskerings have identity or the given components by definition.
  (rfl)

/-- At `K` the inverse isomorphism maps the invariant chains along the isomorphism of pairs, then
applies the signed reindexing with parameter `-1`. -/
theorem boundaryPartialSliceComplexShiftIso_inv_app {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialSliceComplexShiftIso k hIJ hJB).inv.app K =
      (invariantChainsFunctor ρ k B (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map
          ((𝒜.deformationSliceBoundaryPairIso hIJ hJB).hom.app K) ≫
        (boundaryInvariantChainsShiftIso ρ k B d).hom.app
          ((𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB).obj K) :=
  -- The associators and the whiskerings have identity or the given components by definition.
  (rfl)

/-- **The sign of the inverse isomorphism in each degree.** In the cochain degree
`q = (d - 1) + m_B - i`, the component at `K` of the inverse of
`boundaryPartialSliceComplexShiftIso` is `(-1)^(q + 1)` times the composite of the
identification of the term of degree `q` of the pushforward of the boundary atlas's slice complex
with the invariant chains of dimension `i` of its pair on the slice over `K ∩ ∂X`, the map induced
on them by the isomorphism of pairs `deformationSliceBoundaryPairIso`, and the identification
of the invariant chains of dimension `i` of `(N, N ∖ {0} × L_K)` with the term of degree `q + 1`
of the boundary slice complex, which is the term of degree `q` of its shift. The sign is that of
the reindexing of the invariant chains
(`invariantChainsFunctor_map_comp_invariantChainsFunctorReindexIso_hom_app_f`). -/
theorem boundaryPartialSliceComplexShiftIso_inv_app_f {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) {i : ℕ} {q : ℤ}
    (hq : (ComplexShape.embeddingUpIntLE (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f i = q)
    (hq' : (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f i = q + 1) :
    ((𝒜.boundaryPartialSliceComplexShiftIso k hIJ hJB).inv.app K).f q =
      (q + 1).negOnePow •
        (((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSlicePairPresheaf hIJ
              hJB).obj (op (Compacts.properPreimage
                𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop))))).extendXIso _ hq).hom ≫
          (lim.map (TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B)
            ((𝒜.deformationSliceBoundaryPairIso hIJ hJB).hom.app K))).f i ≫
          ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            ((𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB).obj K))).extendXIso _ hq').inv) := by
  rw [boundaryPartialSliceComplexShiftIso_inv_app,
    invariantChainsFunctor_map_comp_invariantChainsFunctorReindexIso_hom_app_f ρ k B (-1) _ _ hq
      (by rw [hq', neg_neg]),
    neg_one_mul, Int.negOnePow_neg, sub_neg_eq_add]
  -- The source of the component of the isomorphism of pairs at `K` is the pair of the boundary
  -- atlas's slice at `K ∩ ∂X` by definition of the composite functor, as stated.
  rfl

/-- **The sign of the isomorphism in each degree.** In the cochain degree
`q = (d - 1) + m_B - i`, the component at `K` of `boundaryPartialSliceComplexShiftIso` is
`(-1)^(q + 1)` times the composite of the identification of the term of degree `q` of the shift of
the boundary slice complex, the term of degree `q + 1` of the boundary slice complex, with the
invariant chains of dimension `i` of `(N, N ∖ {0} × L_K)`, the map induced on them by the inverse
of the isomorphism of pairs `deformationSliceBoundaryPairIso`, and the identification of the
invariant chains of dimension `i` of the pair on the slice of the boundary atlas over `K ∩ ∂X`
with the term of degree `q` of the pushforward of its slice complex. The sign is that of the
reindexing of the invariant chains
(`invariantChainsFunctorReindexIso_inv_app_comp_invariantChainsFunctor_map_f`). -/
theorem boundaryPartialSliceComplexShiftIso_hom_app_f {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) {i : ℕ} {q : ℤ}
    (hq : (ComplexShape.embeddingUpIntLE (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f i = q)
    (hq' : (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f i = q + 1) :
    ((𝒜.boundaryPartialSliceComplexShiftIso k hIJ hJB).hom.app K).f q =
      (q + 1).negOnePow •
        (((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            ((𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB).obj K))).extendXIso _ hq').hom ≫
          (lim.map (TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B)
            ((𝒜.deformationSliceBoundaryPairIso hIJ hJB).inv.app K))).f i ≫
          ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSlicePairPresheaf hIJ
              hJB).obj (op (Compacts.properPreimage
                𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop))))).extendXIso
            _ hq).inv) := by
  rw [boundaryPartialSliceComplexShiftIso_hom_app,
    invariantChainsFunctorReindexIso_inv_app_comp_invariantChainsFunctor_map_f ρ k B (-1) _ _ hq
      (by rw [hq', neg_neg]),
    neg_one_mul, Int.negOnePow_neg, sub_neg_eq_add]
  -- The source of the component of the isomorphism of pairs at `K` is the pair of the boundary
  -- atlas's slice at `K ∩ ∂X` by definition of the composite functor, as stated.
  rfl

omit [DecidableEq A] [∀ α, Finite (Γ α)] in
/-- **The sign of the boundary reindexing on `H⁰`.** For the invariant chains `L` of a pair with an
action of `Γ_B` and `n` the dimension in cochain degree `0` for the virtual dimension `d - 1`, the
inverse of Tau Ceti's reindexing `boundaryInvariantChainsShiftIso` on `H⁰`, followed by the
identification of `H⁰` of the extension of `L` in the degrees `d - 1 + m_B - •` with `H_n(L)`, is
`-1` times the identification of `H⁰` of the shift with `H¹` followed by that of `H¹` of the
extension in the degrees `d + m_B - •` with `H_n(L)`. This is the sign `(q + 1).negOnePow` of
`boundaryPartialSliceComplexShiftIso_hom_app_f` in degree `q = 0`. -/
theorem homologyMap_boundaryInvariantChainsShiftIso_inv_app_comp_extendHomologyIso_hom
    {B : Finset A} (P : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}) {n : ℕ}
    (h0 : (ComplexShape.embeddingUpIntLE (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f n = 0)
    (h1 : (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f n = 1) :
    HomologicalComplex.homologyMap ((boundaryInvariantChainsShiftIso ρ k B d).inv.app P) 0 ≫
        ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          P)).extendHomologyIso _ h0).hom =
      -(((HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) 0).shiftIso
          (1 : ℤ) 0 1 (add_zero 1)).hom.app
          ((invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).obj P) ≫
        ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          P)).extendHomologyIso _ h1).hom) := by
  have L := homologyMap_invariantChainsFunctorReindexIso_hom_app_comp_shiftIso_hom_app ρ k B (-1)
    (by omega) P h0 h1 (by norm_num)
  rw [show ((-1 : ℤ) * 1).negOnePow = -1 by decide, Units.neg_smul, one_smul] at L
  refine (Iso.inv_comp_eq (HomologicalComplex.homologyMapIso
    ((boundaryInvariantChainsShiftIso ρ k B d).app P) 0)).2 ?_
  refine Eq.symm ((congrArg Neg.neg ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
      P)).extendHomologyIso _ h1).hom) L))).trans ?_)
  exact (congrArg Neg.neg (Preadditive.neg_comp _ _)).trans ((neg_neg _).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _))))

/-! ### The square with the slice maps -/

/-- **The slice maps of the boundary slice and of the boundary atlas agree.** The isomorphism
`boundaryPartialSliceComplexShiftIso`, followed by the pushforward along `∂X ⊆ X` of the slice map
`partialVirtualSliceComplexHom` of `𝒜.boundaryAtlas.toImplicitAtlasWithBoundary` and of the
identification `TauCeti.ImplicitAtlas.Core.partialVirtualComplexIso` of its partial virtual complex
with that of `𝒜.boundaryAtlas`, is the shift of the slice map `boundaryPartialSliceComplexHom` on
the boundary slice followed by the inverse of Tau Ceti's comparison
`boundaryPartialVirtualComplexShiftIso`. -/
@[reassoc]
theorem boundaryPartialSliceComplexShiftIso_hom_comp_pushforward_map {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    (𝒜.boundaryPartialSliceComplexShiftIso k hIJ hJB).hom ≫
        (TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
          𝒜.isClosed_baseBoundary.isProperMap_subtypeVal).map
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.partialVirtualSliceComplexHom k hIJ hJB ≫
            (ImplicitAtlas.Core.partialVirtualComplexIso
              (ImplicitAtlas.Core.Iso.ofEq 𝒜.boundaryAtlas.toCore_toImplicitAtlasWithBoundary)
              (ImplicitAtlas.Core.Iso.ofEq_groupEquiv _)
              (ImplicitAtlas.Core.Iso.ofEq_obstructionEquiv _) k (d - 1) I hJB).hom) =
      Functor.whiskerRight (𝒜.boundaryPartialSliceComplexHom k hIJ hJB)
          (shiftFunctor _ (1 : ℤ)) ≫
        (𝒜.boundaryPartialVirtualComplexShiftIso k I hJB).inv := by
  ext K : 2
  have hn := (boundaryInvariantChainsShiftIso ρ k B d).inv.naturality
    ((𝒜.deformationSliceBoundaryPairHom hIJ hJB).app K)
  rw [Functor.comp_map] at hn
  have hsq := congrArg
    (invariantChainsFunctor ρ k B (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map
    (𝒜.deformationSliceBoundaryPairIso_inv_app_comp_deformationSlicePairHom_app_comp hIJ hJB K)
  rw [Functor.map_comp, Functor.map_comp] at hsq
  have hp := (NatTrans.comp_app
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.partialVirtualSliceComplexHom k hIJ hJB)
    (ImplicitAtlas.Core.partialVirtualComplexIso
      (ImplicitAtlas.Core.Iso.ofEq 𝒜.boundaryAtlas.toCore_toImplicitAtlasWithBoundary)
      (ImplicitAtlas.Core.Iso.ofEq_groupEquiv _)
      (ImplicitAtlas.Core.Iso.ofEq_obstructionEquiv _) k (d - 1) I hJB).hom
    (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)))
  nth_rw 2 [ImplicitAtlas.Core.partialVirtualComplexIso_hom] at hp
  rw [partialVirtualSliceComplexHom_app, ImplicitAtlas.Core.Shrinking.partialVirtualComplexHom_app]
    at hp
  rw [NatTrans.comp_app, NatTrans.comp_app, boundaryPartialSliceComplexShiftIso_hom_app,
    boundaryPartialVirtualComplexShiftIso_inv_app, Functor.whiskerRight_app,
    boundaryPartialSliceComplexHom_app]
  -- The component at `K` of the pushforward of a map is, by definition, its component at
  -- `K ∩ ∂X` (`hp`); the rest is the naturality `hn` of the signed reindexing and the square of
  -- maps of pairs `hsq`.
  exact (Category.assoc _ _ _).trans ((congrArg ((boundaryInvariantChainsShiftIso ρ k B d).inv.app
    ((𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB).obj K) ≫ _ ≫ ·) hp).trans
    ((congrArg ((boundaryInvariantChainsShiftIso ρ k B d).inv.app
    ((𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB).obj K) ≫ ·)
      (hsq.trans (Functor.map_comp _ _ _))).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (invariantChainsFunctor ρ k B
      (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map (𝒜.boundaryPairIso I hJB K).inv) hn.symm).trans
        (Category.assoc _ _ _)))))

/-- **The boundary term of the slice cone, read through the boundary atlas, is quasi-isomorphic
to the pushforward of the boundary atlas's partial virtual complex.** On a Hausdorff `X`, when
the orders of the isotropy groups `Γ_α` are units of `k`, at every compact set `K` the
isomorphism `boundaryPartialSliceComplexShiftIso` followed by the pushforward along `∂X ⊆ X` of
the slice map `partialVirtualSliceComplexHom` of `𝒜.boundaryAtlas.toImplicitAtlasWithBoundary` is
a quasi-isomorphism. -/
theorem quasiIso_boundaryPartialSliceComplexShiftIso_hom_app_comp [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    QuasiIso ((𝒜.boundaryPartialSliceComplexShiftIso k hIJ hJB).hom.app K ≫
      ((TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
        𝒜.isClosed_baseBoundary.isProperMap_subtypeVal).map
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.partialVirtualSliceComplexHom k hIJ
          hJB)).app K) := by
  -- The component at `K` of the pushforward of the slice map is, by definition, the slice map at
  -- `K ∩ ∂X`, a quasi-isomorphism; the first map is an isomorphism.
  have : QuasiIso (((TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
      𝒜.isClosed_baseBoundary.isProperMap_subtypeVal).map
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.partialVirtualSliceComplexHom k hIJ
        hJB)).app K) :=
    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.quasiIso_partialVirtualSliceComplexHom_app
      k hΓ hIJ hJB
      (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop))
  infer_instance

/-- **The slice maps commute with the projections onto the boundary terms, through the boundary
atlas.** The slice map `absolutePartialVirtualSliceComplexHom` followed by Tau Ceti's projection
`absolutePartialVirtualComplexToBoundary` onto the pushforward of the boundary atlas's partial
virtual complex is the third map of the slice cone (`NatTrans.mappingConeInrShortComplex`, with
Tau Ceti's convention and no sign) onto the shift of the boundary slice complex, followed by the
isomorphism `boundaryPartialSliceComplexShiftIso` to the pushforward of the boundary atlas's
partial slice complex, and then by the pushforward of the slice map
`partialVirtualSliceComplexHom` of `𝒜.boundaryAtlas.toImplicitAtlasWithBoundary` and of the
identification `TauCeti.ImplicitAtlas.Core.partialVirtualComplexIso` of its partial virtual
complex with that of `𝒜.boundaryAtlas`. Up to that identification, the map on the boundary
terms is the composite that `quasiIso_boundaryPartialSliceComplexShiftIso_hom_app_comp` shows to
be a quasi-isomorphism at every compact set, on a Hausdorff `X` when the orders of the isotropy
groups are units of `k`. -/
@[reassoc]
theorem absolutePartialVirtualSliceComplexHom_comp_toBoundary_eq_comp_pushforward_map
    {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.absolutePartialVirtualSliceComplexHom k hIJ hJB ≫
        𝒜.absolutePartialVirtualComplexToBoundary k I hJB =
      (NatTrans.mappingConeInrShortComplex (𝒜.boundaryPartialSliceComplexInclusion k hIJ hJB)).g ≫
        (𝒜.boundaryPartialSliceComplexShiftIso k hIJ hJB).hom ≫
        (TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
          𝒜.isClosed_baseBoundary.isProperMap_subtypeVal).map
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.partialVirtualSliceComplexHom k hIJ hJB ≫
            (ImplicitAtlas.Core.partialVirtualComplexIso
              (ImplicitAtlas.Core.Iso.ofEq 𝒜.boundaryAtlas.toCore_toImplicitAtlasWithBoundary)
              (ImplicitAtlas.Core.Iso.ofEq_groupEquiv _)
              (ImplicitAtlas.Core.Iso.ofEq_obstructionEquiv _) k (d - 1) I hJB).hom) := by
  -- Combined by `trans` and `congrArg` rather than `rw`: after the rewrite the properness proof
  -- in the pushforward has its expected type only up to unfolding `TopCat.ofHom`, and `rw` fails.
  exact (𝒜.absolutePartialVirtualSliceComplexHom_comp_absolutePartialVirtualComplexToBoundary k hIJ
    hJB).trans (congrArg (_ ≫ ·)
      (𝒜.boundaryPartialSliceComplexShiftIso_hom_comp_pushforward_map k hIJ hJB).symm)

end TauCeti.ImplicitAtlasWithBoundary
