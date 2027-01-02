/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Local
public import TauCeti.Topology.ImplicitAtlas.Boundary.Shift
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

end TauCeti.ImplicitAtlasWithBoundary
