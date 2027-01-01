/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Local
public import TauCeti.Topology.ImplicitAtlas.Boundary.Shift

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
  `(N, N ∖ {0} × L_K)`, induced by the equivariant homeomorphism
  `deformationSliceBoundaryHomeomorph` of `E_(B ∖ I)` times the slice of the boundary atlas onto
  `N` (`deformationSliceBoundaryHomeomorph_smul`,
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
  (`invariantChainsFunctorReindexIso_hom_app_f`).

The construction follows that of Tau Ceti's
`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualComplexShiftIso` and
`TauCeti.ImplicitAtlasWithBoundary.boundaryPairIso`, with the slice in place of the deformation
space, and the component formula follows the library's
`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualComplexShiftIso_hom_app_f`.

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
/-- **The pairs on the boundary slice are those of the slice of the boundary atlas.** For a
compact set `K ⊆ X`, the isomorphism of pairs with actions of `Γ_B` from the pair on the slice of
`𝒜.boundaryAtlas` over `K ∩ ∂X` to the pair `(N, N ∖ {0} × L_K)` on the boundary slice `N`,
induced by the equivariant homeomorphism `deformationSliceBoundaryHomeomorph`. -/
def deformationSliceBoundaryPairIsoApp {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSlicePairPresheaf hIJ hJB).obj
        (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)) ≅
      (𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB).obj K :=
  NatIso.ofComponents (fun _ ↦ TopPair.ofSubsetIso
    (X := TopCat.of (((α : ↥(B \ I)) → E α) ×
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice hIJ))
    (Y := TopCat.of (𝒜.deformationSliceBoundary hIJ hJB))
    (𝒜.deformationSliceBoundaryHomeomorph hIJ hJB)
    (𝒜.mem_compl_deformationSliceSupportHom_boundaryAtlas_iff hIJ hJB K.unop)) fun {x y} g ↦ by
    obtain rfl : x = SingleObj.star _ := rfl
    obtain rfl : y = SingleObj.star _ := rfl
    rw [TopPair.ofSubsetIso_hom, deformationSlicePairPresheaf_obj_map,
      deformationSliceBoundaryPairPresheaf_obj_map]
    -- Both composites have ambient map `q ↦ h (g • q) = g • h q`.
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq (h := ConcreteCategory.hom_ext _ _ fun q ↦
      deformationSliceBoundaryHomeomorph_smul g q) ..

/-- The isomorphism of pairs over `K` is induced by `deformationSliceBoundaryHomeomorph`. -/
theorem deformationSliceBoundaryPairIsoApp_hom_app {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : B) → Γ α)) :
    (𝒜.deformationSliceBoundaryPairIsoApp hIJ hJB K).hom.app Y =
      (TopPair.ofSubsetIso
        (X := TopCat.of (((α : ↥(B \ I)) → E α) ×
          𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice hIJ))
        (Y := TopCat.of (𝒜.deformationSliceBoundary hIJ hJB))
        (𝒜.deformationSliceBoundaryHomeomorph hIJ hJB)
        (𝒜.mem_compl_deformationSliceSupportHom_boundaryAtlas_iff hIJ hJB K.unop)).hom :=
  (rfl)

/-- The inverse of the isomorphism of pairs over `K` is induced by the inverse of
`deformationSliceBoundaryHomeomorph`. -/
theorem deformationSliceBoundaryPairIsoApp_inv_app {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : B) → Γ α)) :
    (𝒜.deformationSliceBoundaryPairIsoApp hIJ hJB K).inv.app Y =
      (TopPair.ofSubsetIso
        (X := TopCat.of (((α : ↥(B \ I)) → E α) ×
          𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice hIJ))
        (Y := TopCat.of (𝒜.deformationSliceBoundary hIJ hJB))
        (𝒜.deformationSliceBoundaryHomeomorph hIJ hJB)
        (𝒜.mem_compl_deformationSliceSupportHom_boundaryAtlas_iff hIJ hJB K.unop)).inv :=
  (rfl)

/-- The isomorphism of pairs over `K` is `deformationSliceBoundaryHomeomorph`. -/
@[simp]
theorem deformationSliceBoundaryPairIsoApp_hom_app_fst_apply {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : B) → Γ α))
    (q : ((α : ↥(B \ I)) → E α) × 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice hIJ) :
    -- Stated in the type of the right side: the ambient space of the target pair is that type
    -- only by definition, so `simp` could not close the `a = a` left after the rewrite.
    Eq (α := 𝒜.deformationSliceBoundary hIJ hJB)
      (TopPair.Hom.fst ((𝒜.deformationSliceBoundaryPairIsoApp hIJ hJB K).hom.app Y) q)
      (𝒜.deformationSliceBoundaryHomeomorph hIJ hJB q) := by
  rw [deformationSliceBoundaryPairIsoApp_hom_app, TopPair.ofSubsetIso_hom]
  exact TopPair.ofSubsetMap_fst_apply (X := TopCat.of _) _ _ q

/-- The inverse of the isomorphism of pairs over `K` is the inverse of
`deformationSliceBoundaryHomeomorph`. -/
@[simp]
theorem deformationSliceBoundaryPairIsoApp_inv_app_fst_apply {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : B) → Γ α))
    (q : 𝒜.deformationSliceBoundary hIJ hJB) :
    -- Stated in the type of the right side, as
    -- `deformationSliceBoundaryPairIsoApp_hom_app_fst_apply`.
    Eq (α := ((α : ↥(B \ I)) → E α) ×
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice hIJ)
      (TopPair.Hom.fst ((𝒜.deformationSliceBoundaryPairIsoApp hIJ hJB K).inv.app Y) q)
      ((𝒜.deformationSliceBoundaryHomeomorph hIJ hJB).symm q) := by
  rw [deformationSliceBoundaryPairIsoApp_inv_app, TopPair.ofSubsetIso_inv]
  exact TopPair.ofSubsetMap_fst_apply (X := TopCat.of _) _ _ q

/-- The isomorphisms of pairs commute with the restrictions to a smaller compact set. -/
@[reassoc]
theorem deformationSliceBoundaryPairIsoApp_hom_comp_map {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {K L : (Compacts (TopCat.of X))ᵒᵖ} (f : K ⟶ L) :
    (𝒜.deformationSliceBoundaryPairIsoApp hIJ hJB K).hom ≫
        (𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB).map f =
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSlicePairPresheaf hIJ hJB).map
          (homOfLE (Compacts.properPreimage_mono 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal
            (leOfHom f.unop))).op ≫
        (𝒜.deformationSliceBoundaryPairIsoApp hIJ hJB L).hom := by
  refine NatTrans.ext (funext fun Y ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, deformationSliceBoundaryPairIsoApp_hom_app,
    deformationSliceBoundaryPairIsoApp_hom_app, TopPair.ofSubsetIso_hom, TopPair.ofSubsetIso_hom,
    deformationSlicePairPresheaf_map_app, deformationSliceBoundaryPairPresheaf_map_app]
  -- Both composites have ambient map `deformationSliceBoundaryHomeomorph`.
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq (h := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl) ..

variable (𝒜) in
/-- **The pairs on the boundary slice are the pushforward of the pairs on the slice of the
boundary atlas**: the isomorphism of K-presheaves on `X` of pairs with actions of `Γ_B`, from the
pairs on the slice of `𝒜.boundaryAtlas` over the compact sets `K ∩ ∂X` to the pairs
`(N, N ∖ {0} × L_K)` on the boundary slice, with components
`deformationSliceBoundaryPairIsoApp`. -/
def deformationSliceBoundaryPairIso {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    (Compacts.properPreimage_mono 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal).functor.op ⋙
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSlicePairPresheaf hIJ hJB ≅
      𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB :=
  NatIso.ofComponents (𝒜.deformationSliceBoundaryPairIsoApp hIJ hJB) fun f ↦
    (deformationSliceBoundaryPairIsoApp_hom_comp_map hIJ hJB f).symm

/-- The component at `K` of the isomorphism of K-presheaves of pairs is
`deformationSliceBoundaryPairIsoApp`. -/
theorem deformationSliceBoundaryPairIso_app {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.deformationSliceBoundaryPairIso hIJ hJB).app K =
      𝒜.deformationSliceBoundaryPairIsoApp hIJ hJB K :=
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
          (𝒜.deformationSliceBoundaryPairIsoApp hIJ hJB K).inv :=
  -- The associators and the whiskerings have identity or the given components by definition.
  (rfl)

/-- At `K` the inverse isomorphism maps the invariant chains along the isomorphism of pairs, then
applies the signed reindexing with parameter `-1`. -/
theorem boundaryPartialSliceComplexShiftIso_inv_app {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialSliceComplexShiftIso k hIJ hJB).inv.app K =
      (invariantChainsFunctor ρ k B (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map
          (𝒜.deformationSliceBoundaryPairIsoApp hIJ hJB K).hom ≫
        (boundaryInvariantChainsShiftIso ρ k B d).hom.app
          ((𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB).obj K) :=
  -- The associators and the whiskerings have identity or the given components by definition.
  (rfl)

/-- **The sign of the inverse isomorphism in each degree.** In the cochain degree
`q = (d - 1) + m_B - i`, the component at `K` of the inverse of
`boundaryPartialSliceComplexShiftIso` is `(-1)^(q + 1)` times the composite of the
identification of the term of degree `q` of the pushforward of the boundary atlas's slice complex
with the invariant chains of dimension `i` of its pair on the slice over `K ∩ ∂X`, the map induced
on them by the isomorphism of pairs `deformationSliceBoundaryPairIsoApp`, and the identification
of the invariant chains of dimension `i` of `(N, N ∖ {0} × L_K)` with the term of degree `q + 1`
of the boundary slice complex, which is the term of degree `q` of its shift. The sign is that of
the reindexing of the invariant chains (`invariantChainsFunctorReindexIso_hom_app_f`). -/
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
            (𝒜.deformationSliceBoundaryPairIsoApp hIJ hJB K).hom)).f i ≫
          ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            ((𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB).obj K))).extendXIso _ hq').inv) := by
  have hq'' : (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f i =
      q + -(-1) := by rw [hq', neg_neg]
  have hsign : ((-1) * (q - -1)).negOnePow = (q + 1).negOnePow := by
    rw [neg_one_mul, Int.negOnePow_neg, sub_neg_eq_add]
  rw [boundaryPartialSliceComplexShiftIso_inv_app, HomologicalComplex.comp_f,
    invariantChainsFunctor_map, HomologicalComplex.extendMap_f _ _ hq,
    invariantChainsFunctorReindexIso_hom_app_f ρ k B (-1) _ _ hq hq'', hsign]
  refine (Linear.comp_units_smul _ _ _).trans (congrArg _ ?_)
  -- The values of the invariant chains are the extensions of the limits by definition
  -- (`invariantChainsFunctor_obj`), which `rw` cannot see through.
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))))

/-- **The sign of the isomorphism in each degree.** In the cochain degree
`q = (d - 1) + m_B - i`, the component at `K` of `boundaryPartialSliceComplexShiftIso` is
`(-1)^(q + 1)` times the composite of the identification of the term of degree `q` of the shift of
the boundary slice complex, the term of degree `q + 1` of the boundary slice complex, with the
invariant chains of dimension `i` of `(N, N ∖ {0} × L_K)`, the map induced on them by the inverse
of the isomorphism of pairs `deformationSliceBoundaryPairIsoApp`, and the identification of the
invariant chains of dimension `i` of the pair on the slice of the boundary atlas over `K ∩ ∂X`
with the term of degree `q` of the pushforward of its slice complex. -/
theorem boundaryPartialSliceComplexShiftIso_hom_app_f {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) {i : ℕ} {q : ℤ}
    (hq : (ComplexShape.embeddingUpIntLE (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f i = q)
    (hq' : (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f i = q + 1) :
    ((𝒜.boundaryPartialSliceComplexShiftIso k hIJ hJB).hom.app K).f q =
      (q + 1).negOnePow •
        (((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            ((𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB).obj K))).extendXIso _ hq').hom ≫
          (lim.map (TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B)
            (𝒜.deformationSliceBoundaryPairIsoApp hIJ hJB K).inv)).f i ≫
          ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSlicePairPresheaf hIJ
              hJB).obj (op (Compacts.properPreimage
                𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop))))).extendXIso
            _ hq).inv) := by
  -- The component is the inverse of that of the inverse isomorphism, whose formula is
  -- `boundaryPartialSliceComplexShiftIso_inv_app_f`; the sign squares to `1`.
  refine Iso.inv_ext (f := (HomologicalComplex.eval _ _ q).mapIso
    ((𝒜.boundaryPartialSliceComplexShiftIso k hIJ hJB).app K).symm) ?_
  rw [Functor.mapIso_hom, HomologicalComplex.eval_map, Iso.symm_hom, Iso.app_inv,
    boundaryPartialSliceComplexShiftIso_inv_app_f k hIJ hJB K hq hq']
  set P := (𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB).obj K
  set P' := (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSlicePairPresheaf hIJ
    hJB).obj (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop))
  set L := partialVirtualCoefficients ρ k B
  set e := 𝒜.deformationSliceBoundaryPairIsoApp hIJ hJB K
  have h : ((q + 1).negOnePow • ((limit (TopPair.diagonalChainAction L P')).extendXIso _ hq).hom ≫
        (lim.map (TopPair.diagonalChainActionMap L e.hom)).f i ≫
        ((limit (TopPair.diagonalChainAction L P)).extendXIso _ hq').inv) ≫
      ((q + 1).negOnePow • ((limit (TopPair.diagonalChainAction L P)).extendXIso _ hq').hom ≫
        (lim.map (TopPair.diagonalChainActionMap L e.inv)).f i ≫
        ((limit (TopPair.diagonalChainAction L P')).extendXIso _ hq).inv) = 𝟙 _ := by
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← HomologicalComplex.comp_f_assoc, ← CategoryTheory.Functor.map_comp,
      ← TopPair.diagonalChainActionMap_comp, e.hom_inv_id, TopPair.diagonalChainActionMap_id,
      CategoryTheory.Functor.map_id, HomologicalComplex.id_f, Category.id_comp, Iso.hom_inv_id]
  -- The values of the pushforward and of the shift are the extended complexes by definition,
  -- which `rw` and `simp` cannot see through.
  exact h

end TauCeti.ImplicitAtlasWithBoundary
