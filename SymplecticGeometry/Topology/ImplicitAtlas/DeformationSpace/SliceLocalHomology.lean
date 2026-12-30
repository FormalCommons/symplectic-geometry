/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.Slice
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ManifoldBoundaryPair
import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart
import SymplecticGeometry.Topology.Stratification.ManifoldBoundaryPair

/-!
# Local homology of the slice `E_(B ∖ I) × Y_IJ` and of its boundary slice at a point

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d`, and `I ⊆ J ⊆ B` finite sets
of indices. The slice of the deformation space at `t = 1_I`
(`TauCeti.ImplicitAtlasWithBoundary.deformationSlice`) is defined on
`M = E_(B ∖ I) × Y_IJ`, where `Y_IJ = regLocusSlice hIJ` is the slice of `X_J^reg` over
`X_I^reg`, and `N ⊆ M` (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceBoundary`) is the set
of points whose second coordinate lies on `∂X_J`. With `n = d + dim E_B`, this file shows that
`M` is a topological manifold of dimension `n` with boundary `N`, in the sense of Tau Ceti's
`TauCeti.IsManifoldBoundaryPair`, and reads off the local homology of `M` and `N` at a point.

* The footprint map `ψ_IJ : Y_IJ → X_I^reg` is a local homeomorphism
  (`TauCeti.ImplicitAtlasWithBoundary.isLocalHomeomorph_regLocusSliceFootprint`) onto the
  manifold with boundary `X_I^reg` of dimension `d + dim E_I`
  (`TauCeti.ImplicitAtlasWithBoundary.isManifoldBoundaryPair_regLocus`), and it sends exactly the
  points of `∂X_J` to `∂X_I`. So `Y_IJ` is a manifold of dimension `d + dim E_I` with boundary
  `Y_IJ ∩ ∂X_J` (`TauCeti.ImplicitAtlasWithBoundary.isManifoldBoundaryPair_regLocusSlice`).
* Its product with the vector space `E_(B ∖ I)` is `M`, a manifold of dimension `n` with
  boundary `N` (`TauCeti.ImplicitAtlasWithBoundary.isManifoldBoundaryPair_univ_deformationSlice`),
  by Tau Ceti's `TauCeti.IsManifoldBoundaryPair.prod`. Its boundary `N` is then a manifold of
  dimension `n - 1` without boundary
  (`TauCeti.ImplicitAtlasWithBoundary.isManifoldBoundaryPair_univ_deformationSliceBoundary`).
* Hence the relative singular chains of `(M, M ∖ {y})`, with coefficients in an object of an
  abelian category, are exact in every degree `k ≠ n` when `y ∉ N`
  (`exactAt_singularChainComplex_deformationSlice_of_notMem`) and in every degree when `y ∈ N`
  (`acyclic_singularChainComplex_deformationSlice_of_mem`); those of `(N, N ∖ {y})` are exact in
  every degree `k` with `k + 1 ≠ n`
  (`exactAt_singularChainComplex_deformationSliceBoundary`). These are the local computations
  behind the purity of the partial virtual complexes.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.3: the
  partial complexes whose purity rests on these local computations.
-/

public section

open CategoryTheory Limits Set Topology

universe u w v u' u₁

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type u₁} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- **The slice `Y_IJ` is a manifold with boundary.** For `I ⊆ J`, the slice
`regLocusSlice h ⊆ X_J^reg` over `X_I^reg`, with boundary its points on `∂X_J`, is a topological
manifold with boundary of dimension `d + dim E_I`: the footprint map `ψ_IJ` is a local
homeomorphism onto the manifold with boundary `X_I^reg` that sends exactly the points of `∂X_J`
to `∂X_I`. -/
theorem isManifoldBoundaryPair_regLocusSlice {I J : Finset A} (h : I ⊆ J) :
    IsManifoldBoundaryPair (𝒜.regLocusSlice h)
      (𝒜.regLocusSlice h ∩ Subtype.val ⁻¹' 𝒜.boundary J)
      (d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)) :=
  (𝒜.isManifoldBoundaryPair_regLocus I).of_isLocalHomeomorph
    (𝒜.isLocalHomeomorph_regLocusSliceFootprint h) inter_subset_left fun y ↦ by
      rw [mem_inter_iff, and_iff_right y.property, mem_inter_iff,
        and_iff_right (𝒜.regLocusSliceFootprint h y).property, coe_regLocusSliceFootprint_apply,
        𝒜.footprintMap_mem_boundary_iff, mem_preimage]

/-- **The domain of the slice is a manifold with boundary.** For `I ⊆ J ⊆ B`, the product
`E_(B ∖ I) × Y_IJ` is a topological manifold of dimension `d + dim E_B` whose boundary is the
boundary slice `deformationSliceBoundary hIJ hJB` of the points over `∂X_J`. -/
theorem isManifoldBoundaryPair_univ_deformationSlice {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) :
    IsManifoldBoundaryPair (univ : Set (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ))
      (𝒜.deformationSliceBoundary hIJ hJB) (d + ∑ α ∈ B, (Module.finrank ℝ (E α) : ℤ)) := by
  have h := ((isManifoldBoundaryPair_univ_finrank ((α : ↥(B \ I)) → E α)).prod
    (𝒜.isManifoldBoundaryPair_regLocusSlice hIJ)).preimage_isEmbedding
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal) (fun q hq ↦ ⟨(q.1, ⟨q.2, hq.2⟩), rfl⟩)
  have hn : ((Module.finrank ℝ ((α : ↥(B \ I)) → E α) : ℕ) : ℤ) +
      (d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)) =
        d + ∑ α ∈ B, (Module.finrank ℝ (E α) : ℤ) := by
    rw [Module.finrank_pi_fintype, Nat.cast_sum, Finset.sum_coe_sort (B \ I)
      (fun α ↦ (Module.finrank ℝ (E α) : ℤ)), ← Finset.sum_sdiff (hIJ.trans hJB)]
    ring
  rw [hn] at h
  convert h using 1
  · ext q
    simp
  · ext q
    simp [mem_deformationSliceBoundary]

/-- **The boundary slice is a manifold without boundary.** For `I ⊆ J ⊆ B`, the boundary slice
`deformationSliceBoundary hIJ hJB ⊆ E_(B ∖ I) × Y_IJ` is a topological manifold of dimension
`d + dim E_B - 1` with empty boundary: it is the boundary of the manifold `E_(B ∖ I) × Y_IJ`. -/
theorem isManifoldBoundaryPair_univ_deformationSliceBoundary {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) :
    IsManifoldBoundaryPair (univ : Set (𝒜.deformationSliceBoundary hIJ hJB)) ∅
      (d + ∑ α ∈ B, (Module.finrank ℝ (E α) : ℤ) - 1) := by
  simpa using
    ((𝒜.isManifoldBoundaryPair_univ_deformationSlice hIJ hJB).boundary).preimage_subtypeVal
    subset_rfl

variable {C : Type u'} [Category.{v} C] [HasCoproducts.{max u₁ u w} C] [Abelian C] (R : C)

/-- **Local homology of the slice off its boundary.** For `I ⊆ J ⊆ B` and a point `y` of
`M = E_(B ∖ I) × Y_IJ` not over `∂X_J`, the relative singular chains of `(M, M ∖ {y})` with
coefficients in `R` are exact in every degree `k ≠ d + dim E_B`. -/
theorem exactAt_singularChainComplex_deformationSlice_of_notMem {I J B : Finset A}
    {hIJ : I ⊆ J} {hJB : J ⊆ B} {y : ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ}
    (hy : y ∉ 𝒜.deformationSliceBoundary hIJ hJB) {k : ℕ}
    (hk : (k : ℤ) ≠ d + ∑ α ∈ B, (Module.finrank ℝ (E α) : ℤ)) :
    ((TopPair.ofSubset ({y}ᶜ : Set (TopCat.of (((α : ↥(B \ I)) → E α) ×
      𝒜.regLocusSlice hIJ)))).singularChainComplex R).ExactAt k :=
  IsManifoldBoundaryPair.exactAt_singularChainComplex_ofSubset_compl_singleton_of_notMem R
    (𝒜.isManifoldBoundaryPair_univ_deformationSlice hIJ hJB) hy hk

/-- **Local homology of the slice at its boundary.** For `I ⊆ J ⊆ B` and a point `y` of
`M = E_(B ∖ I) × Y_IJ` over `∂X_J`, the relative singular chains of `(M, M ∖ {y})` with
coefficients in `R` are acyclic. -/
theorem acyclic_singularChainComplex_deformationSlice_of_mem {I J B : Finset A}
    {hIJ : I ⊆ J} {hJB : J ⊆ B} {y : ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ}
    (hy : y ∈ 𝒜.deformationSliceBoundary hIJ hJB) :
    ((TopPair.ofSubset ({y}ᶜ : Set (TopCat.of (((α : ↥(B \ I)) → E α) ×
      𝒜.regLocusSlice hIJ)))).singularChainComplex R).Acyclic :=
  IsManifoldBoundaryPair.acyclic_singularChainComplex_ofSubset_compl_singleton_of_mem R
    (𝒜.isManifoldBoundaryPair_univ_deformationSlice hIJ hJB) hy

/-- **Local homology of the boundary slice.** For `I ⊆ J ⊆ B` and a point `y` of the boundary
slice `N = deformationSliceBoundary hIJ hJB`, the relative singular chains of `(N, N ∖ {y})` with
coefficients in `R` are exact in every degree `k` with `k + 1 ≠ d + dim E_B`. -/
theorem exactAt_singularChainComplex_deformationSliceBoundary {I J B : Finset A}
    {hIJ : I ⊆ J} {hJB : J ⊆ B} (y : 𝒜.deformationSliceBoundary hIJ hJB) {k : ℕ}
    (hk : (k : ℤ) + 1 ≠ d + ∑ α ∈ B, (Module.finrank ℝ (E α) : ℤ)) :
    ((TopPair.ofSubset ({y}ᶜ : Set (TopCat.of (𝒜.deformationSliceBoundary hIJ hJB)))
      ).singularChainComplex R).ExactAt k :=
  IsManifoldBoundaryPair.exactAt_singularChainComplex_ofSubset_compl_singleton_of_notMem R
    (𝒜.isManifoldBoundaryPair_univ_deformationSliceBoundary hIJ hJB) (notMem_empty y) (by omega)

end TauCeti.ImplicitAtlasWithBoundary

end
