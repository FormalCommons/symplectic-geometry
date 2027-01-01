/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.Slice.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SupportPair.Boundary
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Basic
public import TauCeti.Topology.ImplicitAtlas.Boundary.Shift
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute
import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.Face
import TauCeti.Algebra.Homology.DerivedCategory.MappingCone
import TauCeti.Algebra.Homology.Functor.QuasiIso

/-!
# The partial virtual complexes on the slice `t = 1_I`

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on `X` and `I ⊆ J ⊆ B` finite
sets of indices. The slice of the deformation space at `t = 1_I`
(`TauCeti.ImplicitAtlasWithBoundary.deformationSlice`) is a continuous map
`E_(B ∖ I) × Y_IJ → D_(I,J,B)`, `(e', x) ↦ (e' + s_I(x), 1_I, x)`, out of the product of
`E_(B ∖ I)` with the slice `Y_IJ = regLocusSlice hIJ` of `X_J^reg` over `X_I^reg`. This file
replaces the deformation pairs `(D_(I,J,B), D_(I,J,B) ∖ Z_K)` of the partial virtual complex
`R_IJ` (`TauCeti.ImplicitAtlas.Core.partialVirtualComplex`) by their preimages under the slice,
and maps the complexes so obtained to `R_IJ`.

* **The pairs on the slice.** The supports are the preimages `K ↦ deformationSlice⁻¹ Z_K`
  (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceSupportHom`), which are `{0} × L_K`, with
  `L_K` the points of `regZeroSetSlice hIJ` over `K`
  (`TauCeti.ImplicitAtlasWithBoundary.preimage_deformationSlice_deformationSupport`). The pairs
  `(E_(B ∖ I) × Y_IJ, E_(B ∖ I) × Y_IJ ∖ {0} × L_K)` form a K-presheaf of pairs with the action
  `TauCeti.ImplicitAtlasWithBoundary.deformationSliceMulAction` of `Γ_B`, Tau Ceti's pairs along an
  equivariant family of supports
  (`TauCeti.ImplicitAtlasWithBoundary.deformationSlicePairPresheaf`), and the slice maps them to
  the deformation pairs (`TauCeti.ImplicitAtlasWithBoundary.deformationSlicePairHom`), an instance
  of the map of pairs along supports `TauCeti.ImplicitAtlas.supportPairPresheafHom` induced by
  the equivariant slice (`TauCeti.ImplicitAtlasWithBoundary.deformationSlice_smul`).
  On a Hausdorff `X`, each component of `deformationSlicePairHom` induces a quasi-isomorphism of
  relative singular chains with coefficients in any module
  (`quasiIso_singularChainComplexMap_ofSubsetMap_deformationSlice`,
  from `TauCeti.ImplicitAtlasWithBoundary.quasiIso_singularChainComplexMap_deformationSlice` in
  `SymplecticGeometry/Topology/ImplicitAtlas/DeformationSpace/Face.lean`).
* **The partial slice complex.** Its invariant relative chains with coefficients in
  `o_(E_B)^∨`, in the cochain degrees `d + m_B - •` of `R_IJ`, form the K-presheaf of cochain
  complexes `TauCeti.ImplicitAtlasWithBoundary.partialVirtualSliceComplex`, and the slice induces
  the map `TauCeti.ImplicitAtlasWithBoundary.partialVirtualSliceComplexHom` to `R_IJ`. Being
  built from `TauCeti.ImplicitAtlas.supportPairPresheaf`, the partial slice complex is, for the
  action `deformationSliceMulAction`, a retract of the relative chains along the supports by Tau
  Ceti's `TauCeti.ImplicitAtlas.supportPairInvariantChainsRetract`.
* **The local quasi-isomorphism.** On a Hausdorff `X`, when the orders of the groups `Γ_α` are
  units of `k`, every component of `partialVirtualSliceComplexHom` is a quasi-isomorphism
  (`TauCeti.ImplicitAtlasWithBoundary.quasiIso_partialVirtualSliceComplexHom_app`): the slice is
  one on all relative chains, and averaging over `Γ_B` passes this to the invariant chains
  (`TauCeti.ImplicitAtlas.quasiIso_invariantChainsFunctor_map_supportPairPresheafHom_app`).
* **The boundary slice.** On the boundary slice `N ⊆ E_(B ∖ I) × Y_IJ` of the points over `∂X_J`
  (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceBoundary`), the supports
  `N ∩ deformationSlice⁻¹ Z_K` (`SymplecticGeometry.relativeConeSupportOf`) give the pairs
  `TauCeti.ImplicitAtlasWithBoundary.deformationSliceBoundaryPairPresheaf`, so that before taking
  invariants their chains are the first term of the library's
  `SymplecticGeometry.relativeConeKPresheafOf` for `N`. They include into the pairs on the slice
  (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceBoundaryPairInclusion`), and the slice maps
  them to the physical boundary pairs
  (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceBoundaryPairHom`), compatibly with the
  inclusions into the deformation pairs
  (`deformationSliceBoundaryPairInclusion_comp_deformationSlicePairHom`). Their invariant chains
  form the boundary slice complex
  (`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialSliceComplex`), with its inclusion into the
  partial slice complex and its map to Tau Ceti's boundary partial complex
  `TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplex`.
* **The absolute partial slice complex**
  (`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualSliceComplex`) is the mapping cone of
  the inclusion of the boundary slice chains, as Tau Ceti's
  `TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplex` is that of the boundary chains,
  and the two slice maps give the map of mapping cones
  `TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualSliceComplexHom` to it.
* **The absolute local quasi-isomorphism.** On a Hausdorff `X`, when the orders of the groups
  `Γ_α` are units of `k`, every component of `absolutePartialVirtualSliceComplexHom` is a
  quasi-isomorphism
  (`TauCeti.ImplicitAtlasWithBoundary.quasiIso_absolutePartialVirtualSliceComplexHom_app`). On the
  boundary slice, the slice is the slice of the boundary atlas
  (`restrictMapsTo_deformationSlice_comp_deformationSliceBoundaryHomeomorph`), so it is a
  quasi-isomorphism of relative chains onto the physical boundary pairs
  (`quasiIso_singularChainComplexMap_ofSubsetMap_restrictMapsTo_deformationSlice`, from
  `TauCeti.ImplicitAtlas.quasiIso_singularChainComplexMap_deformationSlice`) and, by averaging, of
  invariant chains (`quasiIso_boundaryPartialSliceComplexHom_app`). The five lemma for mapping
  cones (`CochainComplex.mappingCone.quasiIso_map`) then gives the absolute form.
* **The projections onto the boundary terms.** `absolutePartialVirtualSliceComplexHom` followed
  by Tau Ceti's `TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplexToBoundary` is the
  negative first projection (Mathlib's `mor₃`) of the absolute partial slice complex onto its
  shifted boundary term followed by the shifted boundary slice map and the inverse of Tau Ceti's
  comparison `boundaryPartialVirtualComplexShiftIso`
  (`absolutePartialVirtualSliceComplexHom_comp_absolutePartialVirtualComplexToBoundary`); in the
  notation of the design, whose `π_IJ` uses the positive first projection, Tau Ceti's projection
  followed by that inverse gives `-π_IJ`. On a Hausdorff `X`, when the orders of the groups
  `Γ_α` are units of `k`, that map on the boundary terms is a quasi-isomorphism at every compact
  set (`quasiIso_boundaryPartialSliceComplexHom_app_shift_comp`).
* **The retract of the relative cone.** When the orders of the groups `Γ_α` are units of `k`,
  the absolute partial slice complex is a retract of the library's relative cone
  `SymplecticGeometry.relativeConeKPresheafOf` for `N ⊆ E_(B ∖ I) × Y_IJ`, the supports
  `{0} × L_K`, the degree `d + m_B` and the coefficients `o_(E_B)^∨`
  (`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualSliceComplexRetract`), as a
  K-presheaf, so that the library's results on that cone apply to it. Tau Ceti's retracts
  `TauCeti.ImplicitAtlas.supportPairInvariantChainsRetract` of the invariant chains of `N` and of
  `E_(B ∖ I) × Y_IJ` commute with the inclusion of `N`, which makes the inclusion of the boundary
  slice chains a retract of arrows of the first map of the cone
  (`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialSliceComplexInclusionRetractArrow`), and
  mapping cones carry retracts of arrows to retracts
  (`CategoryTheory.NatTrans.mappingConeFunctorRetract`).

The file follows, declaration by declaration, the boundary partial complexes of Tau Ceti's
`TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute`, in the namespace
`TauCeti.ImplicitAtlasWithBoundary`, with the slice in place of the inclusion of the physical
boundary: `deformationSliceSupportHom` and its lemmas adapt `boundarySupportHom`,
`mapsTo_smul_compl_boundarySupportHom` and `mapsTo_val_compl_boundarySupportHom`;
`deformationSlicePairPresheaf` adapts `boundaryPairPresheaf`; `deformationSlicePairHom` adapts
`boundaryPairInclusion`; `partialVirtualSliceComplex` with its `_def`, `_obj` and `_map` lemmas
adapts `boundaryPartialComplex` with its own; and `partialVirtualSliceComplexHom` with its `_app`
lemma adapts `boundaryPartialComplexInclusion`. On the boundary slice,
`deformationSliceBoundaryPairPresheaf` and `deformationSliceBoundaryPairInclusion` adapt
`boundaryPairPresheaf` and `boundaryPairInclusion` again, with the boundary slice in place of
the physical boundary; `boundaryPartialSliceComplex` and `boundaryPartialSliceComplexInclusion`
adapt `boundaryPartialComplex` and `boundaryPartialComplexInclusion`;
`boundaryPartialSliceComplexInclusion_comp_partialVirtualSliceComplexHom` follows
`boundaryPartialComplexInclusion_comp_partialVirtualComplexMap`; and
`absolutePartialVirtualSliceComplex` with its `_obj` and `_map` lemmas adapts
`absolutePartialVirtualComplex` with its own.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.2.5
  (the partial virtual complexes) and Section 4.3 (their local computation).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Module Set

universe u

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core
open SymplecticGeometry (relativeConeSupportOf relativeConeSupportOf_apply
  mapsTo_smul_compl_relativeConeSupportOf mapsTo_subtypeVal_compl_relativeConeSupportOf
  relativeConeInclusion relativeConeInclusion_def relativeConeKPresheafOf)

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

variable {𝒜}

/-! ### The pairs on the slice -/

variable (𝒜) in
/-- **The supports on the slice**: the preimage `deformationSlice⁻¹ Z_K ⊆ E_(B ∖ I) × Y_IJ` of the
support `Z_K ⊆ D_(I,J,B)` of a compact set `K ⊆ X`, as a monotone function of `K`. It is
`{0} × L_K` (`preimage_deformationSlice_deformationSupport`). -/
-- The body is exposed so that the values are definitionally the preimages of the supports: the
-- map of pairs `deformationSlicePairHom`, out of the pairs they define, typechecks only then.
@[expose]
def deformationSliceSupportHom {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    Compacts (TopCat.of X) →o Set (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) :=
  (OrderHom.ofClass (CompleteLatticeHom.setPreimage (𝒜.deformationSlice hIJ hJB))).comp
    (𝒜.deformationSupportHom I hJB)

@[simp]
theorem deformationSliceSupportHom_apply {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : Compacts (TopCat.of X)) :
    𝒜.deformationSliceSupportHom hIJ hJB K =
      𝒜.deformationSlice hIJ hJB ⁻¹' 𝒜.deformationSupport I hJB K :=
  (rfl)

/-- The supports on the slice have complements invariant under `Γ_B`, as the slice is equivariant
and the supports `Z_K` have invariant complements. -/
theorem mapsTo_smul_compl_deformationSliceSupportHom {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (g : (α : B) → Γ α) (K : Compacts (TopCat.of X)) :
    letI := 𝒜.deformationSliceMulAction hIJ hJB
    MapsTo (g • ·)
      (𝒜.deformationSliceSupportHom hIJ hJB K)ᶜ (𝒜.deformationSliceSupportHom hIJ hJB K)ᶜ := by
  rw [deformationSliceSupportHom_apply, ← preimage_compl, ← deformationSupportHom_apply]
  exact Function.Semiconj.mapsTo_preimage (fun q ↦ deformationSlice_smul g q)
    (𝒜.mapsTo_smul_compl_deformationSupportHom I hJB g K)

/-- The slice maps the complement of `deformationSlice⁻¹ Z_K` into the complement of `Z_K`. -/
theorem mapsTo_deformationSlice_compl_deformationSliceSupportHom {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) (K : Compacts (TopCat.of X)) :
    MapsTo (𝒜.deformationSlice hIJ hJB) (𝒜.deformationSliceSupportHom hIJ hJB K)ᶜ
      (𝒜.deformationSupport I hJB K)ᶜ :=
  fun _ hq ↦ hq

variable (𝒜) in
/-- **The pairs on the slice** `(E_(B ∖ I) × Y_IJ, E_(B ∖ I) × Y_IJ ∖ {0} × L_K)`, with the action
`deformationSliceMulAction` of `Γ_B`, as a contravariant functor of the compact set `K ⊆ X` whose
restrictions are induced by the identity: Tau Ceti's pairs along the invariant family of supports
`deformationSliceSupportHom`. -/
-- The body is exposed so that the values are definitionally the pairs on the slice: the map of
-- pairs `deformationSlicePairHom`, out of them, typechecks only then.
@[expose]
def deformationSlicePairPresheaf {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    (Compacts (TopCat.of X))ᵒᵖ ⥤ (SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}) :=
  letI := 𝒜.deformationSliceMulAction hIJ hJB
  haveI := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
  supportPairPresheaf _ (𝒜.deformationSliceSupportHom hIJ hJB)
    (𝒜.mapsTo_smul_compl_deformationSliceSupportHom hIJ hJB)

/-- The pairs on the slice are Tau Ceti's pairs along the supports `deformationSliceSupportHom`,
for the action `deformationSliceMulAction`. -/
theorem deformationSlicePairPresheaf_def {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.deformationSlicePairPresheaf hIJ hJB =
      letI := 𝒜.deformationSliceMulAction hIJ hJB
      haveI := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
      supportPairPresheaf _ (𝒜.deformationSliceSupportHom hIJ hJB)
        (𝒜.mapsTo_smul_compl_deformationSliceSupportHom hIJ hJB) :=
  (rfl)

/-- The pair on the slice of a compact set `K` is
`(E_(B ∖ I) × Y_IJ, E_(B ∖ I) × Y_IJ ∖ deformationSlice⁻¹ Z_K)`. -/
@[simp]
theorem deformationSlicePairPresheaf_obj_obj {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : B) → Γ α)) :
    ((𝒜.deformationSlicePairPresheaf hIJ hJB).obj K).obj Y =
      TopPair.ofSubset (X := TopCat.of (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ))
        (𝒜.deformationSliceSupportHom hIJ hJB K.unop)ᶜ :=
  (rfl)

/-- An element `g` of `Γ_B` acts on the pair on the slice of a compact set `K` by the map of pairs
induced by `q ↦ g • q`, for the action `deformationSliceMulAction` on `E_(B ∖ I) × Y_IJ`. -/
theorem deformationSlicePairPresheaf_obj_map {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) (g : (α : B) → Γ α) :
    ((𝒜.deformationSlicePairPresheaf hIJ hJB).obj K).map
        (X := SingleObj.star _) (Y := SingleObj.star _) g =
      letI := 𝒜.deformationSliceMulAction hIJ hJB
      haveI := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
      TopPair.ofSubsetMap
        (TopCat.ofHom (X := TopCat.of (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ))
          ⟨(g • ·), continuous_const_smul g⟩)
        (𝒜.mapsTo_smul_compl_deformationSliceSupportHom hIJ hJB g K.unop) :=
  (rfl)

/-- The restrictions of the pairs on the slice are induced by the identity of
`E_(B ∖ I) × Y_IJ`. -/
theorem deformationSlicePairPresheaf_map_app {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {K L : (Compacts (TopCat.of X))ᵒᵖ} (h : K ⟶ L) (Y : SingleObj ((α : B) → Γ α)) :
    ((𝒜.deformationSlicePairPresheaf hIJ hJB).map h).app Y =
      TopPair.ofSubsetMap (𝟙 (TopCat.of (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ)))
        (compl_subset_compl.2 ((𝒜.deformationSliceSupportHom hIJ hJB).monotone
          (leOfHom h.unop))) :=
  (rfl)

variable (𝒜) in
/-- **The slice as a map of pairs.** The slice `E_(B ∖ I) × Y_IJ → D_(I,J,B)` at `t = 1_I` is an
equivariant map of pairs `(E_(B ∖ I) × Y_IJ, E_(B ∖ I) × Y_IJ ∖ {0} × L_K) ⟶
(D_(I,J,B), D_(I,J,B) ∖ Z_K)`, natural in the compact set `K`. -/
def deformationSlicePairHom {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.deformationSlicePairPresheaf hIJ hJB ⟶ 𝒜.deformationPairPresheaf I hJB :=
  letI := 𝒜.deformationSliceMulAction hIJ hJB
  haveI := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
  supportPairPresheafHom (𝒜.deformationSlice hIJ hJB) deformationSlice_smul
    (mapsTo_deformationSlice_compl_deformationSliceSupportHom hIJ hJB)

/-- The slice as a map of pairs is Tau Ceti's map of pairs along supports induced by the
equivariant slice `deformationSlice`. -/
theorem deformationSlicePairHom_def {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.deformationSlicePairHom hIJ hJB =
      letI := 𝒜.deformationSliceMulAction hIJ hJB
      haveI := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
      supportPairPresheafHom (𝒜.deformationSlice hIJ hJB) deformationSlice_smul
        (mapsTo_deformationSlice_compl_deformationSliceSupportHom hIJ hJB) :=
  (rfl)

/-- The components of the slice as a map of pairs are the maps of pairs induced by the slice. -/
theorem deformationSlicePairHom_app_app {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : B) → Γ α)) :
    ((𝒜.deformationSlicePairHom hIJ hJB).app K).app Y =
      TopPair.ofSubsetMap (TopCat.ofHom (𝒜.deformationSlice hIJ hJB))
        (mapsTo_deformationSlice_compl_deformationSliceSupportHom hIJ hJB K.unop) :=
  letI := 𝒜.deformationSliceMulAction hIJ hJB
  haveI := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
  supportPairPresheafHom_app_app ..

/-- The slice as a map of pairs is the slice `deformationSlice`. -/
@[simp]
theorem deformationSlicePairHom_app_app_fst_apply {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : B) → Γ α))
    (q : ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) :
    -- Stated in the type of the right side: the ambient space of the target pair is that type
    -- only by definition, so `simp` could not close the `a = a` left after the rewrite.
    Eq (α := 𝒜.deformationSpace I hJB)
      (TopPair.Hom.fst (((𝒜.deformationSlicePairHom hIJ hJB).app K).app Y) q)
      (𝒜.deformationSlice hIJ hJB q) :=
  letI := 𝒜.deformationSliceMulAction hIJ hJB
  haveI := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
  supportPairPresheafHom_app_app_fst_apply ..

/-- **The slice is a quasi-isomorphism onto the deformation pairs.** On a Hausdorff `X`, for every
compact `K ⊆ X`, the slice at `t = 1_I`, as the map of pairs
`(E_(B ∖ I) × Y_IJ, E_(B ∖ I) × Y_IJ ∖ {0} × L_K) ⟶ (D_(I,J,B), D_(I,J,B) ∖ Z_K)` (the components
of `deformationSlicePairHom`, by `deformationSlicePairHom_app_app`), induces a quasi-isomorphism
of relative singular chain complexes with coefficients in any module `N`. -/
theorem quasiIso_singularChainComplexMap_ofSubsetMap_deformationSlice [T2Space X] {Λ : Type u}
    [Ring Λ] (N : ModuleCat.{u} Λ) {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : Compacts (TopCat.of X)) :
    QuasiIso (TopPair.singularChainComplexMap (TopPair.ofSubsetMap
      (TopCat.ofHom (𝒜.deformationSlice hIJ hJB))
      (mapsTo_deformationSlice_compl_deformationSliceSupportHom hIJ hJB K)) N) :=
  -- `deformationSliceSupportHom` is exposed, so its value at `K` is the preimage of `Z_K`.
  quasiIso_singularChainComplexMap_deformationSlice N hIJ hJB K.isCompact.isClosed


/-! ### The pairs on the boundary slice -/

variable (𝒜) in
/-- **The pairs on the boundary slice** `(N, N ∖ {0} × L_K)`, for the boundary slice
`N ⊆ E_(B ∖ I) × Y_IJ` of the points over `∂X_J`, with the action
`deformationSliceBoundaryMulAction` of `Γ_B`, as a contravariant functor of the compact set
`K ⊆ X` whose restrictions are induced by the identity: Tau Ceti's pairs along the invariant
family of supports `N ∩ deformationSlice⁻¹ Z_K`. -/
-- The body is exposed so that the values are definitionally the pairs on the boundary slice: the
-- maps of pairs out of them typecheck only then.
@[expose]
def deformationSliceBoundaryPairPresheaf {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    (Compacts (TopCat.of X))ᵒᵖ ⥤ (SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}) :=
  letI := 𝒜.deformationSliceMulAction hIJ hJB
  letI := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
  haveI := 𝒜.continuousConstSMul_deformationSliceBoundaryMulAction hIJ hJB
  supportPairPresheaf _
    (relativeConeSupportOf (𝒜.deformationSliceBoundary hIJ hJB)
      (𝒜.deformationSliceSupportHom hIJ hJB))
    (fun g K ↦ mapsTo_smul_compl_relativeConeSupportOf
      coe_deformationSliceBoundaryMulAction_smul
      (mapsTo_smul_compl_deformationSliceSupportHom hIJ hJB g K))

/-- The pairs on the boundary slice are Tau Ceti's pairs along the supports
`relativeConeSupportOf N (deformationSliceSupportHom hIJ hJB)`, for the action
`deformationSliceBoundaryMulAction`. -/
theorem deformationSliceBoundaryPairPresheaf_def {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB =
      letI := 𝒜.deformationSliceMulAction hIJ hJB
      letI := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
      haveI := 𝒜.continuousConstSMul_deformationSliceBoundaryMulAction hIJ hJB
      supportPairPresheaf _
        (relativeConeSupportOf (𝒜.deformationSliceBoundary hIJ hJB)
          (𝒜.deformationSliceSupportHom hIJ hJB))
        (fun g K ↦ mapsTo_smul_compl_relativeConeSupportOf
          coe_deformationSliceBoundaryMulAction_smul
          (mapsTo_smul_compl_deformationSliceSupportHom hIJ hJB g K)) :=
  (rfl)

/-- The pair on the boundary slice `N` of a compact set `K` is
`(N, N ∖ deformationSlice⁻¹ Z_K)`. -/
@[simp]
theorem deformationSliceBoundaryPairPresheaf_obj_obj {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : B) → Γ α)) :
    ((𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB).obj K).obj Y =
      TopPair.ofSubset (X := TopCat.of (𝒜.deformationSliceBoundary hIJ hJB))
        (relativeConeSupportOf (𝒜.deformationSliceBoundary hIJ hJB)
          (𝒜.deformationSliceSupportHom hIJ hJB) K.unop)ᶜ :=
  (rfl)

/-- The restrictions of the pairs on the boundary slice `N` are induced by the identity of `N`. -/
theorem deformationSliceBoundaryPairPresheaf_map_app {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {K L : (Compacts (TopCat.of X))ᵒᵖ} (h : K ⟶ L)
    (Y : SingleObj ((α : B) → Γ α)) :
    ((𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB).map h).app Y =
      TopPair.ofSubsetMap (𝟙 (TopCat.of (𝒜.deformationSliceBoundary hIJ hJB)))
        (compl_subset_compl.2 ((relativeConeSupportOf (𝒜.deformationSliceBoundary hIJ hJB)
          (𝒜.deformationSliceSupportHom hIJ hJB)).monotone (leOfHom h.unop))) :=
  (rfl)

variable (𝒜) in
/-- **The inclusion of the pairs on the boundary slice** in the pairs on the slice: the inclusion
of the boundary slice `N` in `E_(B ∖ I) × Y_IJ` is an equivariant map of pairs
`(N, N ∖ {0} × L_K) ⟶ (E_(B ∖ I) × Y_IJ, E_(B ∖ I) × Y_IJ ∖ {0} × L_K)`, natural in the compact
set `K`. -/
def deformationSliceBoundaryPairInclusion {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB ⟶ 𝒜.deformationSlicePairPresheaf hIJ hJB :=
  letI := 𝒜.deformationSliceMulAction hIJ hJB
  haveI := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
  letI := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
  haveI := 𝒜.continuousConstSMul_deformationSliceBoundaryMulAction hIJ hJB
  supportPairPresheafHom ⟨Subtype.val, continuous_subtypeVal⟩
    coe_deformationSliceBoundaryMulAction_smul
    mapsTo_subtypeVal_compl_relativeConeSupportOf

/-- The inclusion of the pairs on the boundary slice is Tau Ceti's map of pairs along supports
induced by the inclusion of the boundary slice. -/
theorem deformationSliceBoundaryPairInclusion_def {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) :
    𝒜.deformationSliceBoundaryPairInclusion hIJ hJB =
      letI := 𝒜.deformationSliceMulAction hIJ hJB
      haveI := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
      letI := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
      haveI := 𝒜.continuousConstSMul_deformationSliceBoundaryMulAction hIJ hJB
      supportPairPresheafHom ⟨Subtype.val, continuous_subtypeVal⟩
        coe_deformationSliceBoundaryMulAction_smul
        mapsTo_subtypeVal_compl_relativeConeSupportOf :=
  (rfl)

/-- The components of the inclusion of the pairs on the boundary slice are the maps of pairs
induced by the inclusion of the boundary slice. -/
theorem deformationSliceBoundaryPairInclusion_app_app {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : B) → Γ α)) :
    ((𝒜.deformationSliceBoundaryPairInclusion hIJ hJB).app K).app Y =
      TopPair.ofSubsetMap (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
        (mapsTo_subtypeVal_compl_relativeConeSupportOf K.unop) :=
  letI := 𝒜.deformationSliceMulAction hIJ hJB
  haveI := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
  letI := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
  haveI := 𝒜.continuousConstSMul_deformationSliceBoundaryMulAction hIJ hJB
  supportPairPresheafHom_app_app ..

/-- The inclusion of the pairs on the boundary slice is the inclusion of the boundary slice. -/
@[simp]
theorem deformationSliceBoundaryPairInclusion_app_app_fst_apply {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : B) → Γ α))
    (q : 𝒜.deformationSliceBoundary hIJ hJB) :
    -- Stated in the type of the right side: the ambient space of the target pair is that type
    -- only by definition, so `simp` could not close the `a = a` left after the rewrite.
    Eq (α := ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ)
      (TopPair.Hom.fst (((𝒜.deformationSliceBoundaryPairInclusion hIJ hJB).app K).app Y) q)
      q.val :=
  letI := 𝒜.deformationSliceMulAction hIJ hJB
  haveI := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
  letI := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
  haveI := 𝒜.continuousConstSMul_deformationSliceBoundaryMulAction hIJ hJB
  supportPairPresheafHom_app_app_fst_apply ..

/-- The slice restricted to the boundary slice `N`, with values in the physical boundary
`∂ₓD_(I,J,B)`, maps the complement of `N ∩ deformationSlice⁻¹ Z_K` into the complement of
`Z_K ∩ ∂ₓD_(I,J,B)`. -/
theorem mapsTo_restrictMapsTo_deformationSlice_compl_relativeConeSupportOf {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) (K : Compacts (TopCat.of X)) :
    MapsTo ((𝒜.deformationSlice hIJ hJB).restrictMapsTo
        (𝒜.mapsTo_deformationSlice_deformationSliceBoundary hIJ hJB))
      (relativeConeSupportOf (𝒜.deformationSliceBoundary hIJ hJB)
        (𝒜.deformationSliceSupportHom hIJ hJB) K)ᶜ
      (𝒜.boundarySupportHom I hJB K)ᶜ :=
  fun _ hq ↦ by
    rwa [mem_compl_iff, relativeConeSupportOf_apply, mem_preimage, deformationSliceSupportHom_apply,
      mem_preimage, ← ContinuousMap.coe_restrictMapsTo_apply _
        (𝒜.mapsTo_deformationSlice_deformationSliceBoundary hIJ hJB), ← mem_preimage,
      ← boundarySupportHom_apply] at hq

variable (𝒜) in
/-- **The slice as a map of pairs on the boundary slice.** The slice restricted to the boundary
slice `N`, with values in the physical boundary `∂ₓD_(I,J,B)`, is an equivariant map of pairs
`(N, N ∖ {0} × L_K) ⟶ (∂ₓD, ∂ₓD ∖ Z_K)`, natural in the compact set `K`. -/
def deformationSliceBoundaryPairHom {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB ⟶ 𝒜.boundaryPairPresheaf I hJB :=
  letI := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
  haveI := 𝒜.continuousConstSMul_deformationSliceBoundaryMulAction hIJ hJB
  supportPairPresheafHom ((𝒜.deformationSlice hIJ hJB).restrictMapsTo
      (𝒜.mapsTo_deformationSlice_deformationSliceBoundary hIJ hJB))
    restrictMapsTo_deformationSlice_smul
    (mapsTo_restrictMapsTo_deformationSlice_compl_relativeConeSupportOf hIJ hJB)

/-- The slice as a map of pairs on the boundary slice is Tau Ceti's map of pairs along supports
induced by the restriction of the slice. -/
theorem deformationSliceBoundaryPairHom_def {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.deformationSliceBoundaryPairHom hIJ hJB =
      letI := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
      haveI := 𝒜.continuousConstSMul_deformationSliceBoundaryMulAction hIJ hJB
      supportPairPresheafHom ((𝒜.deformationSlice hIJ hJB).restrictMapsTo
          (𝒜.mapsTo_deformationSlice_deformationSliceBoundary hIJ hJB))
        restrictMapsTo_deformationSlice_smul
        (mapsTo_restrictMapsTo_deformationSlice_compl_relativeConeSupportOf hIJ hJB) :=
  (rfl)

/-- The components of the slice as a map of pairs on the boundary slice are the maps of pairs
induced by the restriction of the slice. -/
theorem deformationSliceBoundaryPairHom_app_app {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : B) → Γ α)) :
    ((𝒜.deformationSliceBoundaryPairHom hIJ hJB).app K).app Y =
      TopPair.ofSubsetMap (TopCat.ofHom ((𝒜.deformationSlice hIJ hJB).restrictMapsTo
          (𝒜.mapsTo_deformationSlice_deformationSliceBoundary hIJ hJB)))
        (mapsTo_restrictMapsTo_deformationSlice_compl_relativeConeSupportOf hIJ hJB K.unop) :=
  letI := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
  haveI := 𝒜.continuousConstSMul_deformationSliceBoundaryMulAction hIJ hJB
  supportPairPresheafHom_app_app ..

/-- The slice as a map of pairs on the boundary slice is the restriction of the slice. -/
@[simp]
theorem deformationSliceBoundaryPairHom_app_app_fst_apply {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : B) → Γ α))
    (q : 𝒜.deformationSliceBoundary hIJ hJB) :
    -- Stated in the type of the right side: the ambient space of the target pair is that type
    -- only by definition, so `simp` could not close the `a = a` left after the rewrite.
    Eq (α := 𝒜.deformationBoundary I hJB)
      (TopPair.Hom.fst (((𝒜.deformationSliceBoundaryPairHom hIJ hJB).app K).app Y) q)
      ((𝒜.deformationSlice hIJ hJB).restrictMapsTo
        (𝒜.mapsTo_deformationSlice_deformationSliceBoundary hIJ hJB) q) :=
  letI := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
  haveI := 𝒜.continuousConstSMul_deformationSliceBoundaryMulAction hIJ hJB
  supportPairPresheafHom_app_app_fst_apply ..

/-- **The slice commutes with the inclusions of the boundaries.** The inclusion of the pairs on
the boundary slice followed by the slice as a map of pairs is the slice on the boundary slice
followed by the inclusion of the physical boundary pairs: both are the slice
`(N, N ∖ {0} × L_K) ⟶ (D_(I,J,B), D_(I,J,B) ∖ Z_K)`. -/
@[reassoc]
theorem deformationSliceBoundaryPairInclusion_comp_deformationSlicePairHom {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.deformationSliceBoundaryPairInclusion hIJ hJB ≫ 𝒜.deformationSlicePairHom hIJ hJB =
      𝒜.deformationSliceBoundaryPairHom hIJ hJB ≫ 𝒜.boundaryPairInclusion I hJB := by
  rw [deformationSliceBoundaryPairInclusion_def, deformationSlicePairHom_def,
    deformationSliceBoundaryPairHom_def, boundaryPairInclusion_eq_supportPairPresheafHom]
  let := 𝒜.deformationSliceMulAction hIJ hJB
  have := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
  let := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
  have := 𝒜.continuousConstSMul_deformationSliceBoundaryMulAction hIJ hJB
  -- Both sides are induced by the slice on the boundary slice.
  refine (supportPairPresheafHom_comp_supportPairPresheafHom_of_comp_eq
    (ContinuousMap.ext fun q ↦ ?_)).trans supportPairPresheafHom_comp_supportPairPresheafHom.symm
  exact (ContinuousMap.coe_restrictMapsTo_apply _
    (𝒜.mapsTo_deformationSlice_deformationSliceBoundary hIJ hJB) q).symm

/-- **The slice is a quasi-isomorphism onto the physical boundary pairs.** On a Hausdorff `X`, for
every compact `K ⊆ X`, the slice restricted to the boundary slice `N`, as the map of pairs
`(N, N ∖ {0} × L_K) ⟶ (∂ₓD, ∂ₓD ∖ Z_K)` (the components of `deformationSliceBoundaryPairHom`, by
`deformationSliceBoundaryPairHom_app_app`), induces a quasi-isomorphism of relative singular chain
complexes with coefficients in any module `R`. Through the homeomorphisms
`deformationSliceBoundaryHomeomorph` and `deformationBoundaryHomeomorph`, it is the slice of the
boundary atlas (`restrictMapsTo_deformationSlice_comp_deformationSliceBoundaryHomeomorph`), which
is one by `TauCeti.ImplicitAtlas.quasiIso_singularChainComplexMap_deformationSlice`. -/
theorem quasiIso_singularChainComplexMap_ofSubsetMap_restrictMapsTo_deformationSlice [T2Space X]
    {Λ : Type u} [Ring Λ] (R : ModuleCat.{u} Λ) {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : Compacts (TopCat.of X)) :
    QuasiIso (TopPair.singularChainComplexMap (TopPair.ofSubsetMap
      (TopCat.ofHom ((𝒜.deformationSlice hIJ hJB).restrictMapsTo
        (𝒜.mapsTo_deformationSlice_deformationSliceBoundary hIJ hJB)))
      (mapsTo_restrictMapsTo_deformationSlice_compl_relativeConeSupportOf hIJ hJB K)) R) := by
  set Φ := 𝒜.deformationBoundaryHomeomorph I hJB
  set h := 𝒜.deformationSliceBoundaryHomeomorph hIJ hJB
  have hK : IsClosed (Subtype.val ⁻¹' (K : Set X) : Set bd) :=
    K.isCompact.isClosed.preimage continuous_subtypeVal
  -- `Φ` and `h` are homeomorphisms of pairs, for the supports of `K ∩ ∂X` in the boundary atlas.
  have hΦ : ∀ p, p ∈ (𝒜.boundaryAtlas.deformationSupport I hJB (Subtype.val ⁻¹' K))ᶜ ↔
      Φ p ∈ (𝒜.boundarySupportHom I hJB K)ᶜ := fun p ↦ by
    rw [mem_compl_iff, mem_compl_iff, boundarySupportHom_apply, mem_preimage,
      val_deformationBoundaryHomeomorph, deformationBoundaryInclusion_mem_deformationSupport_iff]
  have hh : ∀ q, q ∈ (𝒜.boundaryAtlas.deformationSlice hIJ hJB ⁻¹'
        𝒜.boundaryAtlas.deformationSupport I hJB (Subtype.val ⁻¹' K))ᶜ ↔
      h q ∈ (relativeConeSupportOf (𝒜.deformationSliceBoundary hIJ hJB)
        (𝒜.deformationSliceSupportHom hIJ hJB) K)ᶜ := fun q ↦ by
    rw [mem_compl_iff, mem_compl_iff, relativeConeSupportOf_apply, mem_preimage, mem_preimage,
      deformationSliceSupportHom_apply, mem_preimage, coe_deformationSliceBoundaryHomeomorph_apply,
      ← coe_deformationBoundaryHomeomorph_boundaryAtlas_deformationSlice,
      val_deformationBoundaryHomeomorph, deformationBoundaryInclusion_mem_deformationSupport_iff]
  -- Through them, the slice on the boundary slice is the slice of the boundary atlas.
  have hsq := TopPair.ofSubsetMap_comp_ofSubsetMap_eq
    (g := TopCat.ofHom h.toContinuousMap) (hB := fun q ↦ (hh q).1)
    (g' := TopCat.ofHom ((𝒜.deformationSlice hIJ hJB).restrictMapsTo
        (𝒜.mapsTo_deformationSlice_deformationSliceBoundary hIJ hJB)))
    (hB' := mapsTo_restrictMapsTo_deformationSlice_compl_relativeConeSupportOf hIJ hJB K)
    (a' := TopCat.ofHom (𝒜.boundaryAtlas.deformationSlice hIJ hJB)) (fun _ hq ↦ hq)
    (b' := TopCat.ofHom Φ.toContinuousMap) (fun p ↦ (hΦ p).1)
    (by rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
      restrictMapsTo_deformationSlice_comp_deformationSliceBoundaryHomeomorph])
  rw [← TopPair.ofSubsetIso_hom (X := TopCat.of _) (Y := TopCat.of _) h hh,
    ← TopPair.ofSubsetIso_hom (X := TopCat.of _) (Y := TopCat.of _) Φ hΦ] at hsq
  exact (TopPair.quasiIso_singularChainComplexMap_iff_of_comp_eq R _ _ _ _ hsq.symm).1
    (ImplicitAtlas.quasiIso_singularChainComplexMap_deformationSlice
      (𝒜 := 𝒜.boundaryAtlas) R hIJ hJB hK)

/-! ### The partial slice complex -/

section Complexes

variable (k : Type u) [CommRing k]

variable (𝒜) in
/-- **The partial slice complex** of an implicit atlas with boundary of virtual dimension `d`, for
`I ⊆ J ⊆ B`: the K-presheaf of cochain complexes on `X` whose value on a compact set `K` is
`C_(d + m_B - •)(E_(B ∖ I) × Y_IJ, E_(B ∖ I) × Y_IJ ∖ {0} × L_K; o_(E_B)^∨)^(Γ_B)`, the invariant
relative chains of the pair on the slice, with the coefficients and in the cochain degrees of the
partial virtual complex `TauCeti.ImplicitAtlas.Core.partialVirtualComplex`. -/
-- The body is exposed so that the values are definitionally the extended chain complexes: the
-- statement of `partialVirtualSliceComplexHom_app`, a map between values, typechecks only then.
@[expose]
def partialVirtualSliceComplex {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X) :=
  𝒜.deformationSlicePairPresheaf hIJ hJB ⋙
    invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))

/-- The partial slice complex is the invariant chains of the pairs on the slice. -/
theorem partialVirtualSliceComplex_def {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.partialVirtualSliceComplex k hIJ hJB =
      𝒜.deformationSlicePairPresheaf hIJ hJB ⋙
        invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) :=
  (rfl)

/-- The value of the partial slice complex on a compact set `K` is the complex of invariant
relative chains of the pair on the slice of `K`, the limit of the diagonal action of `Γ_B`, in
cochain degrees `d + m_B - •`, as in `TauCeti.ImplicitAtlas.Core.partialVirtualComplex_obj`. -/
@[simp]
theorem partialVirtualSliceComplex_obj {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.partialVirtualSliceComplex k hIJ hJB).obj K = (limit (TopPair.diagonalChainAction
      (partialVirtualCoefficients ρ k B) ((𝒜.deformationSlicePairPresheaf hIJ hJB).obj K))).extend
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  (rfl)

/-- The restrictions of the partial slice complex are induced by the restrictions of the pairs on
the slice. -/
theorem partialVirtualSliceComplex_map {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {K L : (Compacts (TopCat.of X))ᵒᵖ} (h : K ⟶ L) :
    (𝒜.partialVirtualSliceComplex k hIJ hJB).map h = (invariantChainsFunctor ρ k B _).map
      ((𝒜.deformationSlicePairPresheaf hIJ hJB).map h) :=
  (rfl)

variable (𝒜) in
/-- **The map from the partial slice complex to the partial virtual complex** `R_IJ`, a map of
K-presheaves on `X`: on a compact set `K`, the map of invariant relative chains
`C_(d + m_B - •)(E_(B ∖ I) × Y_IJ, E_(B ∖ I) × Y_IJ ∖ {0} × L_K; o_(E_B)^∨)^(Γ_B) →
C_(d + m_B - •)(D_(I,J,B), D_(I,J,B) ∖ Z_K; o_(E_B)^∨)^(Γ_B)` induced by the slice at `t = 1_I`. -/
def partialVirtualSliceComplexHom {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.partialVirtualSliceComplex k hIJ hJB ⟶ 𝒜.partialVirtualComplex k d I hJB :=
  Functor.whiskerRight (𝒜.deformationSlicePairHom hIJ hJB)
    (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))

/-- The component at `K` of the map from the partial slice complex to the partial virtual complex
is the map of invariant relative chains induced by the slice as a map of pairs. -/
theorem partialVirtualSliceComplexHom_app {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.partialVirtualSliceComplexHom k hIJ hJB).app K =
      (invariantChainsFunctor ρ k B _).map ((𝒜.deformationSlicePairHom hIJ hJB).app K) :=
  (rfl)

/-- **The partial slice complex is quasi-isomorphic to the partial virtual complex.** On a
Hausdorff `X`, when the orders of the isotropy groups `Γ_α` are units of `k`, the component at
every compact set `K` of the map `partialVirtualSliceComplexHom` from the partial slice complex to
the partial virtual complex `R_IJ` is a quasi-isomorphism. -/
theorem quasiIso_partialVirtualSliceComplexHom_app [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    QuasiIso ((𝒜.partialVirtualSliceComplexHom k hIJ hJB).app K) := by
  let := 𝒜.deformationSliceMulAction hIJ hJB
  have := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
  rw [partialVirtualSliceComplexHom_app, deformationSlicePairHom_def]
  -- On all relative chains, the slice is a quasi-isomorphism; averaging over `Γ_B` passes this
  -- to the invariant chains.
  exact quasiIso_invariantChainsFunctor_map_supportPairPresheafHom_app ρ hΓ _ _
    deformationSlice_smul (mapsTo_deformationSlice_compl_deformationSliceSupportHom hIJ hJB) K
    (hfK := 𝒜.quasiIso_singularChainComplexMap_ofSubsetMap_deformationSlice
      ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _)) hIJ hJB K.unop)

/-- The map induced in cohomological degree `i` by `partialVirtualSliceComplexHom` is an
isomorphism of K-presheaves on a Hausdorff `X`, when the orders of the isotropy groups `Γ_α` are
units of `k`: each of its components is, by `quasiIso_partialVirtualSliceComplexHom_app`. -/
theorem isIso_whiskerRight_partialVirtualSliceComplexHom_homologyFunctor [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (i : ℤ) :
    IsIso (Functor.whiskerRight (𝒜.partialVirtualSliceComplexHom k hIJ hJB)
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) i)) :=
  (NatTrans.isIso_whiskerRight_homologyFunctor_iff _ i).2 fun K ↦
    have := 𝒜.quasiIso_partialVirtualSliceComplexHom_app k hΓ hIJ hJB K; inferInstance


/-! ### The boundary slice complex and the absolute partial slice complex -/

variable (𝒜) in
/-- **The boundary slice complex** of an implicit atlas with boundary of virtual dimension `d`,
for `I ⊆ J ⊆ B`: the K-presheaf of cochain complexes on `X` whose value on a compact set `K` is
`C_(d + m_B - •)(N, N ∖ {0} × L_K; o_(E_B)^∨)^(Γ_B)`, the invariant relative chains of the pair on
the boundary slice `N ⊆ E_(B ∖ I) × Y_IJ`, with the coefficients and in the cochain degrees of the
partial slice complex. -/
-- The body is exposed so that the values are definitionally the extended chain complexes: the
-- maps out of them typecheck only then.
@[expose]
def boundaryPartialSliceComplex {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X) :=
  𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB ⋙
    invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))

/-- The boundary slice complex is the invariant chains of the pairs on the boundary slice. -/
theorem boundaryPartialSliceComplex_def {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.boundaryPartialSliceComplex k hIJ hJB =
      𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB ⋙
        invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) :=
  (rfl)

/-- The value of the boundary slice complex on a compact set `K` is the complex of invariant
relative chains of the pair on the boundary slice of `K`, the limit of the diagonal action of
`Γ_B`, in cochain degrees `d + m_B - •`, as in `partialVirtualSliceComplex_obj`. -/
@[simp]
theorem boundaryPartialSliceComplex_obj {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialSliceComplex k hIJ hJB).obj K = (limit (TopPair.diagonalChainAction
      (partialVirtualCoefficients ρ k B)
        ((𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB).obj K))).extend
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  (rfl)

/-- The restrictions of the boundary slice complex are induced by the restrictions of the pairs
on the boundary slice. -/
theorem boundaryPartialSliceComplex_map {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {K L : (Compacts (TopCat.of X))ᵒᵖ} (h : K ⟶ L) :
    (𝒜.boundaryPartialSliceComplex k hIJ hJB).map h = (invariantChainsFunctor ρ k B _).map
      ((𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB).map h) :=
  (rfl)

variable (𝒜) in
/-- **The inclusion of the boundary slice chains** in the partial slice complex, the map of
K-presheaves of invariant chains induced by the inclusion of the pairs on the boundary slice. -/
def boundaryPartialSliceComplexInclusion {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.boundaryPartialSliceComplex k hIJ hJB ⟶ 𝒜.partialVirtualSliceComplex k hIJ hJB :=
  Functor.whiskerRight (𝒜.deformationSliceBoundaryPairInclusion hIJ hJB)
    (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))

/-- The inclusion of the boundary slice chains is induced by the inclusion of the pairs on the
boundary slice. -/
theorem boundaryPartialSliceComplexInclusion_app {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialSliceComplexInclusion k hIJ hJB).app K =
      (invariantChainsFunctor ρ k B _).map
        ((𝒜.deformationSliceBoundaryPairInclusion hIJ hJB).app K) :=
  (rfl)

variable (𝒜) in
/-- **The map from the boundary slice complex to the boundary partial complex** `N'_IJ`: on a
compact set `K`, the map of invariant relative chains
`C_(d + m_B - •)(N, N ∖ {0} × L_K; o_(E_B)^∨)^(Γ_B) →
C_(d + m_B - •)(∂ₓD, ∂ₓD ∖ Z_K; o_(E_B)^∨)^(Γ_B)` induced by the slice on the boundary slice. -/
def boundaryPartialSliceComplexHom {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.boundaryPartialSliceComplex k hIJ hJB ⟶ 𝒜.boundaryPartialComplex k I hJB :=
  Functor.whiskerRight (𝒜.deformationSliceBoundaryPairHom hIJ hJB)
    (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))

/-- The component at `K` of the map from the boundary slice complex to the boundary partial
complex is the map of invariant relative chains induced by the slice on the boundary slice. -/
theorem boundaryPartialSliceComplexHom_app {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialSliceComplexHom k hIJ hJB).app K =
      (invariantChainsFunctor ρ k B _).map ((𝒜.deformationSliceBoundaryPairHom hIJ hJB).app K) :=
  (rfl)

/-- **The slice commutes with the inclusions of the boundary chains**: the inclusion of the
boundary slice chains followed by `partialVirtualSliceComplexHom` is
`boundaryPartialSliceComplexHom` followed by the inclusion of the boundary chains
`boundaryPartialComplexInclusion`. -/
@[reassoc]
theorem boundaryPartialSliceComplexInclusion_comp_partialVirtualSliceComplexHom {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.boundaryPartialSliceComplexInclusion k hIJ hJB ≫ 𝒜.partialVirtualSliceComplexHom k hIJ hJB =
      𝒜.boundaryPartialSliceComplexHom k hIJ hJB ≫ 𝒜.boundaryPartialComplexInclusion k I hJB := by
  -- Tau Ceti does not expose `boundaryPartialComplexInclusion`, so it is first rewritten, by its
  -- `_app` lemma, as the whiskering that defines it.
  have hi : 𝒜.boundaryPartialComplexInclusion k I hJB = Functor.whiskerRight
      (𝒜.boundaryPairInclusion I hJB)
      (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
    NatTrans.ext (funext (𝒜.boundaryPartialComplexInclusion_app k I hJB))
  rw [hi]
  exact (Functor.whiskerRight_comp _ _ _).symm.trans ((congrArg (Functor.whiskerRight · _)
    (deformationSliceBoundaryPairInclusion_comp_deformationSlicePairHom (𝒜 := 𝒜) hIJ hJB)).trans
      (Functor.whiskerRight_comp _ _ _))

/-- **The boundary slice complex is quasi-isomorphic to the boundary partial complex.** On a
Hausdorff `X`, when the orders of the isotropy groups `Γ_α` are units of `k`, the component at
every compact set `K` of the map `boundaryPartialSliceComplexHom` from the boundary slice complex
to the boundary partial complex `N'_IJ` is a quasi-isomorphism. -/
theorem quasiIso_boundaryPartialSliceComplexHom_app [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    QuasiIso ((𝒜.boundaryPartialSliceComplexHom k hIJ hJB).app K) := by
  let := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
  have := 𝒜.continuousConstSMul_deformationSliceBoundaryMulAction hIJ hJB
  rw [boundaryPartialSliceComplexHom_app, deformationSliceBoundaryPairHom_def]
  -- On all relative chains, the slice on the boundary slice is a quasi-isomorphism; averaging
  -- over `Γ_B` passes this to the invariant chains.
  exact quasiIso_invariantChainsFunctor_map_supportPairPresheafHom_app ρ hΓ _ _
    restrictMapsTo_deformationSlice_smul
    (mapsTo_restrictMapsTo_deformationSlice_compl_relativeConeSupportOf hIJ hJB) K
    (hfK := 𝒜.quasiIso_singularChainComplexMap_ofSubsetMap_restrictMapsTo_deformationSlice
      ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _)) hIJ hJB K.unop)

variable (𝒜) in
/-- **The absolute partial slice complex** of an implicit atlas with boundary of virtual dimension
`d`, for `I ⊆ J ⊆ B`: the mapping cone of the inclusion of the boundary slice chains in the partial
slice complex, in the convention of `absolutePartialVirtualComplex`. Its terms on a compact set
`K` are `C_(d + m_B - 1 - q)(N, ⋯) ⊕ C_(d + m_B - q)(E_(B ∖ I) × Y_IJ, ⋯)`, with differential
`(a, b) ↦ (-∂a, i a + ∂b)`, for `i` that inclusion. -/
-- The body is exposed so that the values are definitionally mapping cones: the statement of
-- `absolutePartialVirtualSliceComplexHom_app`, a map between values, typechecks only then.
@[expose]
def absolutePartialVirtualSliceComplex {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X) :=
  NatTrans.mappingConeFunctor (𝒜.boundaryPartialSliceComplexInclusion k hIJ hJB)

/-- The absolute partial slice complex is the mapping cone of the inclusion of the boundary slice
chains. -/
theorem absolutePartialVirtualSliceComplex_def {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.absolutePartialVirtualSliceComplex k hIJ hJB =
      NatTrans.mappingConeFunctor (𝒜.boundaryPartialSliceComplexInclusion k hIJ hJB) :=
  (rfl)

/-- The absolute partial slice complex on a compact set `K` is the mapping cone of the inclusion
of the boundary slice chains on `K`. -/
@[simp]
theorem absolutePartialVirtualSliceComplex_obj {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.absolutePartialVirtualSliceComplex k hIJ hJB).obj K =
      CochainComplex.mappingCone ((𝒜.boundaryPartialSliceComplexInclusion k hIJ hJB).app K) :=
  (rfl)

/-- The restrictions of the absolute partial slice complex are the maps of mapping cones induced
by the restrictions of the boundary slice complex and of the partial slice complex, which commute
with the inclusion of the boundary slice chains. -/
theorem absolutePartialVirtualSliceComplex_map {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {K L : (Compacts (TopCat.of X))ᵒᵖ} (h : K ⟶ L) :
    (𝒜.absolutePartialVirtualSliceComplex k hIJ hJB).map h =
      CochainComplex.mappingCone.map _ _ ((𝒜.boundaryPartialSliceComplex k hIJ hJB).map h)
        ((𝒜.partialVirtualSliceComplex k hIJ hJB).map h)
        ((𝒜.boundaryPartialSliceComplexInclusion k hIJ hJB).naturality h).symm :=
  (rfl)

variable (𝒜) in
/-- **The map from the absolute partial slice complex to the absolute partial virtual complex**,
the map of mapping cones induced by `boundaryPartialSliceComplexHom` on the boundary terms and
`partialVirtualSliceComplexHom` on the other terms, which commute with the inclusions of the
boundary chains (`boundaryPartialSliceComplexInclusion_comp_partialVirtualSliceComplexHom`). -/
def absolutePartialVirtualSliceComplexHom {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.absolutePartialVirtualSliceComplex k hIJ hJB ⟶ 𝒜.absolutePartialVirtualComplex k I hJB :=
  NatTrans.mappingConeFunctorMap (𝒜.boundaryPartialSliceComplexHom k hIJ hJB)
    (𝒜.partialVirtualSliceComplexHom k hIJ hJB)
    (boundaryPartialSliceComplexInclusion_comp_partialVirtualSliceComplexHom k hIJ hJB)

/-- On a compact set `K`, the map from the absolute partial slice complex to the absolute partial
virtual complex is the map of mapping cones induced by the components of
`boundaryPartialSliceComplexHom` and `partialVirtualSliceComplexHom` at `K`. -/
theorem absolutePartialVirtualSliceComplexHom_app {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.absolutePartialVirtualSliceComplexHom k hIJ hJB).app K =
      CochainComplex.mappingCone.map _ _ ((𝒜.boundaryPartialSliceComplexHom k hIJ hJB).app K)
        ((𝒜.partialVirtualSliceComplexHom k hIJ hJB).app K)
        (NatTrans.congr_app
          (boundaryPartialSliceComplexInclusion_comp_partialVirtualSliceComplexHom k hIJ hJB) K) :=
  NatTrans.mappingConeFunctorMap_app ..

/-- **The absolute partial slice complex is quasi-isomorphic to the absolute partial virtual
complex.** On a Hausdorff `X`, when the orders of the isotropy groups `Γ_α` are units of `k`, the
component at every compact set `K` of the map `absolutePartialVirtualSliceComplexHom` from the
absolute partial slice complex to the absolute partial virtual complex is a quasi-isomorphism: it
is the map of mapping cones induced by the quasi-isomorphisms
`quasiIso_boundaryPartialSliceComplexHom_app` and `quasiIso_partialVirtualSliceComplexHom_app`,
which is one by the five lemma (`CochainComplex.mappingCone.quasiIso_map`). -/
theorem quasiIso_absolutePartialVirtualSliceComplexHom_app [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    QuasiIso ((𝒜.absolutePartialVirtualSliceComplexHom k hIJ hJB).app K) := by
  have := 𝒜.quasiIso_boundaryPartialSliceComplexHom_app k hΓ hIJ hJB K
  have := 𝒜.quasiIso_partialVirtualSliceComplexHom_app k hΓ hIJ hJB K
  rw [absolutePartialVirtualSliceComplexHom_app]
  exact CochainComplex.mappingCone.quasiIso_map _ _ _ _ _

/-- The map induced in cohomological degree `i` by `absolutePartialVirtualSliceComplexHom` is an
isomorphism of K-presheaves on a Hausdorff `X`, when the orders of the isotropy groups `Γ_α` are
units of `k`: each of its components is, by
`quasiIso_absolutePartialVirtualSliceComplexHom_app`. -/
theorem isIso_whiskerRight_absolutePartialVirtualSliceComplexHom_homologyFunctor [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (i : ℤ) :
    IsIso (Functor.whiskerRight (𝒜.absolutePartialVirtualSliceComplexHom k hIJ hJB)
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) i)) :=
  (NatTrans.isIso_whiskerRight_homologyFunctor_iff _ i).2 fun K ↦
    have := 𝒜.quasiIso_absolutePartialVirtualSliceComplexHom_app k hΓ hIJ hJB K; inferInstance

/-! ### The projections onto the boundary terms -/

/-- **The slice maps commute with the projections onto the boundary terms.** The map
`absolutePartialVirtualSliceComplexHom` followed by Tau Ceti's projection
`absolutePartialVirtualComplexToBoundary` of the absolute partial virtual complex onto the partial
complex of the boundary atlas is the negative first projection (Mathlib's `mor₃`) of the absolute
partial slice complex onto its shifted boundary term (the second map of
`NatTrans.mappingConeInrShortComplex`), followed by the shift of `boundaryPartialSliceComplexHom`
and the inverse of Tau Ceti's comparison `boundaryPartialVirtualComplexShiftIso`. Both
projections are the third maps of Mathlib's mapping cone triangles, so the square holds with no
sign; in the notation of the design, whose `π_IJ` uses the positive first projection, Tau Ceti's
projection followed by that inverse is `-π_IJ`. -/
@[reassoc]
theorem absolutePartialVirtualSliceComplexHom_comp_absolutePartialVirtualComplexToBoundary
    {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.absolutePartialVirtualSliceComplexHom k hIJ hJB ≫
        𝒜.absolutePartialVirtualComplexToBoundary k I hJB =
      (NatTrans.mappingConeInrShortComplex (𝒜.boundaryPartialSliceComplexInclusion k hIJ hJB)).g ≫
        Functor.whiskerRight (𝒜.boundaryPartialSliceComplexHom k hIJ hJB)
          (shiftFunctor _ (1 : ℤ)) ≫
        (𝒜.boundaryPartialVirtualComplexShiftIso k I hJB).inv := by
  -- Tau Ceti does not expose `absolutePartialVirtualComplexToBoundary`, so it is first rewritten,
  -- by its `_app` lemma, as the composite that defines it.
  have hb : 𝒜.absolutePartialVirtualComplexToBoundary k I hJB =
      (NatTrans.mappingConeInrShortComplex (𝒜.boundaryPartialComplexInclusion k I hJB)).g ≫
        (𝒜.boundaryPartialVirtualComplexShiftIso k I hJB).inv :=
    NatTrans.ext (funext (𝒜.absolutePartialVirtualComplexToBoundary_app k hJB))
  rw [hb]
  -- `absolutePartialVirtualSliceComplexHom` is a `mappingConeFunctorMap` between the mapping cone
  -- functors that its source and target unfold to. The lemma is applied by `exact`: unfolding it
  -- by `rw` would leave a composite that is type-correct only up to that unfolding.
  exact NatTrans.mappingConeFunctorMap_comp_mappingConeInrShortComplex_g_assoc _ _ _ _

/-- **The map on the boundary terms is a quasi-isomorphism.** On a Hausdorff `X`, when the orders
of the isotropy groups `Γ_α` are units of `k`, at every compact set `K` the shift of
`boundaryPartialSliceComplexHom` followed by the inverse of Tau Ceti's comparison
`boundaryPartialVirtualComplexShiftIso` is a quasi-isomorphism: the first map is one by
`quasiIso_boundaryPartialSliceComplexHom_app`, since shifts preserve quasi-isomorphisms, and the
second is an isomorphism. -/
theorem quasiIso_boundaryPartialSliceComplexHom_app_shift_comp [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    QuasiIso (((𝒜.boundaryPartialSliceComplexHom k hIJ hJB).app K)⟦(1 : ℤ)⟧' ≫
      (𝒜.boundaryPartialVirtualComplexShiftIso k I hJB).inv.app K) := by
  have := 𝒜.quasiIso_boundaryPartialSliceComplexHom_app k hΓ hIJ hJB K
  infer_instance

/-! ### The absolute partial slice complex as a retract of the relative cone -/

variable {k} (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

variable (𝒜) in
/-- **The inclusion of the boundary slice chains is a retract of the inclusion of all chains.**
When the orders of the isotropy groups are units of `k`, the inclusion of the boundary slice
chains in the partial slice complex is a retract, in the category of arrows, of the inclusion
`C_(d + m_B - •)(N, N ∖ {0} × L_K) ⟶ C_(d + m_B - •)(M, M ∖ {0} × L_K)` of relative chains with
coefficients in `o_(E_B)^∨`, for `M = E_(B ∖ I) × Y_IJ` and the boundary slice `N`, the first map
of the library's relative cone `SymplecticGeometry.relativeConeKPresheafOf`. The section and the
retraction are Tau Ceti's retracts `supportPairInvariantChainsRetract` of the invariant chains
of `N` and of `M`, which commute with the inclusion of `N`
(`supportPairInvariantChainsRetract_i_comp_localChainKPresheafMap`,
`supportPairInvariantChainsRetract_r_comp_whiskerRight`). -/
noncomputable def boundaryPartialSliceComplexInclusionRetractArrow {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    RetractArrow (𝒜.boundaryPartialSliceComplexInclusion k hIJ hJB)
      (relativeConeInclusion ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
        (𝒜.deformationSliceBoundary hIJ hJB) (𝒜.deformationSliceSupportHom hIJ hJB)
        (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  letI := 𝒜.deformationSliceMulAction hIJ hJB
  haveI := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
  letI := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
  haveI := 𝒜.continuousConstSMul_deformationSliceBoundaryMulAction hIJ hJB
  { i := Arrow.homMk
      (supportPairInvariantChainsRetract ρ _ _ (fun g K ↦ mapsTo_smul_compl_relativeConeSupportOf
        coe_deformationSliceBoundaryMulAction_smul
        (mapsTo_smul_compl_deformationSliceSupportHom hIJ hJB g K)) hΓ _).i
      (supportPairInvariantChainsRetract ρ _ _
        (𝒜.mapsTo_smul_compl_deformationSliceSupportHom hIJ hJB) hΓ _).i
      (by
        rw [relativeConeInclusion_def]
        exact supportPairInvariantChainsRetract_i_comp_localChainKPresheafMap ρ hΓ _
          ⟨Subtype.val, continuous_subtypeVal⟩ coe_deformationSliceBoundaryMulAction_smul
          mapsTo_subtypeVal_compl_relativeConeSupportOf)
    r := Arrow.homMk
      (supportPairInvariantChainsRetract ρ _ _ (fun g K ↦ mapsTo_smul_compl_relativeConeSupportOf
        coe_deformationSliceBoundaryMulAction_smul
        (mapsTo_smul_compl_deformationSliceSupportHom hIJ hJB g K)) hΓ _).r
      (supportPairInvariantChainsRetract ρ _ _
        (𝒜.mapsTo_smul_compl_deformationSliceSupportHom hIJ hJB) hΓ _).r
      (by
        rw [relativeConeInclusion_def]
        exact supportPairInvariantChainsRetract_r_comp_whiskerRight ρ hΓ _
          ⟨Subtype.val, continuous_subtypeVal⟩ coe_deformationSliceBoundaryMulAction_smul
          mapsTo_subtypeVal_compl_relativeConeSupportOf)
    retract := Arrow.hom_ext _ _ (Retract.retract _) (Retract.retract _) }

/- The four component lemmas below are not `@[simp]`: the two sides of each have types that agree
only after unfolding definitions, so `simp` would rewrite with them inside
`NatTrans.mappingConeFunctorMap` and then could no longer apply
`NatTrans.mappingConeFunctorMap_app`. Rewrite with them after that lemma instead. -/

/-- The section of `boundaryPartialSliceComplexInclusionRetractArrow` on the boundary slice is the
section of Tau Ceti's retract `supportPairInvariantChainsRetract` of its invariant chains. -/
theorem boundaryPartialSliceComplexInclusionRetractArrow_i_left {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) :
    (𝒜.boundaryPartialSliceComplexInclusionRetractArrow hΓ hIJ hJB).i.left =
      letI := 𝒜.deformationSliceMulAction hIJ hJB
      letI := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
      haveI := 𝒜.continuousConstSMul_deformationSliceBoundaryMulAction hIJ hJB
      (supportPairInvariantChainsRetract ρ _ _ (fun g K ↦ mapsTo_smul_compl_relativeConeSupportOf
        coe_deformationSliceBoundaryMulAction_smul
        (mapsTo_smul_compl_deformationSliceSupportHom hIJ hJB g K)) hΓ _).i :=
  (rfl)

/-- The section of `boundaryPartialSliceComplexInclusionRetractArrow` on `E_(B ∖ I) × Y_IJ` is
the section of Tau Ceti's retract `supportPairInvariantChainsRetract` of its invariant chains. -/
theorem boundaryPartialSliceComplexInclusionRetractArrow_i_right {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    (𝒜.boundaryPartialSliceComplexInclusionRetractArrow hΓ hIJ hJB).i.right =
      letI := 𝒜.deformationSliceMulAction hIJ hJB
      haveI := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
      (supportPairInvariantChainsRetract ρ _ _
        (𝒜.mapsTo_smul_compl_deformationSliceSupportHom hIJ hJB) hΓ _).i :=
  (rfl)

/-- The retraction of `boundaryPartialSliceComplexInclusionRetractArrow` on the boundary slice is
the retraction of Tau Ceti's retract `supportPairInvariantChainsRetract` of its invariant
chains. -/
theorem boundaryPartialSliceComplexInclusionRetractArrow_r_left {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) :
    (𝒜.boundaryPartialSliceComplexInclusionRetractArrow hΓ hIJ hJB).r.left =
      letI := 𝒜.deformationSliceMulAction hIJ hJB
      letI := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
      haveI := 𝒜.continuousConstSMul_deformationSliceBoundaryMulAction hIJ hJB
      (supportPairInvariantChainsRetract ρ _ _ (fun g K ↦ mapsTo_smul_compl_relativeConeSupportOf
        coe_deformationSliceBoundaryMulAction_smul
        (mapsTo_smul_compl_deformationSliceSupportHom hIJ hJB g K)) hΓ _).r :=
  (rfl)

/-- The retraction of `boundaryPartialSliceComplexInclusionRetractArrow` on `E_(B ∖ I) × Y_IJ` is
the retraction of Tau Ceti's retract `supportPairInvariantChainsRetract` of its invariant
chains. -/
theorem boundaryPartialSliceComplexInclusionRetractArrow_r_right {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    (𝒜.boundaryPartialSliceComplexInclusionRetractArrow hΓ hIJ hJB).r.right =
      letI := 𝒜.deformationSliceMulAction hIJ hJB
      haveI := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
      (supportPairInvariantChainsRetract ρ _ _
        (𝒜.mapsTo_smul_compl_deformationSliceSupportHom hIJ hJB) hΓ _).r :=
  (rfl)

variable (𝒜) in
/-- **The absolute partial slice complex is a retract of the relative cone.** When the orders of
the isotropy groups are units of `k`, the absolute partial slice complex is a retract, as a
K-presheaf of cochain complexes on `X`, of the library's relative cone
`SymplecticGeometry.relativeConeKPresheafOf` for the boundary slice `N` in
`M = E_(B ∖ I) × Y_IJ`, the supports `{0} × L_K` (`deformationSliceSupportHom`), the degree
`d + m_B` and the coefficients `o_(E_B)^∨`: the mapping cone of a retract of arrows is a retract
of the mapping cone (`CategoryTheory.NatTrans.mappingConeFunctorRetract`), applied to
`boundaryPartialSliceComplexInclusionRetractArrow`. -/
noncomputable def absolutePartialVirtualSliceComplexRetract {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) :
    Retract (𝒜.absolutePartialVirtualSliceComplex k hIJ hJB)
      (relativeConeKPresheafOf ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
        (𝒜.deformationSliceBoundary hIJ hJB) (𝒜.deformationSliceSupportHom hIJ hJB)
        (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  NatTrans.mappingConeFunctorRetract (𝒜.boundaryPartialSliceComplexInclusionRetractArrow hΓ hIJ hJB)

/-- The section of the retract of the relative cone onto the absolute partial slice complex is
the map of mapping cones induced by the sections of Tau Ceti's retracts
`supportPairInvariantChainsRetract` of the invariant chains of the boundary slice and of
`E_(B ∖ I) × Y_IJ`. -/
theorem absolutePartialVirtualSliceComplexRetract_i {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) :
    (𝒜.absolutePartialVirtualSliceComplexRetract hΓ hIJ hJB).i =
      NatTrans.mappingConeFunctorMap
        (𝒜.boundaryPartialSliceComplexInclusionRetractArrow hΓ hIJ hJB).i.left
        (𝒜.boundaryPartialSliceComplexInclusionRetractArrow hΓ hIJ hJB).i.right
        (𝒜.boundaryPartialSliceComplexInclusionRetractArrow hΓ hIJ hJB).i_w.symm :=
  NatTrans.mappingConeFunctorRetract_i _

/-- The retraction of the relative cone onto the absolute partial slice complex is the map of
mapping cones induced by the retractions of Tau Ceti's retracts
`supportPairInvariantChainsRetract` of the invariant chains of the boundary slice and of
`E_(B ∖ I) × Y_IJ`. -/
theorem absolutePartialVirtualSliceComplexRetract_r {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) :
    (𝒜.absolutePartialVirtualSliceComplexRetract hΓ hIJ hJB).r =
      NatTrans.mappingConeFunctorMap
        (𝒜.boundaryPartialSliceComplexInclusionRetractArrow hΓ hIJ hJB).r.left
        (𝒜.boundaryPartialSliceComplexInclusionRetractArrow hΓ hIJ hJB).r.right
        (𝒜.boundaryPartialSliceComplexInclusionRetractArrow hΓ hIJ hJB).r_w.symm :=
  NatTrans.mappingConeFunctorRetract_r _

end Complexes

end TauCeti.ImplicitAtlasWithBoundary

end
