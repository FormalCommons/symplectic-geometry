/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.Slice
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SupportPair
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.Face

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
* **The boundary slice.** The points of `E_(B ∖ I) × Y_IJ` whose second coordinate lies on
  `∂X_J` form the boundary slice `N`
  (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceBoundary`), the preimage under the slice of
  Tau Ceti's physical boundary `∂ₓD_(I,J,B)`
  (`TauCeti.ImplicitAtlasWithBoundary.deformationBoundary`);
  it is invariant under `Γ_B` (`smul_mem_deformationSliceBoundary_iff`). The inclusion of the
  slice of the boundary atlas into `Y_IJ` identifies `E_(B ∖ I)` times that slice with `N`
  (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceBoundaryHomeomorph`), and through this
  homeomorphism the slice of `𝒜` on `N`, with values in `∂ₓD_(I,J,B)`, is the slice of the
  boundary atlas followed by `deformationBoundaryHomeomorph`
  (`restrictMapsTo_deformationSlice_comp_deformationSliceBoundaryHomeomorph`).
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

The file follows, declaration by declaration, the boundary partial complexes of Tau Ceti's
`TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute`, in the namespace
`TauCeti.ImplicitAtlasWithBoundary`, with the slice in place of the inclusion of the physical
boundary: `deformationSliceSupportHom` and its lemmas adapt `boundarySupportHom`,
`mapsTo_smul_compl_boundarySupportHom` and `mapsTo_val_compl_boundarySupportHom`;
`deformationSlicePairPresheaf` adapts `boundaryPairPresheaf`; `deformationSlicePairHom` adapts
`boundaryPairInclusion`; `partialVirtualSliceComplex` with its `_def`, `_obj` and `_map` lemmas
adapts `boundaryPartialComplex` with its own; and `partialVirtualSliceComplexHom` with its `_app`
lemma adapts `boundaryPartialComplexInclusion`.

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
  ⟨fun K ↦ 𝒜.deformationSlice hIJ hJB ⁻¹' 𝒜.deformationSupport I hJB K,
    fun _ _ h ↦ preimage_mono (deformationSupport_mono h)⟩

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
      (𝒜.deformationSliceSupportHom hIJ hJB K)ᶜ (𝒜.deformationSliceSupportHom hIJ hJB K)ᶜ :=
  fun q hq h ↦ hq <| by
    rw [deformationSliceSupportHom_apply, mem_preimage,
      deformationSlice_smul] at h
    exact (deformationAction_mem_deformationSupport_iff g _).1 h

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
    TopPair.Hom.fst (((𝒜.deformationSlicePairHom hIJ hJB).app K).app Y) q =
      𝒜.deformationSlice hIJ hJB q :=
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

/-! ### The boundary slice -/

variable (𝒜) in
/-- **The boundary slice** `N ⊆ E_(B ∖ I) × Y_IJ`: the points `(e', x)` with `x ∈ ∂X_J`
(`mem_deformationSliceBoundary`), that is, the preimage under the slice `deformationSlice` of the
physical boundary `∂ₓD_(I,J,B)` of the deformation space. -/
def deformationSliceBoundary {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    Set (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) :=
  𝒜.deformationSlice hIJ hJB ⁻¹' 𝒜.deformationBoundary I hJB

/-- The boundary slice is the preimage under the slice of the physical boundary
`∂ₓD_(I,J,B)`. -/
theorem deformationSliceBoundary_def {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.deformationSliceBoundary hIJ hJB =
      𝒜.deformationSlice hIJ hJB ⁻¹' 𝒜.deformationBoundary I hJB :=
  (rfl)

/-- A point `(e', x)` of `E_(B ∖ I) × Y_IJ` lies in the boundary slice exactly when `x` lies on
the boundary `∂X_J`. -/
@[simp]
theorem mem_deformationSliceBoundary {I J B : Finset A} {hIJ : I ⊆ J} {hJB : J ⊆ B}
    {q : ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ} :
    q ∈ 𝒜.deformationSliceBoundary hIJ hJB ↔ ((q.2 : 𝒜.regLocus J) : T J) ∈ 𝒜.boundary J := by
  rw [deformationSliceBoundary_def, mem_preimage, SetLike.mem_coe, mem_deformationBoundary,
    val_deformationSlice_apply]

/-- The slice maps the boundary slice into the physical boundary `∂ₓD_(I,J,B)`. -/
theorem mapsTo_deformationSlice_deformationSliceBoundary {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) :
    MapsTo (𝒜.deformationSlice hIJ hJB) (𝒜.deformationSliceBoundary hIJ hJB)
      (𝒜.deformationBoundary I hJB) :=
  fun _ hq ↦ hq

/-- The boundary slice is invariant under the action `deformationSliceMulAction` of `Γ_B`, as the
slice is equivariant and `∂ₓD_(I,J,B)` is invariant. -/
theorem smul_mem_deformationSliceBoundary_iff {I J B : Finset A} {hIJ : I ⊆ J} {hJB : J ⊆ B}
    (g : (α : B) → Γ α) (q : ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) :
    letI := 𝒜.deformationSliceMulAction hIJ hJB
    g • q ∈ 𝒜.deformationSliceBoundary hIJ hJB ↔ q ∈ 𝒜.deformationSliceBoundary hIJ hJB := by
  rw [deformationSliceBoundary_def, mem_preimage, mem_preimage, deformationSlice_smul,
    SetLike.mem_coe, SetLike.mem_coe, SubMulAction.smul_mem_iff']

/-- The image of `E_(B ∖ I)` times the slice of the boundary atlas under the product of the
identity and the inclusion of slices `regLocusSliceBoundaryAtlasInclusion` is the boundary
slice. -/
theorem range_prodMap_regLocusSliceBoundaryAtlasInclusion {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) :
    range (Prod.map (id : ((α : ↥(B \ I)) → E α) → _)
        (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ)) =
      𝒜.deformationSliceBoundary hIJ hJB := by
  ext q
  rw [range_prodMap, range_id, mem_prod, range_regLocusSliceBoundaryAtlasInclusion,
    range_regLocusBoundaryAtlasInclusion, mem_deformationSliceBoundary]
  simp

variable (𝒜) in
/-- **The boundary slice is `E_(B ∖ I)` times the slice of the boundary atlas.** The
homeomorphism from `E_(B ∖ I)` times the slice of `𝒜.boundaryAtlas` onto the boundary slice
given by the product of the identity and the inclusion of slices
`regLocusSliceBoundaryAtlasInclusion`, a topological embedding with image the boundary slice. -/
def deformationSliceBoundaryHomeomorph {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    ((α : ↥(B \ I)) → E α) × 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice hIJ ≃ₜ
      𝒜.deformationSliceBoundary hIJ hJB :=
  (Topology.IsEmbedding.id.prodMap
      (𝒜.isEmbedding_regLocusSliceBoundaryAtlasInclusion hIJ)).toHomeomorph.trans
    (Homeomorph.setCongr (𝒜.range_prodMap_regLocusSliceBoundaryAtlasInclusion hIJ hJB))

/-- The homeomorphism onto the boundary slice sends `(e', y)` to
`(e', regLocusSliceBoundaryAtlasInclusion hIJ y)`. -/
@[simp]
theorem coe_deformationSliceBoundaryHomeomorph_apply {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B)
    (q : ((α : ↥(B \ I)) → E α) × 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice hIJ) :
    (𝒜.deformationSliceBoundaryHomeomorph hIJ hJB q :
        ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) =
      (q.1, 𝒜.regLocusSliceBoundaryAtlasInclusion hIJ q.2) :=
  (rfl)

/-- **The slice on the boundary slice is the slice of the boundary atlas.** The slice restricted
to the boundary slice, with values in the physical boundary `∂ₓD_(I,J,B)`, composed with
`deformationSliceBoundaryHomeomorph`, is the slice `TauCeti.ImplicitAtlas.deformationSlice` of
the boundary atlas followed by Tau Ceti's homeomorphism `deformationBoundaryHomeomorph`. -/
theorem restrictMapsTo_deformationSlice_comp_deformationSliceBoundaryHomeomorph {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    ((𝒜.deformationSlice hIJ hJB).restrictMapsTo
          (𝒜.mapsTo_deformationSlice_deformationSliceBoundary hIJ hJB)).comp
        (𝒜.deformationSliceBoundaryHomeomorph hIJ hJB).toContinuousMap =
      (𝒜.deformationBoundaryHomeomorph I hJB).toContinuousMap.comp
        (𝒜.boundaryAtlas.deformationSlice hIJ hJB) := by
  ext q : 2
  rw [ContinuousMap.comp_apply, ContinuousMap.coe_restrictMapsTo_apply,
    Homeomorph.coe_toContinuousMap, coe_deformationSliceBoundaryHomeomorph_apply,
    ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
    coe_deformationBoundaryHomeomorph_boundaryAtlas_deformationSlice]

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

end Complexes

end TauCeti.ImplicitAtlasWithBoundary

end
