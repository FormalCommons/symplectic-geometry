/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.Slice
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Basic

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

* **The action on the slice.** `Γ_B` acts on `E_(B ∖ I) × Y_IJ` by the representations on
  `E_(B ∖ I)` and, through `Γ_B → Γ_J`, by the action of `Γ_J` on `X_J^reg`
  (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceMulAction`). The slice is equivariant for
  it (`TauCeti.ImplicitAtlasWithBoundary.deformationSlice_deformationSliceMulAction_smul`).
  Since the action needs `J ⊆ B`, which the type does not record, it is a definition, not an
  instance.
* **The pairs on the slice.** The supports are the preimages `K ↦ deformationSlice⁻¹ Z_K`
  (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceSupportHom`), which are `{0} × L_K`, with
  `L_K` the points of `regZeroSetSlice hIJ` over `K`
  (`TauCeti.ImplicitAtlasWithBoundary.preimage_deformationSlice_deformationSupport`). The pairs
  `(E_(B ∖ I) × Y_IJ, E_(B ∖ I) × Y_IJ ∖ {0} × L_K)` form a K-presheaf of pairs with an action of
  `Γ_B`, Tau Ceti's pairs along an equivariant family of supports
  (`TauCeti.ImplicitAtlasWithBoundary.deformationSlicePairPresheaf`), and the slice maps them to
  the deformation pairs (`TauCeti.ImplicitAtlasWithBoundary.deformationSlicePairHom`).
* **The partial slice complex.** Its invariant relative chains with coefficients in
  `o_(E_B)^∨`, in the cochain degrees `d + m_B - •` of `R_IJ`, form the K-presheaf of cochain
  complexes `TauCeti.ImplicitAtlasWithBoundary.partialVirtualSliceComplex`, and the slice induces
  the map `TauCeti.ImplicitAtlasWithBoundary.partialVirtualSliceComplexHom` to `R_IJ`. Being
  built from `TauCeti.ImplicitAtlas.supportPairPresheaf`, the partial slice complex is, for the
  action `deformationSliceMulAction`, a retract of the relative chains along the supports by Tau
  Ceti's `TauCeti.ImplicitAtlas.supportPairInvariantChainsRetract`.

The map of pairs and its naturality follow Tau Ceti's
`TauCeti.ImplicitAtlasWithBoundary.boundaryPairInclusion`
(`TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute`), with the slice in place of the
inclusion of the physical boundary.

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

/-! ### The action of `Γ_B` on the slice -/

/-- **The action of `Γ_B` on the domain of the slice** `E_(B ∖ I) × Y_IJ`, for `I ⊆ J ⊆ B`: by the
representations on `E_(B ∖ I)`, and on the slice `Y_IJ = regLocusSlice hIJ ⊆ X_J^reg` by the action
of `Γ_J` on `X_J^reg` through the restriction `Γ_B → Γ_J`. The slice
`TauCeti.ImplicitAtlasWithBoundary.deformationSlice` is equivariant for it
(`TauCeti.ImplicitAtlasWithBoundary.deformationSlice_smul`). -/
-- A definition and not an instance: the action needs `J ⊆ B`, which the type does not record.
-- Its body is exposed so that `g • q` is definitionally the left side of `deformationSlice_smul`.
@[expose, instance_reducible]
def deformationSliceMulAction {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    MulAction ((α : B) → Γ α) (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) where
  smul g q := (((Representation.externalPi fun α : ↥(B \ I) ↦ ρ α).comp
      (Finset.restrict₂MonoidHom Γ Finset.sdiff_subset)) g q.1,
    ⟨𝒜.regLocusAct J (Finset.restrict₂ hJB g) q.2,
      𝒜.mapsTo_regLocusAct_regLocusSlice hIJ _ q.2.property⟩)
  -- Both laws hold componentwise, as the representation and the action on `X_J^reg` are monoid
  -- homomorphisms and the restriction `Γ_B → Γ_J` is pointwise.
  one_smul q := Prod.ext
    (LinearMap.congr_fun (map_one ((Representation.externalPi fun α : ↥(B \ I) ↦ ρ α).comp
      (Finset.restrict₂MonoidHom Γ Finset.sdiff_subset))) q.1)
    (Subtype.ext (DFunLike.congr_fun (map_one (𝒜.regLocusAct J)) (q.2 : 𝒜.regLocus J)))
  mul_smul g h q := Prod.ext
    (LinearMap.congr_fun (map_mul ((Representation.externalPi fun α : ↥(B \ I) ↦ ρ α).comp
      (Finset.restrict₂MonoidHom Γ Finset.sdiff_subset)) g h) q.1)
    (Subtype.ext (DFunLike.congr_fun
      (map_mul (𝒜.regLocusAct J) (Finset.restrict₂ hJB g) (Finset.restrict₂ hJB h))
      (q.2 : 𝒜.regLocus J)))

variable {𝒜}

/-- An element `g` of `Γ_B` acts on `E_(B ∖ I) × Y_IJ` by the representation on the first factor
and by the action of its restriction to `Γ_J` on the second. -/
theorem deformationSliceMulAction_smul_def {I J B : Finset A} {hIJ : I ⊆ J} {hJB : J ⊆ B}
    (g : (α : B) → Γ α) (q : ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) :
    letI := 𝒜.deformationSliceMulAction hIJ hJB
    g • q =
      (((Representation.externalPi fun α : ↥(B \ I) ↦ ρ α).comp
          (Finset.restrict₂MonoidHom Γ Finset.sdiff_subset)) g q.1,
        ⟨𝒜.regLocusAct J (Finset.restrict₂ hJB g) q.2,
          𝒜.mapsTo_regLocusAct_regLocusSlice hIJ _ q.2.property⟩) :=
  (rfl)

/-- The slice of the deformation space is equivariant for the action
`deformationSliceMulAction` on its domain: `deformationSlice_smul` restated with it. -/
theorem deformationSlice_deformationSliceMulAction_smul {I J B : Finset A} {hIJ : I ⊆ J}
    {hJB : J ⊆ B} (g : (α : B) → Γ α) (q : ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) :
    letI := 𝒜.deformationSliceMulAction hIJ hJB
    𝒜.deformationSlice hIJ hJB (g • q) =
      g • 𝒜.deformationSlice hIJ hJB q := by
  rw [deformationSliceMulAction_smul_def, deformationSlice_smul]

/-- Each element of `Γ_B` acts continuously on `E_(B ∖ I) × Y_IJ`: by a linear map of the
finite-dimensional space `E_(B ∖ I)` and by a homeomorphism of `X_J^reg`. -/
theorem continuousConstSMul_deformationSliceMulAction {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) :
    letI := 𝒜.deformationSliceMulAction hIJ hJB
    ContinuousConstSMul ((α : B) → Γ α) (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) :=
  letI := 𝒜.deformationSliceMulAction hIJ hJB
  ⟨fun g ↦ (LinearMap.continuous_of_finiteDimensional _ |>.comp continuous_fst).prodMk
    (((𝒜.regLocusAct J (Finset.restrict₂ hJB g)).continuous.comp
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _)⟩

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
      deformationSlice_deformationSliceMulAction_smul] at h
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
    𝒜.deformationSlicePairPresheaf hIJ hJB ⟶ 𝒜.deformationPairPresheaf I hJB where
  app K :=
    { app _ := TopPair.ofSubsetMap (TopCat.ofHom (𝒜.deformationSlice hIJ hJB))
        (mapsTo_deformationSlice_compl_deformationSliceSupportHom hIJ hJB K.unop)
      naturality x y g := by
        obtain rfl : x = SingleObj.star _ := rfl
        obtain rfl : y = SingleObj.star _ := rfl
        -- Both composites send `q` to `g • deformationSlice q`, read in `D_(I,J,B)`, as the slice
        -- is equivariant; the actions are the maps of pairs `TopPair.ofSubsetActionFunctor_map`
        -- and `deformationPairFunctor_map`.
        exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq (h := ConcreteCategory.hom_ext _ _
          fun q ↦ (deformationSlice_deformationSliceMulAction_smul g q).trans
            (deformationSpace_smul_def g _)) .. }
  naturality K L h := by
    refine NatTrans.ext (funext fun _ ↦ ?_)
    rw [NatTrans.comp_app, NatTrans.comp_app, deformationPairPresheaf_map,
      deformationPairRestriction_app]
    -- Both composites are the slice, as the restrictions are identities.
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
      (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The components of the slice as a map of pairs are the maps of pairs induced by the slice. -/
theorem deformationSlicePairHom_app_app {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : B) → Γ α)) :
    ((𝒜.deformationSlicePairHom hIJ hJB).app K).app Y =
      TopPair.ofSubsetMap (TopCat.ofHom (𝒜.deformationSlice hIJ hJB))
        (mapsTo_deformationSlice_compl_deformationSliceSupportHom hIJ hJB K.unop) :=
  (rfl)

/-- The slice as a map of pairs is the slice `deformationSlice`. -/
@[simp]
theorem deformationSlicePairHom_app_app_fst_apply {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : B) → Γ α))
    (q : ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) :
    TopPair.Hom.fst (((𝒜.deformationSlicePairHom hIJ hJB).app K).app Y) q =
      𝒜.deformationSlice hIJ hJB q := by
  rw [deformationSlicePairHom_app_app]
  exact TopPair.ofSubsetMap_fst_apply
    (X := TopCat.of (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ)) _ _ q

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

end Complexes

end TauCeti.ImplicitAtlasWithBoundary

end
