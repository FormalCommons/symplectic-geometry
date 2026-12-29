/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
public import SymplecticGeometry.Topology.ImplicitAtlas.Union
import SymplecticGeometry.Topology.Maps.Embedding

/-!
# The regular zero sets of a union of atlases with boundary

Let `𝒜₁` and `𝒜₂` be implicit atlases with boundary indexed by the same set `A`, and
`𝒜₁.union 𝒜₂` their union (`SymplecticGeometry.Topology.ImplicitAtlas.Union`), whose thickening at
a finite `I ⊆ A` is `X₁_I ⊕ X₂_I`. Its regular locus, its regular zero set `Z_I` and its slices
are those of `𝒜₁` on the first summand and those of `𝒜₂` on the second. This file builds the
open embeddings of those of `𝒜₁` (through `Sum.inl`) and of `𝒜₂` (through `Sum.inr`) into those
of the union, and their compatibility with the structure that the chart sheaves of the atlases
are built from. For `Sum.inl`:

* `TauCeti.ImplicitAtlasWithBoundary.regLocusDim_union_eq_left`: the regular loci of the union
  have the dimensions of those of `𝒜₁`;
* `TauCeti.ImplicitAtlasWithBoundary.regLocusInl`: the open embedding `X₁_I^reg → X_I^reg`
  (`isOpenEmbedding_regLocusInl`), equivariant for `regLocusAct` (`regLocusInl_regLocusAct`);
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetInl`: the open embedding `Z₁_I → Z_I`
  (`isOpenEmbedding_regZeroSetInl`), equivariant for the restricted actions
  (`regZeroSetInl_restrictAction`), compatible with the inclusions in the regular loci
  (`ofHom_subtypeVal_comp_regLocusInl`), with the footprint maps
  (`coe_regZeroSetFootprint_union_regZeroSetInl`) and with the maps to the bases followed by
  `Sum.inl : X₁ → X₁ ⊕ X₂` (`ofHom_regZeroSetInl_comp_regZeroSetToBase`);
* for `I ⊆ J`, the slices of `𝒜₁` are the preimages of those of the union
  (`preimage_regLocusInl_regLocusSlice`, `preimage_regZeroSetInl_regZeroSetSlice`), and the
  induced open embeddings `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceInl` and
  `TauCeti.ImplicitAtlasWithBoundary.regZeroSetSliceInl` commute with the footprint maps of the
  slices (`regLocusSliceFootprint_regLocusSliceInl`,
  `regZeroSetSliceFootprint_regZeroSetSliceInl`), also as squares of morphisms of `TopCat`;
* the images of the regular loci and of the regular zero sets of `𝒜₁` and `𝒜₂` are complementary
  (`isCompl_range_regLocusInl_range_regLocusInr`,
  `isCompl_range_regZeroSetInl_range_regZeroSetInr`).

The same holds for `Sum.inr`, with names ending in `Inr`. The file follows
`SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetRelabel.Basic`, which does the same for a
relabelling, with open embeddings in place of its homeomorphisms.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 3.2.1 (implicit atlases with boundary) and
  §5.2 (the disjoint union property).
-/

public section

open Set Topology CategoryTheory TopCat

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

section

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T₁ T₂ : Finset A → Type w} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₁ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₁ I ≃ₜ T₁ I)}
  {act₂ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₂ I ≃ₜ T₂ I)}
  {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] {bd₁ : Set X₁} {bd₂ : Set X₂}
  {d : ℤ} (𝒜₁ : ImplicitAtlasWithBoundary Γ E ρ T₁ act₁ X₁ bd₁ d)
  (𝒜₂ : ImplicitAtlasWithBoundary Γ E ρ T₂ act₂ X₂ bd₂ d)

/-- The regular loci of the union have the dimensions of those of `𝒜₁`. -/
@[simp]
theorem regLocusDim_union_eq_left (I : Finset A) :
    (𝒜₁.union 𝒜₂).regLocusDim I = 𝒜₁.regLocusDim I := by
  rw [regLocusDim_def, regLocusDim_def]

/-- The regular loci of the union have the dimensions of those of `𝒜₂`. -/
theorem regLocusDim_union_eq_right (I : Finset A) :
    (𝒜₁.union 𝒜₂).regLocusDim I = 𝒜₂.regLocusDim I := by
  rw [regLocusDim_def, regLocusDim_def]

/-! ### The first summand -/

/-- The inclusion `X₁_I^reg → X_I^reg` of the regular locus of `𝒜₁` in that of the union,
through `Sum.inl`. -/
noncomputable def regLocusInl (I : Finset A) : C(𝒜₁.regLocus I, (𝒜₁.union 𝒜₂).regLocus I) :=
  (⟨Sum.inl, continuous_inl⟩ : C(T₁ I, T₁ I ⊕ T₂ I)).restrictMapsTo fun _ hx ↦
    (inl_mem_regLocus_union 𝒜₁ 𝒜₂).2 hx

@[simp]
theorem coe_regLocusInl_apply (I : Finset A) (x : 𝒜₁.regLocus I) :
    (𝒜₁.regLocusInl 𝒜₂ I x : T₁ I ⊕ T₂ I) = .inl (x : T₁ I) :=
  ContinuousMap.coe_restrictMapsTo_apply _ _ _

/-- The inclusion `X₁_I^reg → X_I^reg` is an open embedding. -/
theorem isOpenEmbedding_regLocusInl (I : Finset A) : IsOpenEmbedding (𝒜₁.regLocusInl 𝒜₂ I) :=
  IsOpenEmbedding.inl.restrict_of_mem_iff fun _ ↦ inl_mem_regLocus_union 𝒜₁ 𝒜₂

/-- The inclusion `X₁_I^reg → X_I^reg` intertwines the actions of `Γ_I`. -/
@[simp]
theorem regLocusInl_regLocusAct (I : Finset A) (g : (α : I) → Γ α) (x : 𝒜₁.regLocus I) :
    𝒜₁.regLocusInl 𝒜₂ I (𝒜₁.regLocusAct I g x) =
      (𝒜₁.union 𝒜₂).regLocusAct I g (𝒜₁.regLocusInl 𝒜₂ I x) := by
  refine Subtype.ext ?_
  rw [coe_regLocusInl_apply, ImplicitAtlas.Core.coe_regLocusAct_apply,
    ImplicitAtlas.Core.coe_regLocusAct_apply, coe_regLocusInl_apply, ImplicitAtlas.unionAct_inl]

/-- A point of `X₁_I^reg` is a regular zero of the union, through `Sum.inl`, exactly when it is a
regular zero of `𝒜₁`. -/
theorem regLocusInl_mem_regZeroSet_iff (I : Finset A) (x : 𝒜₁.regLocus I) :
    𝒜₁.regLocusInl 𝒜₂ I x ∈ (𝒜₁.union 𝒜₂).regZeroSet I ↔ x ∈ 𝒜₁.regZeroSet I := by
  rw [ImplicitAtlas.Core.mem_regZeroSet, ImplicitAtlas.Core.mem_regZeroSet, coe_regLocusInl_apply,
    inl_mem_kuranishiZeroSet_union]

/-- The inclusion `Z₁_I → Z_I` of the regular zero set of `𝒜₁` in that of the union, through
`Sum.inl`. -/
noncomputable def regZeroSetInl (I : Finset A) : C(𝒜₁.regZeroSet I, (𝒜₁.union 𝒜₂).regZeroSet I) :=
  (𝒜₁.regLocusInl 𝒜₂ I).restrictMapsTo fun x hx ↦
    (𝒜₁.regLocusInl_mem_regZeroSet_iff 𝒜₂ I x).2 hx

@[simp]
theorem coe_regZeroSetInl_apply (I : Finset A) (x : 𝒜₁.regZeroSet I) :
    (𝒜₁.regZeroSetInl 𝒜₂ I x : (𝒜₁.union 𝒜₂).regLocus I) = 𝒜₁.regLocusInl 𝒜₂ I x :=
  ContinuousMap.coe_restrictMapsTo_apply _ _ _

/-- The inclusion `Z₁_I → Z_I` is an open embedding. -/
theorem isOpenEmbedding_regZeroSetInl (I : Finset A) :
    IsOpenEmbedding (𝒜₁.regZeroSetInl 𝒜₂ I) :=
  (𝒜₁.isOpenEmbedding_regLocusInl 𝒜₂ I).restrict_of_mem_iff
    (𝒜₁.regLocusInl_mem_regZeroSet_iff 𝒜₂ I)

/-- The inclusion `Z₁_I → Z_I` intertwines the actions of `Γ_I`, restricted from the regular
loci. -/
theorem regZeroSetInl_restrictAction (I : Finset A) (g : (α : I) → Γ α)
    (x : TopCat.of (𝒜₁.regZeroSet I)) :
    𝒜₁.regZeroSetInl 𝒜₂ I
        (restrictAction (Y := TopCat.of (𝒜₁.regLocus I)) (𝒜₁.regLocusAct I) (𝒜₁.regZeroSet I)
          (𝒜₁.mapsTo_regLocusAct_regZeroSet I) g x) =
      restrictAction (Y := TopCat.of ((𝒜₁.union 𝒜₂).regLocus I)) ((𝒜₁.union 𝒜₂).regLocusAct I)
        ((𝒜₁.union 𝒜₂).regZeroSet I) ((𝒜₁.union 𝒜₂).mapsTo_regLocusAct_regZeroSet I) g
        (𝒜₁.regZeroSetInl 𝒜₂ I x) := by
  refine Subtype.ext ?_
  rw [coe_regZeroSetInl_apply, restrictAction_apply_coe, restrictAction_apply_coe,
    coe_regZeroSetInl_apply, regLocusInl_regLocusAct]

/-- The square of the inclusions of the regular zero sets in the regular loci and the inclusions
`Z₁_I → Z_I` and `X₁_I^reg → X_I^reg` commutes. -/
theorem ofHom_subtypeVal_comp_regLocusInl (I : Finset A) :
    ofHom (ContinuousMap.subtypeVal (𝒜₁.regZeroSet I)) ≫ ofHom (𝒜₁.regLocusInl 𝒜₂ I) =
      ofHom (𝒜₁.regZeroSetInl 𝒜₂ I) ≫
        ofHom (ContinuousMap.subtypeVal ((𝒜₁.union 𝒜₂).regZeroSet I)) :=
  congrArg ofHom (ContinuousMap.subtypeVal_comp_restrictMapsTo _ _).symm

/-- The footprint map `Z_I → V_I` of the union sends the image of a point `x` of `Z₁_I` to the
image under `Sum.inl` of the footprint of `x` for `𝒜₁`. -/
theorem coe_regZeroSetFootprint_union_regZeroSetInl (I : Finset A) (x : 𝒜₁.regZeroSet I) :
    ((𝒜₁.union 𝒜₂).regZeroSetFootprint I (𝒜₁.regZeroSetInl 𝒜₂ I x) : X₁ ⊕ X₂) =
      .inl (𝒜₁.regZeroSetFootprint I x : X₁) := by
  rw [ImplicitAtlas.Core.coe_regZeroSetFootprint_apply,
    ImplicitAtlas.Core.coe_regZeroSetFootprint_apply]
  simp only [coe_regZeroSetInl_apply, coe_regLocusInl_apply, footprintMap_union_inl, toCore_union,
    ImplicitAtlas.Core.baseHomeomorph_union_inl]

/-- For `I ⊆ J`, a point `y` of `X₁_J^reg` lies in the slice of the union over `X_I^reg`,
through `Sum.inl`, exactly when it lies in the slice of `𝒜₁` over `X₁_I^reg`. -/
theorem regLocusInl_mem_regLocusSlice_iff {I J : Finset A} (h : I ⊆ J) (y : 𝒜₁.regLocus J) :
    𝒜₁.regLocusInl 𝒜₂ J y ∈ (𝒜₁.union 𝒜₂).regLocusSlice h ↔ y ∈ 𝒜₁.regLocusSlice h := by
  rw [mem_regLocusSlice, mem_regLocusSlice]
  -- the footprint map of the union at the image of `y`, by `footprintMap_union_inl`
  have hfp (hy : (𝒜₁.regLocusInl 𝒜₂ J y : T₁ J ⊕ T₂ J) ∈
      kuranishiZeroSet (𝒜₁.union 𝒜₂).kuranishi I J) :
      (𝒜₁.union 𝒜₂).footprintMap h ⟨_, hy⟩ =
        .inl (𝒜₁.footprintMap h ⟨y, (inl_mem_kuranishiZeroSet_union 𝒜₁ 𝒜₂).1 hy⟩) :=
    footprintMap_union_inl 𝒜₁ 𝒜₂ h y hy
  constructor
  · rintro ⟨hy, hreg⟩
    rw [hfp, inl_mem_regLocus_union] at hreg
    exact ⟨_, hreg⟩
  · rintro ⟨hy, hreg⟩
    have hy' : (𝒜₁.regLocusInl 𝒜₂ J y : T₁ J ⊕ T₂ J) ∈
        kuranishiZeroSet (𝒜₁.union 𝒜₂).kuranishi I J := by
      rw [coe_regLocusInl_apply, inl_mem_kuranishiZeroSet_union]
      exact hy
    refine ⟨hy', ?_⟩
    rw [hfp hy', inl_mem_regLocus_union]
    exact hreg

/-- For `I ⊆ J`, the slice of `X₁_J^reg` over `X₁_I^reg` is the preimage of the slice of the
union under the inclusion `X₁_J^reg → X_J^reg`. -/
theorem preimage_regLocusInl_regLocusSlice {I J : Finset A} (h : I ⊆ J) :
    𝒜₁.regLocusInl 𝒜₂ J ⁻¹' (𝒜₁.union 𝒜₂).regLocusSlice h = 𝒜₁.regLocusSlice h :=
  Set.ext (𝒜₁.regLocusInl_mem_regLocusSlice_iff 𝒜₂ h)

/-- For `I ⊆ J`, the inclusion of the slice of `X₁_J^reg` over `X₁_I^reg` in the slice of the
union over `X_I^reg`: the restriction of `X₁_J^reg → X_J^reg`. -/
noncomputable def regLocusSliceInl {I J : Finset A} (h : I ⊆ J) :
    C(𝒜₁.regLocusSlice h, (𝒜₁.union 𝒜₂).regLocusSlice h) :=
  (𝒜₁.regLocusInl 𝒜₂ J).restrictMapsTo fun y hy ↦
    (𝒜₁.regLocusInl_mem_regLocusSlice_iff 𝒜₂ h y).2 hy

@[simp]
theorem coe_regLocusSliceInl_apply {I J : Finset A} (h : I ⊆ J) (y : 𝒜₁.regLocusSlice h) :
    (𝒜₁.regLocusSliceInl 𝒜₂ h y : (𝒜₁.union 𝒜₂).regLocus J) = 𝒜₁.regLocusInl 𝒜₂ J y :=
  ContinuousMap.coe_restrictMapsTo_apply _ _ _

/-- The inclusion of the slices of the regular loci is an open embedding. -/
theorem isOpenEmbedding_regLocusSliceInl {I J : Finset A} (h : I ⊆ J) :
    IsOpenEmbedding (𝒜₁.regLocusSliceInl 𝒜₂ h) :=
  (𝒜₁.isOpenEmbedding_regLocusInl 𝒜₂ J).restrict_of_mem_iff
    (𝒜₁.regLocusInl_mem_regLocusSlice_iff 𝒜₂ h)

/-- The square of the inclusions of the slices in the regular loci at `J`, the inclusion of the
slices and the inclusion `X₁_J^reg → X_J^reg` commutes, as a square of morphisms of `TopCat`. -/
theorem ofHom_regLocusSliceInl_comp_subtypeVal {I J : Finset A} (h : I ⊆ J) :
    ofHom (𝒜₁.regLocusSliceInl 𝒜₂ h) ≫
        ofHom (ContinuousMap.subtypeVal ((𝒜₁.union 𝒜₂).regLocusSlice h)) =
      ofHom (ContinuousMap.subtypeVal (𝒜₁.regLocusSlice h)) ≫ ofHom (𝒜₁.regLocusInl 𝒜₂ J) :=
  congrArg ofHom (ContinuousMap.subtypeVal_comp_restrictMapsTo _ _)

/-- For `I ⊆ J`, the inclusions of the slices and of the regular loci at `I` commute with the
footprint maps of the slices. -/
@[simp]
theorem regLocusSliceFootprint_regLocusSliceInl {I J : Finset A} (h : I ⊆ J)
    (y : 𝒜₁.regLocusSlice h) :
    (𝒜₁.union 𝒜₂).regLocusSliceFootprint h (𝒜₁.regLocusSliceInl 𝒜₂ h y) =
      𝒜₁.regLocusInl 𝒜₂ I (𝒜₁.regLocusSliceFootprint h y) := by
  refine Subtype.ext ?_
  rw [coe_regLocusSliceFootprint_apply, coe_regLocusInl_apply, coe_regLocusSliceFootprint_apply]
  exact footprintMap_union_inl 𝒜₁ 𝒜₂ h _ _

/-- `regLocusSliceFootprint_regLocusSliceInl` as a square of morphisms of `TopCat`. -/
theorem ofHom_regLocusSliceInl_comp_regLocusSliceFootprint {I J : Finset A} (h : I ⊆ J) :
    ofHom (𝒜₁.regLocusSliceInl 𝒜₂ h) ≫ ofHom ((𝒜₁.union 𝒜₂).regLocusSliceFootprint h) =
      ofHom (𝒜₁.regLocusSliceFootprint h) ≫ ofHom (𝒜₁.regLocusInl 𝒜₂ I) := by
  ext y
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom,
    regLocusSliceFootprint_regLocusSliceInl]

/-- For `I ⊆ J`, a point `x` of `Z₁_J` lies, through `Sum.inl`, in the part `W_IJ` of `Z_J` over
`X_I^reg` exactly when it lies in the part of `Z₁_J` over `X₁_I^reg`. -/
theorem regZeroSetInl_mem_regZeroSetSlice_iff {I J : Finset A} (h : I ⊆ J)
    (x : 𝒜₁.regZeroSet J) :
    𝒜₁.regZeroSetInl 𝒜₂ J x ∈ (𝒜₁.union 𝒜₂).regZeroSetSlice h ↔ x ∈ 𝒜₁.regZeroSetSlice h := by
  rw [mem_regZeroSetSlice, mem_regZeroSetSlice, coe_regZeroSetInl_apply,
    regLocusInl_mem_regLocusSlice_iff]

/-- For `I ⊆ J`, the part of `Z₁_J` over `X₁_I^reg` is the preimage of the part `W_IJ` of `Z_J`
over `X_I^reg` under the inclusion `Z₁_J → Z_J`. -/
theorem preimage_regZeroSetInl_regZeroSetSlice {I J : Finset A} (h : I ⊆ J) :
    𝒜₁.regZeroSetInl 𝒜₂ J ⁻¹' (𝒜₁.union 𝒜₂).regZeroSetSlice h = 𝒜₁.regZeroSetSlice h :=
  Set.ext (𝒜₁.regZeroSetInl_mem_regZeroSetSlice_iff 𝒜₂ h)

/-- For `I ⊆ J`, the inclusion of the part of `Z₁_J` over `X₁_I^reg` in the part `W_IJ` of `Z_J`
over `X_I^reg`: the restriction of `Z₁_J → Z_J`. -/
noncomputable def regZeroSetSliceInl {I J : Finset A} (h : I ⊆ J) :
    C(𝒜₁.regZeroSetSlice h, (𝒜₁.union 𝒜₂).regZeroSetSlice h) :=
  (𝒜₁.regZeroSetInl 𝒜₂ J).restrictMapsTo fun x hx ↦
    (𝒜₁.regZeroSetInl_mem_regZeroSetSlice_iff 𝒜₂ h x).2 hx

@[simp]
theorem coe_regZeroSetSliceInl_apply {I J : Finset A} (h : I ⊆ J) (x : 𝒜₁.regZeroSetSlice h) :
    (𝒜₁.regZeroSetSliceInl 𝒜₂ h x : (𝒜₁.union 𝒜₂).regZeroSet J) = 𝒜₁.regZeroSetInl 𝒜₂ J x :=
  ContinuousMap.coe_restrictMapsTo_apply _ _ _

/-- The inclusion of the parts of the regular zero sets over the regular loci is an open
embedding. -/
theorem isOpenEmbedding_regZeroSetSliceInl {I J : Finset A} (h : I ⊆ J) :
    IsOpenEmbedding (𝒜₁.regZeroSetSliceInl 𝒜₂ h) :=
  (𝒜₁.isOpenEmbedding_regZeroSetInl 𝒜₂ J).restrict_of_mem_iff
    (𝒜₁.regZeroSetInl_mem_regZeroSetSlice_iff 𝒜₂ h)

/-- For `I ⊆ J`, the inclusions of the parts `W_IJ` and of the regular zero sets at `I` commute
with the footprint maps `W_IJ → Z_I`. -/
@[simp]
theorem regZeroSetSliceFootprint_regZeroSetSliceInl {I J : Finset A} (h : I ⊆ J)
    (x : 𝒜₁.regZeroSetSlice h) :
    (𝒜₁.union 𝒜₂).regZeroSetSliceFootprint h (𝒜₁.regZeroSetSliceInl 𝒜₂ h x) =
      𝒜₁.regZeroSetInl 𝒜₂ I (𝒜₁.regZeroSetSliceFootprint h x) := by
  refine Subtype.ext ?_
  rw [coe_regZeroSetSliceFootprint_apply, coe_regZeroSetInl_apply,
    coe_regZeroSetSliceFootprint_apply, ← regLocusSliceFootprint_regLocusSliceInl]
  refine congrArg _ (Subtype.ext ?_)
  rw [coe_regZeroSetSliceInclusion_apply, coe_regLocusSliceInl_apply,
    coe_regZeroSetSliceInl_apply, coe_regZeroSetInl_apply, coe_regZeroSetSliceInclusion_apply]

/-- The square of the inclusions of the parts `W_IJ` in the regular zero sets at `J`, the
inclusion of the parts and the inclusion `Z₁_J → Z_J` commutes, as a square of morphisms of
`TopCat`. -/
theorem ofHom_subtypeVal_comp_regZeroSetInl {I J : Finset A} (h : I ⊆ J) :
    ofHom (ContinuousMap.subtypeVal (𝒜₁.regZeroSetSlice h)) ≫ ofHom (𝒜₁.regZeroSetInl 𝒜₂ J) =
      ofHom (𝒜₁.regZeroSetSliceInl 𝒜₂ h) ≫
        ofHom (ContinuousMap.subtypeVal ((𝒜₁.union 𝒜₂).regZeroSetSlice h)) :=
  congrArg ofHom (ContinuousMap.subtypeVal_comp_restrictMapsTo _ _).symm

/-- `regZeroSetSliceFootprint_regZeroSetSliceInl` as a square of morphisms of `TopCat`. -/
theorem ofHom_regZeroSetSliceInl_comp_regZeroSetSliceFootprint {I J : Finset A} (h : I ⊆ J) :
    ofHom (𝒜₁.regZeroSetSliceInl 𝒜₂ h) ≫ ofHom ((𝒜₁.union 𝒜₂).regZeroSetSliceFootprint h) =
      ofHom (𝒜₁.regZeroSetSliceFootprint h) ≫ ofHom (𝒜₁.regZeroSetInl 𝒜₂ I) := by
  ext x
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom,
    regZeroSetSliceFootprint_regZeroSetSliceInl]

/-- For `I ⊆ J`, the square of the inclusions of the parts `W_IJ` of the regular zero sets in the
slices of the regular loci, the inclusion of the parts and the inclusion of the slices commutes,
as a square of morphisms of `TopCat`. -/
theorem ofHom_regZeroSetSliceInclusion_comp_regLocusSliceInl {I J : Finset A} (h : I ⊆ J) :
    ofHom (𝒜₁.regZeroSetSliceInclusion h) ≫ ofHom (𝒜₁.regLocusSliceInl 𝒜₂ h) =
      ofHom (𝒜₁.regZeroSetSliceInl 𝒜₂ h) ≫
        ofHom ((𝒜₁.union 𝒜₂).regZeroSetSliceInclusion h) := by
  ext x
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom, coe_regLocusSliceInl_apply,
    coe_regZeroSetSliceInclusion_apply, coe_regZeroSetSliceInl_apply, coe_regZeroSetInl_apply]

/-! ### The second summand -/

/-- The inclusion `X₂_I^reg → X_I^reg` of the regular locus of `𝒜₂` in that of the union,
through `Sum.inr`. -/
noncomputable def regLocusInr (I : Finset A) : C(𝒜₂.regLocus I, (𝒜₁.union 𝒜₂).regLocus I) :=
  (⟨Sum.inr, continuous_inr⟩ : C(T₂ I, T₁ I ⊕ T₂ I)).restrictMapsTo fun _ hx ↦
    (inr_mem_regLocus_union 𝒜₁ 𝒜₂).2 hx

@[simp]
theorem coe_regLocusInr_apply (I : Finset A) (x : 𝒜₂.regLocus I) :
    (𝒜₁.regLocusInr 𝒜₂ I x : T₁ I ⊕ T₂ I) = .inr (x : T₂ I) :=
  ContinuousMap.coe_restrictMapsTo_apply _ _ _

/-- The inclusion `X₂_I^reg → X_I^reg` is an open embedding. -/
theorem isOpenEmbedding_regLocusInr (I : Finset A) : IsOpenEmbedding (𝒜₁.regLocusInr 𝒜₂ I) :=
  IsOpenEmbedding.inr.restrict_of_mem_iff fun _ ↦ inr_mem_regLocus_union 𝒜₁ 𝒜₂

/-- The inclusion `X₂_I^reg → X_I^reg` intertwines the actions of `Γ_I`. -/
@[simp]
theorem regLocusInr_regLocusAct (I : Finset A) (g : (α : I) → Γ α) (x : 𝒜₂.regLocus I) :
    𝒜₁.regLocusInr 𝒜₂ I (𝒜₂.regLocusAct I g x) =
      (𝒜₁.union 𝒜₂).regLocusAct I g (𝒜₁.regLocusInr 𝒜₂ I x) := by
  refine Subtype.ext ?_
  rw [coe_regLocusInr_apply, ImplicitAtlas.Core.coe_regLocusAct_apply,
    ImplicitAtlas.Core.coe_regLocusAct_apply, coe_regLocusInr_apply, ImplicitAtlas.unionAct_inr]

/-- A point of `X₂_I^reg` is a regular zero of the union, through `Sum.inr`, exactly when it is a
regular zero of `𝒜₂`. -/
theorem regLocusInr_mem_regZeroSet_iff (I : Finset A) (x : 𝒜₂.regLocus I) :
    𝒜₁.regLocusInr 𝒜₂ I x ∈ (𝒜₁.union 𝒜₂).regZeroSet I ↔ x ∈ 𝒜₂.regZeroSet I := by
  rw [ImplicitAtlas.Core.mem_regZeroSet, ImplicitAtlas.Core.mem_regZeroSet, coe_regLocusInr_apply,
    inr_mem_kuranishiZeroSet_union]

/-- The inclusion `Z₂_I → Z_I` of the regular zero set of `𝒜₂` in that of the union, through
`Sum.inr`. -/
noncomputable def regZeroSetInr (I : Finset A) : C(𝒜₂.regZeroSet I, (𝒜₁.union 𝒜₂).regZeroSet I) :=
  (𝒜₁.regLocusInr 𝒜₂ I).restrictMapsTo fun x hx ↦
    (𝒜₁.regLocusInr_mem_regZeroSet_iff 𝒜₂ I x).2 hx

@[simp]
theorem coe_regZeroSetInr_apply (I : Finset A) (x : 𝒜₂.regZeroSet I) :
    (𝒜₁.regZeroSetInr 𝒜₂ I x : (𝒜₁.union 𝒜₂).regLocus I) = 𝒜₁.regLocusInr 𝒜₂ I x :=
  ContinuousMap.coe_restrictMapsTo_apply _ _ _

/-- The inclusion `Z₂_I → Z_I` is an open embedding. -/
theorem isOpenEmbedding_regZeroSetInr (I : Finset A) :
    IsOpenEmbedding (𝒜₁.regZeroSetInr 𝒜₂ I) :=
  (𝒜₁.isOpenEmbedding_regLocusInr 𝒜₂ I).restrict_of_mem_iff
    (𝒜₁.regLocusInr_mem_regZeroSet_iff 𝒜₂ I)

/-- The inclusion `Z₂_I → Z_I` intertwines the actions of `Γ_I`, restricted from the regular
loci. -/
theorem regZeroSetInr_restrictAction (I : Finset A) (g : (α : I) → Γ α)
    (x : TopCat.of (𝒜₂.regZeroSet I)) :
    𝒜₁.regZeroSetInr 𝒜₂ I
        (restrictAction (Y := TopCat.of (𝒜₂.regLocus I)) (𝒜₂.regLocusAct I) (𝒜₂.regZeroSet I)
          (𝒜₂.mapsTo_regLocusAct_regZeroSet I) g x) =
      restrictAction (Y := TopCat.of ((𝒜₁.union 𝒜₂).regLocus I)) ((𝒜₁.union 𝒜₂).regLocusAct I)
        ((𝒜₁.union 𝒜₂).regZeroSet I) ((𝒜₁.union 𝒜₂).mapsTo_regLocusAct_regZeroSet I) g
        (𝒜₁.regZeroSetInr 𝒜₂ I x) := by
  refine Subtype.ext ?_
  rw [coe_regZeroSetInr_apply, restrictAction_apply_coe, restrictAction_apply_coe,
    coe_regZeroSetInr_apply, regLocusInr_regLocusAct]

/-- The square of the inclusions of the regular zero sets in the regular loci and the inclusions
`Z₂_I → Z_I` and `X₂_I^reg → X_I^reg` commutes. -/
theorem ofHom_subtypeVal_comp_regLocusInr (I : Finset A) :
    ofHom (ContinuousMap.subtypeVal (𝒜₂.regZeroSet I)) ≫ ofHom (𝒜₁.regLocusInr 𝒜₂ I) =
      ofHom (𝒜₁.regZeroSetInr 𝒜₂ I) ≫
        ofHom (ContinuousMap.subtypeVal ((𝒜₁.union 𝒜₂).regZeroSet I)) :=
  congrArg ofHom (ContinuousMap.subtypeVal_comp_restrictMapsTo _ _).symm

/-- The footprint map `Z_I → V_I` of the union sends the image of a point `x` of `Z₂_I` to the
image under `Sum.inr` of the footprint of `x` for `𝒜₂`. -/
theorem coe_regZeroSetFootprint_union_regZeroSetInr (I : Finset A) (x : 𝒜₂.regZeroSet I) :
    ((𝒜₁.union 𝒜₂).regZeroSetFootprint I (𝒜₁.regZeroSetInr 𝒜₂ I x) : X₁ ⊕ X₂) =
      .inr (𝒜₂.regZeroSetFootprint I x : X₂) := by
  rw [ImplicitAtlas.Core.coe_regZeroSetFootprint_apply,
    ImplicitAtlas.Core.coe_regZeroSetFootprint_apply]
  simp only [coe_regZeroSetInr_apply, coe_regLocusInr_apply, footprintMap_union_inr, toCore_union,
    ImplicitAtlas.Core.baseHomeomorph_union_inr]

/-- For `I ⊆ J`, a point `y` of `X₂_J^reg` lies in the slice of the union over `X_I^reg`,
through `Sum.inr`, exactly when it lies in the slice of `𝒜₂` over `X₂_I^reg`. -/
theorem regLocusInr_mem_regLocusSlice_iff {I J : Finset A} (h : I ⊆ J) (y : 𝒜₂.regLocus J) :
    𝒜₁.regLocusInr 𝒜₂ J y ∈ (𝒜₁.union 𝒜₂).regLocusSlice h ↔ y ∈ 𝒜₂.regLocusSlice h := by
  rw [mem_regLocusSlice, mem_regLocusSlice]
  -- the footprint map of the union at the image of `y`, by `footprintMap_union_inr`
  have hfp (hy : (𝒜₁.regLocusInr 𝒜₂ J y : T₁ J ⊕ T₂ J) ∈
      kuranishiZeroSet (𝒜₁.union 𝒜₂).kuranishi I J) :
      (𝒜₁.union 𝒜₂).footprintMap h ⟨_, hy⟩ =
        .inr (𝒜₂.footprintMap h ⟨y, (inr_mem_kuranishiZeroSet_union 𝒜₁ 𝒜₂).1 hy⟩) :=
    footprintMap_union_inr 𝒜₁ 𝒜₂ h y hy
  constructor
  · rintro ⟨hy, hreg⟩
    rw [hfp, inr_mem_regLocus_union] at hreg
    exact ⟨_, hreg⟩
  · rintro ⟨hy, hreg⟩
    have hy' : (𝒜₁.regLocusInr 𝒜₂ J y : T₁ J ⊕ T₂ J) ∈
        kuranishiZeroSet (𝒜₁.union 𝒜₂).kuranishi I J := by
      rw [coe_regLocusInr_apply, inr_mem_kuranishiZeroSet_union]
      exact hy
    refine ⟨hy', ?_⟩
    rw [hfp hy', inr_mem_regLocus_union]
    exact hreg

/-- For `I ⊆ J`, the slice of `X₂_J^reg` over `X₂_I^reg` is the preimage of the slice of the
union under the inclusion `X₂_J^reg → X_J^reg`. -/
theorem preimage_regLocusInr_regLocusSlice {I J : Finset A} (h : I ⊆ J) :
    𝒜₁.regLocusInr 𝒜₂ J ⁻¹' (𝒜₁.union 𝒜₂).regLocusSlice h = 𝒜₂.regLocusSlice h :=
  Set.ext (𝒜₁.regLocusInr_mem_regLocusSlice_iff 𝒜₂ h)

/-- For `I ⊆ J`, the inclusion of the slice of `X₂_J^reg` over `X₂_I^reg` in the slice of the
union over `X_I^reg`: the restriction of `X₂_J^reg → X_J^reg`. -/
noncomputable def regLocusSliceInr {I J : Finset A} (h : I ⊆ J) :
    C(𝒜₂.regLocusSlice h, (𝒜₁.union 𝒜₂).regLocusSlice h) :=
  (𝒜₁.regLocusInr 𝒜₂ J).restrictMapsTo fun y hy ↦
    (𝒜₁.regLocusInr_mem_regLocusSlice_iff 𝒜₂ h y).2 hy

@[simp]
theorem coe_regLocusSliceInr_apply {I J : Finset A} (h : I ⊆ J) (y : 𝒜₂.regLocusSlice h) :
    (𝒜₁.regLocusSliceInr 𝒜₂ h y : (𝒜₁.union 𝒜₂).regLocus J) = 𝒜₁.regLocusInr 𝒜₂ J y :=
  ContinuousMap.coe_restrictMapsTo_apply _ _ _

/-- The inclusion of the slices of the regular loci is an open embedding. -/
theorem isOpenEmbedding_regLocusSliceInr {I J : Finset A} (h : I ⊆ J) :
    IsOpenEmbedding (𝒜₁.regLocusSliceInr 𝒜₂ h) :=
  (𝒜₁.isOpenEmbedding_regLocusInr 𝒜₂ J).restrict_of_mem_iff
    (𝒜₁.regLocusInr_mem_regLocusSlice_iff 𝒜₂ h)

/-- The square of the inclusions of the slices in the regular loci at `J`, the inclusion of the
slices and the inclusion `X₂_J^reg → X_J^reg` commutes, as a square of morphisms of `TopCat`. -/
theorem ofHom_regLocusSliceInr_comp_subtypeVal {I J : Finset A} (h : I ⊆ J) :
    ofHom (𝒜₁.regLocusSliceInr 𝒜₂ h) ≫
        ofHom (ContinuousMap.subtypeVal ((𝒜₁.union 𝒜₂).regLocusSlice h)) =
      ofHom (ContinuousMap.subtypeVal (𝒜₂.regLocusSlice h)) ≫ ofHom (𝒜₁.regLocusInr 𝒜₂ J) :=
  congrArg ofHom (ContinuousMap.subtypeVal_comp_restrictMapsTo _ _)

/-- For `I ⊆ J`, the inclusions of the slices and of the regular loci at `I` commute with the
footprint maps of the slices. -/
@[simp]
theorem regLocusSliceFootprint_regLocusSliceInr {I J : Finset A} (h : I ⊆ J)
    (y : 𝒜₂.regLocusSlice h) :
    (𝒜₁.union 𝒜₂).regLocusSliceFootprint h (𝒜₁.regLocusSliceInr 𝒜₂ h y) =
      𝒜₁.regLocusInr 𝒜₂ I (𝒜₂.regLocusSliceFootprint h y) := by
  refine Subtype.ext ?_
  rw [coe_regLocusSliceFootprint_apply, coe_regLocusInr_apply, coe_regLocusSliceFootprint_apply]
  exact footprintMap_union_inr 𝒜₁ 𝒜₂ h _ _

/-- `regLocusSliceFootprint_regLocusSliceInr` as a square of morphisms of `TopCat`. -/
theorem ofHom_regLocusSliceInr_comp_regLocusSliceFootprint {I J : Finset A} (h : I ⊆ J) :
    ofHom (𝒜₁.regLocusSliceInr 𝒜₂ h) ≫ ofHom ((𝒜₁.union 𝒜₂).regLocusSliceFootprint h) =
      ofHom (𝒜₂.regLocusSliceFootprint h) ≫ ofHom (𝒜₁.regLocusInr 𝒜₂ I) := by
  ext y
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom,
    regLocusSliceFootprint_regLocusSliceInr]

/-- For `I ⊆ J`, a point `x` of `Z₂_J` lies, through `Sum.inr`, in the part `W_IJ` of `Z_J` over
`X_I^reg` exactly when it lies in the part of `Z₂_J` over `X₂_I^reg`. -/
theorem regZeroSetInr_mem_regZeroSetSlice_iff {I J : Finset A} (h : I ⊆ J)
    (x : 𝒜₂.regZeroSet J) :
    𝒜₁.regZeroSetInr 𝒜₂ J x ∈ (𝒜₁.union 𝒜₂).regZeroSetSlice h ↔ x ∈ 𝒜₂.regZeroSetSlice h := by
  rw [mem_regZeroSetSlice, mem_regZeroSetSlice, coe_regZeroSetInr_apply,
    regLocusInr_mem_regLocusSlice_iff]

/-- For `I ⊆ J`, the part of `Z₂_J` over `X₂_I^reg` is the preimage of the part `W_IJ` of `Z_J`
over `X_I^reg` under the inclusion `Z₂_J → Z_J`. -/
theorem preimage_regZeroSetInr_regZeroSetSlice {I J : Finset A} (h : I ⊆ J) :
    𝒜₁.regZeroSetInr 𝒜₂ J ⁻¹' (𝒜₁.union 𝒜₂).regZeroSetSlice h = 𝒜₂.regZeroSetSlice h :=
  Set.ext (𝒜₁.regZeroSetInr_mem_regZeroSetSlice_iff 𝒜₂ h)

/-- For `I ⊆ J`, the inclusion of the part of `Z₂_J` over `X₂_I^reg` in the part `W_IJ` of `Z_J`
over `X_I^reg`: the restriction of `Z₂_J → Z_J`. -/
noncomputable def regZeroSetSliceInr {I J : Finset A} (h : I ⊆ J) :
    C(𝒜₂.regZeroSetSlice h, (𝒜₁.union 𝒜₂).regZeroSetSlice h) :=
  (𝒜₁.regZeroSetInr 𝒜₂ J).restrictMapsTo fun x hx ↦
    (𝒜₁.regZeroSetInr_mem_regZeroSetSlice_iff 𝒜₂ h x).2 hx

@[simp]
theorem coe_regZeroSetSliceInr_apply {I J : Finset A} (h : I ⊆ J) (x : 𝒜₂.regZeroSetSlice h) :
    (𝒜₁.regZeroSetSliceInr 𝒜₂ h x : (𝒜₁.union 𝒜₂).regZeroSet J) = 𝒜₁.regZeroSetInr 𝒜₂ J x :=
  ContinuousMap.coe_restrictMapsTo_apply _ _ _

/-- The inclusion of the parts of the regular zero sets over the regular loci is an open
embedding. -/
theorem isOpenEmbedding_regZeroSetSliceInr {I J : Finset A} (h : I ⊆ J) :
    IsOpenEmbedding (𝒜₁.regZeroSetSliceInr 𝒜₂ h) :=
  (𝒜₁.isOpenEmbedding_regZeroSetInr 𝒜₂ J).restrict_of_mem_iff
    (𝒜₁.regZeroSetInr_mem_regZeroSetSlice_iff 𝒜₂ h)

/-- For `I ⊆ J`, the inclusions of the parts `W_IJ` and of the regular zero sets at `I` commute
with the footprint maps `W_IJ → Z_I`. -/
@[simp]
theorem regZeroSetSliceFootprint_regZeroSetSliceInr {I J : Finset A} (h : I ⊆ J)
    (x : 𝒜₂.regZeroSetSlice h) :
    (𝒜₁.union 𝒜₂).regZeroSetSliceFootprint h (𝒜₁.regZeroSetSliceInr 𝒜₂ h x) =
      𝒜₁.regZeroSetInr 𝒜₂ I (𝒜₂.regZeroSetSliceFootprint h x) := by
  refine Subtype.ext ?_
  rw [coe_regZeroSetSliceFootprint_apply, coe_regZeroSetInr_apply,
    coe_regZeroSetSliceFootprint_apply, ← regLocusSliceFootprint_regLocusSliceInr]
  refine congrArg _ (Subtype.ext ?_)
  rw [coe_regZeroSetSliceInclusion_apply, coe_regLocusSliceInr_apply,
    coe_regZeroSetSliceInr_apply, coe_regZeroSetInr_apply, coe_regZeroSetSliceInclusion_apply]

/-- The square of the inclusions of the parts `W_IJ` in the regular zero sets at `J`, the
inclusion of the parts and the inclusion `Z₂_J → Z_J` commutes, as a square of morphisms of
`TopCat`. -/
theorem ofHom_subtypeVal_comp_regZeroSetInr {I J : Finset A} (h : I ⊆ J) :
    ofHom (ContinuousMap.subtypeVal (𝒜₂.regZeroSetSlice h)) ≫ ofHom (𝒜₁.regZeroSetInr 𝒜₂ J) =
      ofHom (𝒜₁.regZeroSetSliceInr 𝒜₂ h) ≫
        ofHom (ContinuousMap.subtypeVal ((𝒜₁.union 𝒜₂).regZeroSetSlice h)) :=
  congrArg ofHom (ContinuousMap.subtypeVal_comp_restrictMapsTo _ _).symm

/-- `regZeroSetSliceFootprint_regZeroSetSliceInr` as a square of morphisms of `TopCat`. -/
theorem ofHom_regZeroSetSliceInr_comp_regZeroSetSliceFootprint {I J : Finset A} (h : I ⊆ J) :
    ofHom (𝒜₁.regZeroSetSliceInr 𝒜₂ h) ≫ ofHom ((𝒜₁.union 𝒜₂).regZeroSetSliceFootprint h) =
      ofHom (𝒜₂.regZeroSetSliceFootprint h) ≫ ofHom (𝒜₁.regZeroSetInr 𝒜₂ I) := by
  ext x
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom,
    regZeroSetSliceFootprint_regZeroSetSliceInr]

/-- For `I ⊆ J`, the square of the inclusions of the parts `W_IJ` of the regular zero sets in the
slices of the regular loci, the inclusion of the parts and the inclusion of the slices commutes,
as a square of morphisms of `TopCat`. -/
theorem ofHom_regZeroSetSliceInclusion_comp_regLocusSliceInr {I J : Finset A} (h : I ⊆ J) :
    ofHom (𝒜₂.regZeroSetSliceInclusion h) ≫ ofHom (𝒜₁.regLocusSliceInr 𝒜₂ h) =
      ofHom (𝒜₁.regZeroSetSliceInr 𝒜₂ h) ≫
        ofHom ((𝒜₁.union 𝒜₂).regZeroSetSliceInclusion h) := by
  ext x
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom, coe_regLocusSliceInr_apply,
    coe_regZeroSetSliceInclusion_apply, coe_regZeroSetSliceInr_apply, coe_regZeroSetInr_apply]

/-! ### The two summands together -/

/-- The images of `X₁_I^reg` and `X₂_I^reg` in the regular locus `X_I^reg` of the union are
complementary. -/
theorem isCompl_range_regLocusInl_range_regLocusInr (I : Finset A) :
    IsCompl (range (𝒜₁.regLocusInl 𝒜₂ I)) (range (𝒜₁.regLocusInr 𝒜₂ I)) := by
  refine ⟨Set.disjoint_left.2 ?_, codisjoint_iff.2 (Set.eq_univ_of_forall ?_)⟩
  · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    rw [Subtype.ext_iff, coe_regLocusInr_apply, coe_regLocusInl_apply] at hy
    exact Sum.inr_ne_inl hy
  · rintro ⟨x | y, h⟩
    · exact Or.inl ⟨⟨x, (inl_mem_regLocus_union 𝒜₁ 𝒜₂).1 h⟩, Subtype.ext (coe_regLocusInl_apply ..)⟩
    · exact Or.inr ⟨⟨y, (inr_mem_regLocus_union 𝒜₁ 𝒜₂).1 h⟩, Subtype.ext (coe_regLocusInr_apply ..)⟩

/-- The images of `Z₁_I` and `Z₂_I` in the regular zero set `Z_I` of the union are
complementary. -/
theorem isCompl_range_regZeroSetInl_range_regZeroSetInr (I : Finset A) :
    IsCompl (range (𝒜₁.regZeroSetInl 𝒜₂ I)) (range (𝒜₁.regZeroSetInr 𝒜₂ I)) := by
  refine ⟨Set.disjoint_left.2 ?_, codisjoint_iff.2 (Set.eq_univ_of_forall ?_)⟩
  · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    rw [Subtype.ext_iff, coe_regZeroSetInr_apply, coe_regZeroSetInl_apply] at hy
    exact Set.disjoint_left.1 (𝒜₁.isCompl_range_regLocusInl_range_regLocusInr 𝒜₂ I).disjoint
      ⟨_, rfl⟩ ⟨_, hy⟩
  · rintro ⟨z, hz⟩
    rcases (𝒜₁.isCompl_range_regLocusInl_range_regLocusInr 𝒜₂ I).codisjoint.top_le
      (Set.mem_univ z) with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨⟨x, (𝒜₁.regLocusInl_mem_regZeroSet_iff 𝒜₂ I x).1 hz⟩,
      Subtype.ext (coe_regZeroSetInl_apply ..)⟩
    · exact Or.inr ⟨⟨y, (𝒜₁.regLocusInr_mem_regZeroSet_iff 𝒜₂ I y).1 hz⟩,
      Subtype.ext (coe_regZeroSetInr_apply ..)⟩

end

/-! ### The maps to the bases

The maps `Z_I → X` are morphisms of `TopCat`, which asks the bases to live in the universe of the
thickenings. -/

section

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T₁ T₂ : Finset A → Type w} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₁ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₁ I ≃ₜ T₁ I)}
  {act₂ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₂ I ≃ₜ T₂ I)}
  {X₁ X₂ : Type w} [TopologicalSpace X₁] [TopologicalSpace X₂] {bd₁ : Set X₁} {bd₂ : Set X₂}
  {d : ℤ} (𝒜₁ : ImplicitAtlasWithBoundary Γ E ρ T₁ act₁ X₁ bd₁ d)
  (𝒜₂ : ImplicitAtlasWithBoundary Γ E ρ T₂ act₂ X₂ bd₂ d)

/-- The inclusion `Z₁_I → Z_I` followed by the map `Z_I → X₁ ⊕ X₂` of the union is the map
`Z₁_I → X₁` of `𝒜₁` followed by `Sum.inl`. -/
theorem regZeroSetToBase_union_regZeroSetInl (I : Finset A) (x : 𝒜₁.regZeroSet I) :
    (𝒜₁.union 𝒜₂).regZeroSetToBase I (𝒜₁.regZeroSetInl 𝒜₂ I x) =
      .inl (𝒜₁.regZeroSetToBase I x) := by
  rw [ImplicitAtlas.Core.regZeroSetToBase_apply, ImplicitAtlas.Core.regZeroSetToBase_apply,
    coe_regZeroSetFootprint_union_regZeroSetInl]

/-- `regZeroSetToBase_union_regZeroSetInl` as morphisms of `TopCat`. -/
theorem ofHom_regZeroSetInl_comp_regZeroSetToBase (I : Finset A) :
    ofHom (𝒜₁.regZeroSetInl 𝒜₂ I) ≫ (𝒜₁.union 𝒜₂).regZeroSetToBase I =
      𝒜₁.regZeroSetToBase I ≫ ofHom ⟨Sum.inl, continuous_inl⟩ := by
  ext x
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom, ContinuousMap.coe_mk]
  exact 𝒜₁.regZeroSetToBase_union_regZeroSetInl 𝒜₂ I x

/-- The inclusion `Z₂_I → Z_I` followed by the map `Z_I → X₁ ⊕ X₂` of the union is the map
`Z₂_I → X₂` of `𝒜₂` followed by `Sum.inr`. -/
theorem regZeroSetToBase_union_regZeroSetInr (I : Finset A) (x : 𝒜₂.regZeroSet I) :
    (𝒜₁.union 𝒜₂).regZeroSetToBase I (𝒜₁.regZeroSetInr 𝒜₂ I x) =
      .inr (𝒜₂.regZeroSetToBase I x) := by
  rw [ImplicitAtlas.Core.regZeroSetToBase_apply, ImplicitAtlas.Core.regZeroSetToBase_apply,
    coe_regZeroSetFootprint_union_regZeroSetInr]

/-- `regZeroSetToBase_union_regZeroSetInr` as morphisms of `TopCat`. -/
theorem ofHom_regZeroSetInr_comp_regZeroSetToBase (I : Finset A) :
    ofHom (𝒜₁.regZeroSetInr 𝒜₂ I) ≫ (𝒜₁.union 𝒜₂).regZeroSetToBase I =
      𝒜₂.regZeroSetToBase I ≫ ofHom ⟨Sum.inr, continuous_inr⟩ := by
  ext x
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom, ContinuousMap.coe_mk]
  exact 𝒜₁.regZeroSetToBase_union_regZeroSetInr 𝒜₂ I x

end

end TauCeti.ImplicitAtlasWithBoundary

end
