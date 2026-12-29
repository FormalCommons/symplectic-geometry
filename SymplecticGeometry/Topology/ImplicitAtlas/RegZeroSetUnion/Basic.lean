/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap
public import SymplecticGeometry.Topology.ImplicitAtlas.Union

/-!
# The regular zero sets of a union of atlases with boundary

Let `𝒜₁` and `𝒜₂` be implicit atlases with boundary indexed by the same set `A`, and
`𝒜₁.union 𝒜₂` their union (`SymplecticGeometry.Topology.ImplicitAtlas.Union`), whose thickening at
a finite `I ⊆ A` is `X₁_I ⊕ X₂_I`. Its regular locus, its regular zero set `Z_I` and its slices
are those of `𝒜₁` on the first summand and those of `𝒜₂` on the second.

This file views each summand as a map of thickenings to the union
(`SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap`):

* `TauCeti.ImplicitAtlasWithBoundary.thickeningMapInl`: the maps `Sum.inl : X₁_I → X₁_I ⊕ X₂_I`,
  over `Sum.inl : X₁ → X₁ ⊕ X₂`;
* `TauCeti.ImplicitAtlasWithBoundary.thickeningMapInr`: the maps `Sum.inr`, over `Sum.inr`.

Their maps are open embeddings (`isOpenEmbedding_thickeningMapInl`,
`isOpenEmbedding_thickeningMapInr`). So the maps that `TauCeti.ImplicitAtlas.Core.ThickeningMap`
derives from them, of the regular loci (`regLocusMap`), the regular zero sets (`regZeroSetMap`)
and the slices (`regLocusSliceMap`, `regZeroSetSliceMap`), are open embeddings of those of `𝒜₁`
and `𝒜₂` into those of the union. They come with the equivariance and the squares along which
the chart sheaves are compared. What is particular to a union is stated here:

* the slices of `𝒜₁` are the preimages of those of the union
  (`regLocusMap_thickeningMapInl_mem_regLocusSlice_iff`, `preimage_regLocusMap_thickeningMapInl`,
  `regZeroSetMap_thickeningMapInl_mem_regZeroSetSlice_iff`,
  `preimage_regZeroSetMap_thickeningMapInl`), and the same holds for `𝒜₂`;
* the images of the regular loci and of the regular zero sets of `𝒜₁` and `𝒜₂` are complementary
  (`isCompl_range_regLocusMap_thickeningMapInl`, `isCompl_range_regZeroSetMap_thickeningMapInl`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 3.2.1 (implicit atlases with boundary) and
  §5.2 (the disjoint union property).
-/

public section

open Set Topology

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas.Core.ThickeningMap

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

/-! ### The first summand -/

/-- The first summand of a union as a map of thickenings `𝒜₁ → 𝒜₁.union 𝒜₂` over
`Sum.inl : X₁ → X₁ ⊕ X₂`: the maps `Sum.inl : X₁_I → X₁_I ⊕ X₂_I`. -/
def thickeningMapInl :
    𝒜₁.toCore.ThickeningMap ⟨Sum.inl, continuous_inl⟩ (𝒜₁.union 𝒜₂).toCore where
  thickeningMap _ := Sum.inl
  continuous_thickeningMap _ := continuous_inl
  thickeningMap_act I γ x := (ImplicitAtlas.unionAct_inl I γ x).symm
  baseHomeomorph_thickeningMap x := by
    rw [toCore_union, ImplicitAtlas.Core.baseHomeomorph_union_inl, ContinuousMap.coe_mk]
  kuranishi_thickeningMap I α x := by
    rw [toCore_union, ImplicitAtlas.Core.kuranishi_union, ImplicitAtlas.unionKuranishi_inl]
  regLocus_subset_preimage_regLocus _ _ hx := (inl_mem_regLocus_union 𝒜₁ 𝒜₂).2 hx
  thickeningMap_footprintMap _ _ h x hx := (footprintMap_union_inl 𝒜₁ 𝒜₂ h x hx).symm

@[simp]
theorem thickeningMapInl_thickeningMap (I : Finset A) :
    (𝒜₁.thickeningMapInl 𝒜₂).thickeningMap I = Sum.inl :=
  (rfl)

/-- The maps `Sum.inl : X₁_I → X₁_I ⊕ X₂_I` of `thickeningMapInl` are open embeddings. -/
theorem isOpenEmbedding_thickeningMapInl (I : Finset A) :
    IsOpenEmbedding ((𝒜₁.thickeningMapInl 𝒜₂).thickeningMap I) := by
  rw [thickeningMapInl_thickeningMap]
  exact .inl

/-- For `I ⊆ J`, a point `y` of `X₁_J^reg` lies in the slice of the union over `X_I^reg`,
through `Sum.inl`, exactly when it lies in the slice of `𝒜₁` over `X₁_I^reg`. -/
theorem regLocusMap_thickeningMapInl_mem_regLocusSlice_iff {I J : Finset A} (h : I ⊆ J)
    (y : 𝒜₁.regLocus J) :
    (𝒜₁.thickeningMapInl 𝒜₂).regLocusMap J y ∈ (𝒜₁.union 𝒜₂).regLocusSlice h ↔
      y ∈ 𝒜₁.regLocusSlice h := by
  refine ⟨fun hy ↦ ?_, (𝒜₁.thickeningMapInl 𝒜₂).regLocusMap_mem_regLocusSlice h⟩
  obtain ⟨hy, hreg⟩ := (𝒜₁.union 𝒜₂).mem_regLocusSlice.1 hy
  have hy' : (𝒜₁.thickeningMapInl 𝒜₂).thickeningMap J y ∈
      kuranishiZeroSet (𝒜₁.union 𝒜₂).kuranishi I J := by
    rwa [← coe_regLocusMap_apply]
  have hz : (⟨_, hy⟩ : kuranishiZeroSet (𝒜₁.union 𝒜₂).kuranishi I J) = ⟨_, hy'⟩ :=
    Subtype.ext (coe_regLocusMap_apply ..)
  have hy₁ := (𝒜₁.thickeningMapInl 𝒜₂).thickeningMap_mem_kuranishiZeroSet_iff.1 hy'
  refine 𝒜₁.mem_regLocusSlice.2 ⟨hy₁, ?_⟩
  rwa [hz, ← (𝒜₁.thickeningMapInl 𝒜₂).thickeningMap_footprintMap h ⟨_, hy₁⟩,
    thickeningMapInl_thickeningMap, inl_mem_regLocus_union] at hreg

/-- For `I ⊆ J`, the slice of `X₁_J^reg` over `X₁_I^reg` is the preimage of the slice of the
union under the inclusion `X₁_J^reg → X_J^reg`. -/
theorem preimage_regLocusMap_thickeningMapInl {I J : Finset A} (h : I ⊆ J) :
    (𝒜₁.thickeningMapInl 𝒜₂).regLocusMap J ⁻¹' (𝒜₁.union 𝒜₂).regLocusSlice h =
      𝒜₁.regLocusSlice h :=
  Set.ext (𝒜₁.regLocusMap_thickeningMapInl_mem_regLocusSlice_iff 𝒜₂ h)

/-- For `I ⊆ J`, a point `x` of `Z₁_J` lies, through `Sum.inl`, in the part `W_IJ` of `Z_J` over
`X_I^reg` exactly when it lies in the part of `Z₁_J` over `X₁_I^reg`. -/
theorem regZeroSetMap_thickeningMapInl_mem_regZeroSetSlice_iff {I J : Finset A} (h : I ⊆ J)
    (x : 𝒜₁.regZeroSet J) :
    (𝒜₁.thickeningMapInl 𝒜₂).regZeroSetMap J x ∈ (𝒜₁.union 𝒜₂).regZeroSetSlice h ↔
      x ∈ 𝒜₁.regZeroSetSlice h := by
  rw [mem_regZeroSetSlice, mem_regZeroSetSlice, coe_regZeroSetMap_apply,
    regLocusMap_thickeningMapInl_mem_regLocusSlice_iff]

/-- For `I ⊆ J`, the part of `Z₁_J` over `X₁_I^reg` is the preimage of the part `W_IJ` of `Z_J`
over `X_I^reg` under the inclusion `Z₁_J → Z_J`. -/
theorem preimage_regZeroSetMap_thickeningMapInl {I J : Finset A} (h : I ⊆ J) :
    (𝒜₁.thickeningMapInl 𝒜₂).regZeroSetMap J ⁻¹' (𝒜₁.union 𝒜₂).regZeroSetSlice h =
      𝒜₁.regZeroSetSlice h :=
  Set.ext (𝒜₁.regZeroSetMap_thickeningMapInl_mem_regZeroSetSlice_iff 𝒜₂ h)

/-! ### The second summand -/

/-- The second summand of a union as a map of thickenings `𝒜₂ → 𝒜₁.union 𝒜₂` over
`Sum.inr : X₂ → X₁ ⊕ X₂`: the maps `Sum.inr : X₂_I → X₁_I ⊕ X₂_I`. -/
def thickeningMapInr :
    𝒜₂.toCore.ThickeningMap ⟨Sum.inr, continuous_inr⟩ (𝒜₁.union 𝒜₂).toCore where
  thickeningMap _ := Sum.inr
  continuous_thickeningMap _ := continuous_inr
  thickeningMap_act I γ x := (ImplicitAtlas.unionAct_inr I γ x).symm
  baseHomeomorph_thickeningMap x := by
    rw [toCore_union, ImplicitAtlas.Core.baseHomeomorph_union_inr, ContinuousMap.coe_mk]
  kuranishi_thickeningMap I α x := by
    rw [toCore_union, ImplicitAtlas.Core.kuranishi_union, ImplicitAtlas.unionKuranishi_inr]
  regLocus_subset_preimage_regLocus _ _ hx := (inr_mem_regLocus_union 𝒜₁ 𝒜₂).2 hx
  thickeningMap_footprintMap _ _ h x hx := (footprintMap_union_inr 𝒜₁ 𝒜₂ h x hx).symm

@[simp]
theorem thickeningMapInr_thickeningMap (I : Finset A) :
    (𝒜₁.thickeningMapInr 𝒜₂).thickeningMap I = Sum.inr :=
  (rfl)

/-- The maps `Sum.inr : X₂_I → X₁_I ⊕ X₂_I` of `thickeningMapInr` are open embeddings. -/
theorem isOpenEmbedding_thickeningMapInr (I : Finset A) :
    IsOpenEmbedding ((𝒜₁.thickeningMapInr 𝒜₂).thickeningMap I) := by
  rw [thickeningMapInr_thickeningMap]
  exact .inr

/-- For `I ⊆ J`, a point `y` of `X₂_J^reg` lies in the slice of the union over `X_I^reg`,
through `Sum.inr`, exactly when it lies in the slice of `𝒜₂` over `X₂_I^reg`. -/
theorem regLocusMap_thickeningMapInr_mem_regLocusSlice_iff {I J : Finset A} (h : I ⊆ J)
    (y : 𝒜₂.regLocus J) :
    (𝒜₁.thickeningMapInr 𝒜₂).regLocusMap J y ∈ (𝒜₁.union 𝒜₂).regLocusSlice h ↔
      y ∈ 𝒜₂.regLocusSlice h := by
  refine ⟨fun hy ↦ ?_, (𝒜₁.thickeningMapInr 𝒜₂).regLocusMap_mem_regLocusSlice h⟩
  obtain ⟨hy, hreg⟩ := (𝒜₁.union 𝒜₂).mem_regLocusSlice.1 hy
  have hy' : (𝒜₁.thickeningMapInr 𝒜₂).thickeningMap J y ∈
      kuranishiZeroSet (𝒜₁.union 𝒜₂).kuranishi I J := by
    rwa [← coe_regLocusMap_apply]
  have hz : (⟨_, hy⟩ : kuranishiZeroSet (𝒜₁.union 𝒜₂).kuranishi I J) = ⟨_, hy'⟩ :=
    Subtype.ext (coe_regLocusMap_apply ..)
  have hy₂ := (𝒜₁.thickeningMapInr 𝒜₂).thickeningMap_mem_kuranishiZeroSet_iff.1 hy'
  refine 𝒜₂.mem_regLocusSlice.2 ⟨hy₂, ?_⟩
  rwa [hz, ← (𝒜₁.thickeningMapInr 𝒜₂).thickeningMap_footprintMap h ⟨_, hy₂⟩,
    thickeningMapInr_thickeningMap, inr_mem_regLocus_union] at hreg

/-- For `I ⊆ J`, the slice of `X₂_J^reg` over `X₂_I^reg` is the preimage of the slice of the
union under the inclusion `X₂_J^reg → X_J^reg`. -/
theorem preimage_regLocusMap_thickeningMapInr {I J : Finset A} (h : I ⊆ J) :
    (𝒜₁.thickeningMapInr 𝒜₂).regLocusMap J ⁻¹' (𝒜₁.union 𝒜₂).regLocusSlice h =
      𝒜₂.regLocusSlice h :=
  Set.ext (𝒜₁.regLocusMap_thickeningMapInr_mem_regLocusSlice_iff 𝒜₂ h)

/-- For `I ⊆ J`, a point `x` of `Z₂_J` lies, through `Sum.inr`, in the part `W_IJ` of `Z_J` over
`X_I^reg` exactly when it lies in the part of `Z₂_J` over `X₂_I^reg`. -/
theorem regZeroSetMap_thickeningMapInr_mem_regZeroSetSlice_iff {I J : Finset A} (h : I ⊆ J)
    (x : 𝒜₂.regZeroSet J) :
    (𝒜₁.thickeningMapInr 𝒜₂).regZeroSetMap J x ∈ (𝒜₁.union 𝒜₂).regZeroSetSlice h ↔
      x ∈ 𝒜₂.regZeroSetSlice h := by
  rw [mem_regZeroSetSlice, mem_regZeroSetSlice, coe_regZeroSetMap_apply,
    regLocusMap_thickeningMapInr_mem_regLocusSlice_iff]

/-- For `I ⊆ J`, the part of `Z₂_J` over `X₂_I^reg` is the preimage of the part `W_IJ` of `Z_J`
over `X_I^reg` under the inclusion `Z₂_J → Z_J`. -/
theorem preimage_regZeroSetMap_thickeningMapInr {I J : Finset A} (h : I ⊆ J) :
    (𝒜₁.thickeningMapInr 𝒜₂).regZeroSetMap J ⁻¹' (𝒜₁.union 𝒜₂).regZeroSetSlice h =
      𝒜₂.regZeroSetSlice h :=
  Set.ext (𝒜₁.regZeroSetMap_thickeningMapInr_mem_regZeroSetSlice_iff 𝒜₂ h)

/-! ### The two summands together -/

/-- The images of `X₁_I^reg` and `X₂_I^reg` in the regular locus `X_I^reg` of the union are
complementary. -/
theorem isCompl_range_regLocusMap_thickeningMapInl (I : Finset A) :
    IsCompl (range ((𝒜₁.thickeningMapInl 𝒜₂).regLocusMap I))
      (range ((𝒜₁.thickeningMapInr 𝒜₂).regLocusMap I)) := by
  refine ⟨Set.disjoint_left.2 ?_, codisjoint_iff.2 (Set.eq_univ_of_forall ?_)⟩
  · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    rw [Subtype.ext_iff, coe_regLocusMap_apply, coe_regLocusMap_apply,
      thickeningMapInl_thickeningMap, thickeningMapInr_thickeningMap] at hy
    exact Sum.inr_ne_inl hy
  · rintro ⟨x | y, h⟩
    · refine Or.inl ⟨⟨x, (inl_mem_regLocus_union 𝒜₁ 𝒜₂).1 h⟩, Subtype.ext ?_⟩
      rw [coe_regLocusMap_apply, thickeningMapInl_thickeningMap]
    · refine Or.inr ⟨⟨y, (inr_mem_regLocus_union 𝒜₁ 𝒜₂).1 h⟩, Subtype.ext ?_⟩
      rw [coe_regLocusMap_apply, thickeningMapInr_thickeningMap]

/-- The images of `Z₁_I` and `Z₂_I` in the regular zero set `Z_I` of the union are
complementary. -/
theorem isCompl_range_regZeroSetMap_thickeningMapInl (I : Finset A) :
    IsCompl (range ((𝒜₁.thickeningMapInl 𝒜₂).regZeroSetMap I))
      (range ((𝒜₁.thickeningMapInr 𝒜₂).regZeroSetMap I)) := by
  refine ⟨Set.disjoint_left.2 ?_, codisjoint_iff.2 (Set.eq_univ_of_forall ?_)⟩
  · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    rw [Subtype.ext_iff, coe_regZeroSetMap_apply, coe_regZeroSetMap_apply] at hy
    exact Set.disjoint_left.1 (𝒜₁.isCompl_range_regLocusMap_thickeningMapInl 𝒜₂ I).disjoint
      ⟨_, rfl⟩ ⟨_, hy⟩
  · rintro ⟨z, hz⟩
    rcases (𝒜₁.isCompl_range_regLocusMap_thickeningMapInl 𝒜₂ I).codisjoint.top_le
      (Set.mem_univ z) with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨⟨x, ((𝒜₁.thickeningMapInl 𝒜₂).regLocusMap_mem_regZeroSet_iff I x).1 hz⟩,
        Subtype.ext (coe_regZeroSetMap_apply ..)⟩
    · exact Or.inr ⟨⟨y, ((𝒜₁.thickeningMapInr 𝒜₂).regLocusMap_mem_regZeroSet_iff I y).1 hz⟩,
        Subtype.ext (coe_regZeroSetMap_apply ..)⟩

end TauCeti.ImplicitAtlasWithBoundary

end
