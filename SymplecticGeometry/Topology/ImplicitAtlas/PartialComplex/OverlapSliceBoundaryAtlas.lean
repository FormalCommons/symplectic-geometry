/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Slice.Footprint
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.OverlapSliceOrientation

/-!
# The zeros of the boundary atlas above `V_I ∩ V_J`

Let `𝒜` be an implicit atlas with boundary and `𝒜' = 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary`
its boundary atlas. For finite sets `I`, `J` of indices, write `L_(I,J)` for the preimage in the
regular zero set `Z_J` of the open `footprintInter J I` of `V_J` (the zeros whose footprint lies in
`V_I ∩ V_J`), the space on which `regZeroSetOverlapAct I J` lets `Γ_J` act, and `L'_(I,J)` for the
same space of `𝒜'`. For `I ⊆ J`, `L = L_(I,J)` and `P = L_(J,I)` are the spaces of
`PartialComplex/OverlapSliceOrientation.lean`, related by the footprint map
`p = regZeroSetOverlapHom h : L → P` and included in the slice `Y_IJ = regLocusSlice h` by
`c = regZeroSetOverlapSliceMap h`. Write `U_I = footprintInter I J`, an open of `V_I`,
`q : P → U_I` for the footprint map, and `U'_I`, `q'` for those of `𝒜'`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapBoundaryAtlasInclusion I J`: the inclusion
  `L'_(I,J) → L_(I,J)` in `TopCat`, the restriction of the inclusion
  `regZeroSetBoundaryAtlasInclusion J : Z'_J → Z_J`. It is `ι_L` for the pair `(I, J)` and `ι_P`
  for the pair `(J, I)`. It is an embedding
  (`isEmbedding_regZeroSetOverlapBoundaryAtlasInclusion`), commutes with the inclusions into the
  regular zero sets (`regZeroSetOverlapBoundaryAtlasInclusion_comp_ofHomVal`), and is
  equivariant for the actions of `Γ_J`
  (`regZeroSetOverlapBoundaryAtlasInclusion_restrictAction`).
* `TauCeti.ImplicitAtlasWithBoundary.footprintInterBoundaryInclusion I J`: the inclusion
  `j : U'_I → U_I` in `TopCat`, the restriction of `footprintBoundaryInclusion I : ∂V_I → V_I`,
  with the square `q' ≫ j = ι_P ≫ q`
  (`ofHomRestrictPreimage_comp_footprintInterBoundaryInclusion`).
* `regZeroSetOverlapBoundaryAtlasInclusion_comp_regZeroSetOverlapInclusion`: for `I ⊆ J`, `ι_L`
  followed by the inclusion `L → W_IJ` is the inclusion `L' → W'_IJ` followed by the inclusion of
  the parts `regZeroSetSliceBoundaryAtlasInclusion h`. The next two squares follow from it.
* `regZeroSetOverlapBoundaryAtlasInclusion_comp_regZeroSetOverlapSliceMap`: for `I ⊆ J`, `ι_L`
  followed by `c` is `c'` followed by the inclusion of the slices
  `regLocusSliceBoundaryAtlasInclusion h`.
* `regZeroSetOverlapHom_comp_regZeroSetOverlapBoundaryAtlasInclusion`: for `I ⊆ J`, `p'` followed
  by `ι_P` is `ι_L` followed by `p`.
* `regZeroSetOverlapHom_comp_ofHomRestrictPreimage_comp_footprintInterBoundaryInclusion`: for
  `I ⊆ J`, `(p' ≫ q') ≫ j` is `ι_L ≫ (p ≫ q)`.
* `regZeroSetOverlapBoundaryAtlasInclusion_comp_regZeroSetOverlapSliceMap_eq_boundary`: where
  `halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`, `ι_L` followed by `c` is `c'` followed by the
  inverse of `regLocusSliceBoundaryHomeomorph h hf` and the inclusion of the manifold boundary of
  `Y_IJ`, charted by `isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf`, into
  `Y_IJ`: so `c` sends the image of `ι_L` into that boundary.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1
  (implicit atlases with boundary) and 3.2.3 (the boundary atlas), as context.
-/

public section

open CategoryTheory TopCat TopologicalSpace SymplecticGeometry

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

section Inclusion

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- The inclusion `regZeroSetBoundaryAtlasInclusion J : Z'_J → Z_J` maps the zeros of the boundary
atlas whose footprint lies in `V_J ∩ V_I` to zeros of `𝒜` with the same property, since the
footprint of a zero of the boundary atlas is that of its image
(`regZeroSetFootprint_comp_footprintBoundaryInclusion`). -/
theorem mapsTo_regZeroSetBoundaryAtlasInclusion_map_footprintInter (I J : Finset A) :
    Set.MapsTo (𝒜.regZeroSetBoundaryAtlasInclusion J)
      ((Opens.map (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint J))).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintInter J I))
      ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I)) := by
  intro z hz
  rw [SetLike.mem_coe, mem_map_footprintInter] at hz ⊢
  have hφ := ConcreteCategory.congr_hom (𝒜.regZeroSetFootprint_comp_footprintBoundaryInclusion J) z
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom] at hφ
  rw [← hφ, coe_footprintBoundaryInclusion_apply]
  exact 𝒜.coe_mem_footprint_of_mem_footprint_boundaryAtlas I ⟨_, hz⟩

/-- **The inclusion of the zeros above `V_I ∩ V_J`.** The inclusion of the preimage `L'_(I,J)` of
`footprintInter J I` in the regular zero set `Z'_J` of the boundary atlas into the preimage
`L_(I,J)` of `footprintInter J I` in `Z_J`, in `TopCat`: the restriction of
`regZeroSetBoundaryAtlasInclusion J`. -/
noncomputable def regZeroSetOverlapBoundaryAtlasInclusion (I J : Finset A) :
    TopCat.of ((Opens.map
        (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint J))).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintInter J I)) ⟶
      TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I)) :=
  ofHom ((𝒜.regZeroSetBoundaryAtlasInclusion J).restrictMapsTo
    (𝒜.mapsTo_regZeroSetBoundaryAtlasInclusion_map_footprintInter I J))

theorem regZeroSetOverlapBoundaryAtlasInclusion_def (I J : Finset A) :
    𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J =
      ofHom ((𝒜.regZeroSetBoundaryAtlasInclusion J).restrictMapsTo
        (𝒜.mapsTo_regZeroSetBoundaryAtlasInclusion_map_footprintInter I J)) :=
  (rfl)

-- Not `@[simp]`: the types in this left-hand side contain `(TopCat.of S).carrier` for subtypes
-- `S`, which simp reduces to `S` in the goal but not when it indexes a lemma, so it never matches.
/-- The inclusion `regZeroSetOverlapBoundaryAtlasInclusion I J` is
`regZeroSetBoundaryAtlasInclusion J` on points. -/
theorem coe_regZeroSetOverlapBoundaryAtlasInclusion_apply (I J : Finset A)
    (z : TopCat.of ((Opens.map
      (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint J))).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintInter J I))) :
    (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J z : 𝒜.regZeroSet J) =
      𝒜.regZeroSetBoundaryAtlasInclusion J z := by
  rw [regZeroSetOverlapBoundaryAtlasInclusion_def, ConcreteCategory.hom_ofHom,
    ContinuousMap.coe_restrictMapsTo_apply]

/-- The inclusion `regZeroSetOverlapBoundaryAtlasInclusion I J` is a topological embedding, as the
restriction of the embedding `regZeroSetBoundaryAtlasInclusion J`
(`isEmbedding_regZeroSetBoundaryAtlasInclusion`). -/
theorem isEmbedding_regZeroSetOverlapBoundaryAtlasInclusion (I J : Finset A) :
    Topology.IsEmbedding (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J) := by
  rw [regZeroSetOverlapBoundaryAtlasInclusion_def, ConcreteCategory.hom_ofHom]
  exact ContinuousMap.isEmbedding_restrictMapsTo
    (𝒜.isEmbedding_regZeroSetBoundaryAtlasInclusion J) _

/-- **The square of inclusions into the regular zero sets**: the inclusion
`regZeroSetOverlapBoundaryAtlasInclusion I J` followed by the inclusion `L_(I,J) → Z_J` is the
inclusion `L'_(I,J) → Z'_J` followed by `regZeroSetBoundaryAtlasInclusion J`. -/
theorem regZeroSetOverlapBoundaryAtlasInclusion_comp_ofHomVal (I J : Finset A) :
    𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J ≫
        ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I)).ofHomVal =
      ((Opens.map (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint J))).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintInter J I)).ofHomVal ≫
        ofHom (𝒜.regZeroSetBoundaryAtlasInclusion J) := by
  refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom]
  exact 𝒜.coe_regZeroSetOverlapBoundaryAtlasInclusion_apply I J z

/-- **The inclusion of the zeros above `V_I ∩ V_J` is equivariant**: it intertwines the actions
`regZeroSetOverlapAct I J` of `g ∈ Γ_J` on `L'_(I,J)` and on `L_(I,J)`, as
`regZeroSetBoundaryAtlasInclusion_restrictAction` does on the regular zero sets. -/
theorem regZeroSetOverlapBoundaryAtlasInclusion_restrictAction (I J : Finset A)
    (g : (α : J) → Γ α)
    (z : TopCat.of ((Opens.map
      (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint J))).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintInter J I))) :
    𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapAct I J g z) =
      𝒜.regZeroSetOverlapAct I J g (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J z) :=
  Opens.restrictAction_comp_apply_of_comm (π := MonoidHom.id _)
    (𝒜.regZeroSetBoundaryAtlasInclusion_restrictAction J)
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.mapsTo_regZeroSetAct_map_footprintInter I J)
    (𝒜.mapsTo_regZeroSetAct_map_footprintInter I J)
    (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_ofHomVal I J).symm g z

/-- The inclusion `i_I : ∂V_I → V_I` maps the open `footprintInter I J` of the regular footprint
of the boundary atlas into the open `footprintInter I J` of `V_I`, since it keeps each point of
`X`. -/
theorem mapsTo_footprintBoundaryInclusion_footprintInter (I J : Finset A) :
    Set.MapsTo (𝒜.footprintBoundaryInclusion I)
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintInter I J)
      (𝒜.footprintInter I J) := by
  intro y hy
  rw [SetLike.mem_coe, mem_footprintInter] at hy ⊢
  rw [coe_footprintBoundaryInclusion_apply]
  exact 𝒜.coe_mem_footprint_of_mem_footprint_boundaryAtlas J ⟨_, hy⟩

/-- **The inclusion `U'_I → U_I`** of the open `footprintInter I J` of the regular footprint of
the boundary atlas into the open `footprintInter I J` of `V_I`, in `TopCat`: the restriction of
the inclusion `footprintBoundaryInclusion I : ∂V_I → V_I`. -/
noncomputable def footprintInterBoundaryInclusion (I J : Finset A) :
    TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintInter I J) ⟶
      TopCat.of (𝒜.footprintInter I J) :=
  ofHom ((𝒜.footprintBoundaryInclusion I).restrictMapsTo
    (𝒜.mapsTo_footprintBoundaryInclusion_footprintInter I J))

theorem footprintInterBoundaryInclusion_def (I J : Finset A) :
    𝒜.footprintInterBoundaryInclusion I J =
      ofHom ((𝒜.footprintBoundaryInclusion I).restrictMapsTo
        (𝒜.mapsTo_footprintBoundaryInclusion_footprintInter I J)) :=
  (rfl)

/-- The inclusion `footprintInterBoundaryInclusion I J` is `footprintBoundaryInclusion I` on
points. -/
theorem coe_footprintInterBoundaryInclusion_apply (I J : Finset A)
    (y : TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintInter I J)) :
    (𝒜.footprintInterBoundaryInclusion I J y : 𝒜.footprint I) =
      𝒜.footprintBoundaryInclusion I y := by
  rw [footprintInterBoundaryInclusion_def, ConcreteCategory.hom_ofHom,
    ContinuousMap.coe_restrictMapsTo_apply]

/-- **The square of the footprint maps over `U_I`**: the footprint map `q' : P' → U'_I` of the
boundary atlas followed by the inclusion `U'_I → U_I` is the inclusion
`ι_P = regZeroSetOverlapBoundaryAtlasInclusion J I` followed by the footprint map `q : P → U_I`. -/
theorem ofHomRestrictPreimage_comp_footprintInterBoundaryInclusion (I J : Finset A) :
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintInter I J).ofHomRestrictPreimage
        (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I)) ≫
        𝒜.footprintInterBoundaryInclusion I J =
      𝒜.regZeroSetOverlapBoundaryAtlasInclusion J I ≫
        (𝒜.footprintInter I J).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint I)) := by
  refine ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    coe_footprintInterBoundaryInclusion_apply, Opens.coe_ofHomRestrictPreimage_apply,
    Opens.coe_ofHomRestrictPreimage_apply, coe_regZeroSetOverlapBoundaryAtlasInclusion_apply]
  exact 𝒜.regZeroSetFootprint_comp_footprintBoundaryInclusion_apply I z

end Inclusion

section Slice

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- **The square of `ι_L` and the inclusions into the parts `W_IJ`**, for `I ⊆ J`: the inclusion
`ι_L = regZeroSetOverlapBoundaryAtlasInclusion I J` followed by the inclusion
`regZeroSetOverlapInclusion h : L → W_IJ` is the inclusion `L' → W'_IJ` of the boundary atlas
followed by the inclusion of the parts `regZeroSetSliceBoundaryAtlasInclusion h`. -/
theorem regZeroSetOverlapBoundaryAtlasInclusion_comp_regZeroSetOverlapInclusion {I J : Finset A}
    (h : I ⊆ J) :
    𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J ≫ 𝒜.regZeroSetOverlapInclusion h =
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapInclusion h ≫
        ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h) := by
  ext z
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom,
    coe_regZeroSetOverlapInclusion_apply, coe_regZeroSetSliceBoundaryAtlasInclusion_apply,
    coe_regZeroSetOverlapInclusion_apply, coe_regZeroSetOverlapBoundaryAtlasInclusion_apply]

/-- **The square of `ι_L` and the inclusions into the slices**, for `I ⊆ J`: the inclusion
`ι_L = regZeroSetOverlapBoundaryAtlasInclusion I J` followed by `c = regZeroSetOverlapSliceMap h`
is the map `c'` of the boundary atlas followed by the inclusion of the slices
`regLocusSliceBoundaryAtlasInclusion h`. -/
theorem regZeroSetOverlapBoundaryAtlasInclusion_comp_regZeroSetOverlapSliceMap {I J : Finset A}
    (h : I ⊆ J) :
    𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J ≫ 𝒜.regZeroSetOverlapSliceMap h =
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapSliceMap h ≫
        ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h) := by
  rw [regZeroSetOverlapSliceMap_def, regZeroSetOverlapSliceMap_def, ← Category.assoc,
    regZeroSetOverlapBoundaryAtlasInclusion_comp_regZeroSetOverlapInclusion, Category.assoc,
    ← ofHom_comp, regZeroSetSliceInclusion_comp_regZeroSetSliceBoundaryAtlasInclusion, ofHom_comp,
    Category.assoc]

/-- **The square of `ι_L`, `ι_P` and the footprint maps**, for `I ⊆ J`: the footprint map
`p' = regZeroSetOverlapHom h` of the boundary atlas followed by
`ι_P = regZeroSetOverlapBoundaryAtlasInclusion J I` is
`ι_L = regZeroSetOverlapBoundaryAtlasInclusion I J` followed by the footprint map `p` of `𝒜`. -/
theorem regZeroSetOverlapHom_comp_regZeroSetOverlapBoundaryAtlasInclusion {I J : Finset A}
    (h : I ⊆ J) :
    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapHom h ≫
        𝒜.regZeroSetOverlapBoundaryAtlasInclusion J I =
      𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J ≫ 𝒜.regZeroSetOverlapHom h := by
  ext z
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    coe_regZeroSetOverlapBoundaryAtlasInclusion_apply,
    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.coe_regZeroSetOverlapHom_apply,
    𝒜.coe_regZeroSetOverlapHom_apply,
    ← ConcreteCategory.comp_apply (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J),
    regZeroSetOverlapBoundaryAtlasInclusion_comp_regZeroSetOverlapInclusion,
    ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom,
    ← ContinuousMap.comp_apply (𝒜.regZeroSetSliceFootprint h),
    regZeroSetSliceFootprint_comp_regZeroSetSliceBoundaryAtlasInclusion, ContinuousMap.comp_apply]

/-- **The square of `ι_L` and the footprint maps to `U_I`**, for `I ⊆ J`: the footprint map
`p' ≫ q' : L' → U'_I` of the boundary atlas followed by the inclusion `U'_I → U_I` is the
inclusion `ι_L = regZeroSetOverlapBoundaryAtlasInclusion I J` followed by `p ≫ q : L → U_I`. -/
theorem regZeroSetOverlapHom_comp_ofHomRestrictPreimage_comp_footprintInterBoundaryInclusion
    {I J : Finset A} (h : I ⊆ J) :
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapHom h ≫
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintInter I J).ofHomRestrictPreimage
          (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I))) ≫
        𝒜.footprintInterBoundaryInclusion I J =
      𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J ≫ 𝒜.regZeroSetOverlapHom h ≫
        (𝒜.footprintInter I J).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint I)) := by
  rw [Category.assoc, ofHomRestrictPreimage_comp_footprintInterBoundaryInclusion,
    reassoc_of% 𝒜.regZeroSetOverlapHom_comp_regZeroSetOverlapBoundaryAtlasInclusion h]

/-- **The points of `c ∘ ι_L` lie on the boundary of the slice.** For `I ⊆ J` with
`hf : halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`, the inclusion
`ι_L = regZeroSetOverlapBoundaryAtlasInclusion I J` followed by
`c = regZeroSetOverlapSliceMap h` is the map `c'` of the boundary atlas, followed by the inverse
of `regLocusSliceBoundaryHomeomorph h hf` and the inclusion into `Y_IJ = regLocusSlice h` of its
manifold boundary, for the charts of
`isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf`. -/
theorem regZeroSetOverlapBoundaryAtlasInclusion_comp_regZeroSetOverlapSliceMap_eq_boundary
    {I J : Finset A} (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
    𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J ≫ 𝒜.regZeroSetOverlapSliceMap h =
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapSliceMap h ≫
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (𝒜.regLocusSliceBoundaryHomeomorph h hf)).inv ≫
        ofHom (ContinuousMap.subtypeVal
          (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
            (𝒜.regLocusSlice h))) := by
  rw [regZeroSetOverlapBoundaryAtlasInclusion_comp_regZeroSetOverlapSliceMap, (Iso.inv_comp_eq _).2
    (𝒜.isoOfHomeo_hom_regLocusSliceBoundaryHomeomorph_comp_regLocusSliceBoundaryAtlasInclusion
      h hf).symm]

end Slice

end TauCeti.ImplicitAtlasWithBoundary

end
