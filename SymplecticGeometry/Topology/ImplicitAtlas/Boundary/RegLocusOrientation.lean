/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.RegLocusBoundary
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.HomeomorphFinrank

/-!
# The orientation sheaf of the boundary of a regular locus, read in the boundary atlas

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`, Pardon,
Definition 3.2.1), `I` a finite set of indices, and `N = regLocusDim I` the dimension of the
regular locus `X_I^reg`, with its charts `regLocusChartedSpace I`. Where `N ≥ 1`, that is where the
functional `f = halfSpaceFunctionalOrZero N` is nonzero, the model of `X_I^reg` is the half-space
model of `f` (`SymplecticGeometry.halfSpaceModelWithCorners_halfSpaceFunctionalOrZero`), and its
manifold boundary `∂X_I^reg` is charted on the hyperplane `ker f`
(`ContinuousLinearMap.halfSpaceBoundaryChartedSpace`): this is the boundary on which
`SymplecticGeometry.orientationSheafBoundaryMap` takes its values.

The same points form the regular locus of the boundary atlas
(`TauCeti.ImplicitAtlasWithBoundary.boundaryAtlas`, Pardon, Definition 3.2.3), which has charts of
its own, of dimension `N - 1`. This file identifies the orientation sheaves (Pardon,
Definition A.6.2) of the two, compatibly with the actions of `Γ_I`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regLocusDim_boundaryAtlas`: the regular locus of the boundary
  atlas has dimension `regLocusDim I - 1`.
* `TauCeti.ImplicitAtlasWithBoundary.interior_regLocus_boundaryAtlas`: it has no manifold boundary.
* `TauCeti.ImplicitAtlasWithBoundary.halfSpaceFunctionalOrZero_regLocusDim_ne_zero`: the
  regular locus of the boundary atlas has points only where `regLocusDim I ≠ 0`, which gives the
  hypothesis of the next item from a point; where `regLocusDim I = 0` it is empty
  (`TauCeti.ImplicitAtlasWithBoundary.isEmpty_regLocus_boundaryAtlas_of_eq_zero`).
* `TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryHomeomorph`: the homeomorphism of `∂X_I^reg`
  onto the regular locus of the boundary atlas, `x ↦ x`, from
  `TauCeti.ImplicitAtlasWithBoundary.isOpenEmbedding_regLocusBoundaryInclusion` and
  `TauCeti.ImplicitAtlasWithBoundary.range_regLocusBoundaryInclusion`; it commutes with the
  actions of `Γ_I` (`TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryHomeomorph_act`).
* `TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryOrientationSheafIso`: the transport
  `SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEq` of the orientation sheaf of
  `∂X_I^reg`, charted on `ker f`, to that of the regular locus of the boundary atlas, both being
  of dimension `N - 1` and without boundary.
* `TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryOrientationStalkIso`: its stalk isomorphisms,
  with their value on germs (`germ_regLocusBoundaryOrientationStalkIso_hom`).
* `TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryOrientationStalkIso_hom_comp_act`: the stalk
  isomorphisms commute with the actions of `g ∈ Γ_I`: the restriction to `∂X_I^reg`
  (`Homeomorph.restrictModelWithCornersBoundary`) of the action on `X_I^reg`, and the action on
  the regular locus of the boundary atlas.

Taking the functional `f` as the hypothesis `halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`,
rather than writing `regLocusDim I = m + 1`, keeps the dimension `regLocusDim I` in every
statement, as in the charts `regLocusChartedSpace I`, so that these results apply to
`orientationSheafBoundaryMap` for `X_I^reg` with no rewriting of the dimension.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1,
  3.2.3 and A.6.2.
-/

public section

noncomputable section

open Set Topology CategoryTheory TopologicalSpace

open scoped Manifold

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open SymplecticGeometry

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- The regular locus of the boundary atlas at `I` has dimension `regLocusDim I - 1`: the boundary
atlas has virtual dimension `d - 1`. Where `d + m_I ≤ 0` both dimensions are `0`. -/
theorem regLocusDim_boundaryAtlas (I : Finset A) :
    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I = 𝒜.regLocusDim I - 1 := by
  rw [regLocusDim_def, regLocusDim_def]
  omega

/-- The regular locus of the boundary atlas, with its charts, has no manifold boundary: its
manifold interior is all of it, as the boundary atlas has empty boundaries. -/
theorem interior_regLocus_boundaryAtlas (I : Finset A) :
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (modelWithCornersHalfSpaceOrSelf
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)).interior
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I) = univ := by
  rw [interior_regLocus]
  simp

/-- The manifold boundary of `X_I^reg` for the half-space model of
`halfSpaceFunctionalOrZero (regLocusDim I)`, where this functional is nonzero, is that for the model
`modelWithCornersHalfSpaceOrSelf (regLocusDim I)` of its charts. -/
theorem boundary_halfSpaceModelWithCorners_regLocus (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace I
    ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus I) =
      (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)).boundary (𝒜.regLocus I) := by
  rw [halfSpaceModelWithCorners_halfSpaceFunctionalOrZero]

/-- The regular locus of the boundary atlas at `I` has a point only if
`halfSpaceFunctionalOrZero (regLocusDim I)` is nonzero: its points are those of the manifold
boundary of `X_I^reg` (`range_regLocusBoundaryInclusion`), which is empty in dimension `0`. -/
theorem halfSpaceFunctionalOrZero_regLocusDim_ne_zero (I : Finset A)
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I) :
    halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0 := by
  let := 𝒜.regLocusChartedSpace I
  have hy : (y : 𝒜.boundary I) ∈ 𝒜.boundaryAtlas.regLocus I := by
    simpa only [ImplicitAtlas.regLocus_toImplicitAtlasWithBoundary] using y.property
  obtain ⟨x, -⟩ := (𝒜.range_regLocusBoundaryInclusion I).symm ▸ hy
  exact halfSpaceFunctionalOrZero_ne_zero_iff.2
    (ne_zero_of_mem_boundary_modelWithCornersHalfSpaceOrSelf x.property)

/-- Where `halfSpaceFunctionalOrZero (regLocusDim I) = 0`, that is where `regLocusDim I = 0`, the
regular locus of the boundary atlas at `I` is empty
(`halfSpaceFunctionalOrZero_regLocusDim_ne_zero`). -/
theorem isEmpty_regLocus_boundaryAtlas_of_eq_zero (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) = 0) :
    IsEmpty (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I) :=
  ⟨fun y ↦ 𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero I y hf⟩

/-- **The boundary of `X_I^reg` is the regular locus of the boundary atlas.** Where
`f = halfSpaceFunctionalOrZero (regLocusDim I)` is nonzero, the homeomorphism of the manifold
boundary of `X_I^reg`, for the half-space model of `f`, onto the regular locus of the boundary atlas
at `I`, sending a point to itself: the open embedding `regLocusBoundaryInclusion I` onto its
range. -/
def regLocusBoundaryHomeomorph (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace I
    ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus I) ≃ₜ 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I :=
  letI := 𝒜.regLocusChartedSpace I
  (Homeomorph.setCongr (𝒜.boundary_halfSpaceModelWithCorners_regLocus I hf)).trans
    ((𝒜.isOpenEmbedding_regLocusBoundaryInclusion I).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr ((𝒜.range_regLocusBoundaryInclusion I).trans
        (𝒜.boundaryAtlas.regLocus_toImplicitAtlasWithBoundary I).symm)))

theorem regLocusBoundaryHomeomorph_def (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regLocusBoundaryHomeomorph I hf =
      letI := 𝒜.regLocusChartedSpace I
      (Homeomorph.setCongr (𝒜.boundary_halfSpaceModelWithCorners_regLocus I hf)).trans
        ((𝒜.isOpenEmbedding_regLocusBoundaryInclusion I).isEmbedding.toHomeomorph.trans
          (Homeomorph.setCongr ((𝒜.range_regLocusBoundaryInclusion I).trans
            (𝒜.boundaryAtlas.regLocus_toImplicitAtlasWithBoundary I).symm))) :=
  (rfl)

/-- The homeomorphism `regLocusBoundaryHomeomorph` sends a point to itself. -/
@[simp]
theorem coe_regLocusBoundaryHomeomorph_apply (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0)
    (x : letI := 𝒜.regLocusChartedSpace I
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus I)) :
    ((𝒜.regLocusBoundaryHomeomorph I hf x : 𝒜.boundary I) : T I) = x :=
  -- term proof: `regLocusBoundaryHomeomorph` is, by its definition, `regLocusBoundaryInclusion`
  -- corestricted to its range, after the identification of the two readings of the boundary
  letI := 𝒜.regLocusChartedSpace I
  coe_regLocusBoundaryInclusion_apply 𝒜 I
    ⟨x, (𝒜.boundary_halfSpaceModelWithCorners_regLocus I hf) ▸ x.property⟩

/-- The inverse of `regLocusBoundaryHomeomorph` sends a point to itself. -/
@[simp]
theorem coe_regLocusBoundaryHomeomorph_symm_apply (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0)
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I) :
    (((𝒜.regLocusBoundaryHomeomorph I hf).symm y : 𝒜.regLocus I) : T I) =
      (y : 𝒜.boundary I) := by
  conv_rhs => rw [← (𝒜.regLocusBoundaryHomeomorph I hf).apply_symm_apply y]
  rw [coe_regLocusBoundaryHomeomorph_apply]

/-- **The homeomorphism `regLocusBoundaryHomeomorph` is equivariant.** It intertwines the
restriction to the manifold boundary (`Homeomorph.restrictModelWithCornersBoundary`) of the action
of `g ∈ Γ_I` on `X_I^reg` with the action of `g` on the regular locus of the boundary atlas. -/
theorem regLocusBoundaryHomeomorph_act (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) (g : (α : I) → Γ α)
    (x : letI := 𝒜.regLocusChartedSpace I
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus I)) :
    letI := 𝒜.regLocusChartedSpace I
    𝒜.regLocusBoundaryHomeomorph I hf
        ((𝒜.regLocusAct I g).restrictModelWithCornersBoundary
          ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
          ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf) rfl x) =
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct I g
        (𝒜.regLocusBoundaryHomeomorph I hf x) := by
  ext
  simp

/-- The model spaces of the boundary `∂X_I^reg`, the hyperplane `ker f` for
`f = halfSpaceFunctionalOrZero (regLocusDim I)`, and of the regular locus of the boundary atlas
have the same dimension `regLocusDim I - 1`. -/
theorem finrank_ker_halfSpaceFunctionalOrZero_regLocusDim (I : Finset A) :
    Module.finrank ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
        ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ)) =
      Module.finrank ℝ (ULift.{w} (EuclideanSpace ℝ
        (Fin (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)))) := by
  rw [finrank_ker_halfSpaceFunctionalOrZero, finrank_ulift, finrank_euclideanSpace_fin,
    regLocusDim_boundaryAtlas]

variable (k : Type w) [Ring k]

/-- **The orientation sheaf of `∂X_I^reg` is that of the regular locus of the boundary atlas.**
Where `f = halfSpaceFunctionalOrZero (regLocusDim I)` is nonzero, the pushforward along
`regLocusBoundaryHomeomorph` of the orientation sheaf of the manifold boundary of `X_I^reg`,
charted on `ker f`, is isomorphic to the orientation sheaf of the regular locus of the boundary
atlas, for its charts `regLocusChartedSpace I`: the transport
`orientationSheafPushforwardIsoOfFinrankEq` between the models of the same dimension. -/
def regLocusBoundaryOrientationSheafIso (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.ofHom (𝒜.regLocusBoundaryHomeomorph I hf).toContinuousMap)).obj
        (orientationSheaf k
          (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
            (𝒜.regLocus I))
          𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
            ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))) ≅
      orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
        (modelWithCornersHalfSpaceOrSelf
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)) :=
  letI := 𝒜.regLocusChartedSpace I
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  orientationSheafPushforwardIsoOfFinrankEq k _ _
    (𝒜.finrank_ker_halfSpaceFunctionalOrZero_regLocusDim I)
    (𝒜.regLocusBoundaryHomeomorph I hf).toContinuousMap (Homeomorph.isHomeomorph _)

theorem regLocusBoundaryOrientationSheafIso_def (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regLocusBoundaryOrientationSheafIso k I hf =
      letI := 𝒜.regLocusChartedSpace I
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
      orientationSheafPushforwardIsoOfFinrankEq k _ _
        (𝒜.finrank_ker_halfSpaceFunctionalOrZero_regLocusDim I)
    (𝒜.regLocusBoundaryHomeomorph I hf).toContinuousMap (Homeomorph.isHomeomorph _) :=
  (rfl)

/-- The stalk isomorphisms of `regLocusBoundaryOrientationSheafIso`: at a point `x` of the
manifold boundary of `X_I^reg`, the stalk at `x` of its orientation sheaf, charted on `ker f`, is
isomorphic to the stalk at `x` of the orientation sheaf of the regular locus of the boundary
atlas. -/
def regLocusBoundaryOrientationStalkIso (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0)
    (x : letI := 𝒜.regLocusChartedSpace I
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus I)) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (orientationSheaf k
        (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
          (𝒜.regLocus I))
        𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
          ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))).presheaf.stalk x ≅
      (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
        (modelWithCornersHalfSpaceOrSelf
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))).presheaf.stalk
        (𝒜.regLocusBoundaryHomeomorph I hf x) :=
  letI := 𝒜.regLocusChartedSpace I
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  orientationSheafStalkIsoOfFinrankEq k _ _
    (𝒜.finrank_ker_halfSpaceFunctionalOrZero_regLocusDim I)
    (𝒜.regLocusBoundaryHomeomorph I hf).toContinuousMap (Homeomorph.isHomeomorph _) x

theorem regLocusBoundaryOrientationStalkIso_def (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0)
    (x : letI := 𝒜.regLocusChartedSpace I
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus I)) :
    𝒜.regLocusBoundaryOrientationStalkIso k I hf x =
      letI := 𝒜.regLocusChartedSpace I
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
      orientationSheafStalkIsoOfFinrankEq k _ _
        (𝒜.finrank_ker_halfSpaceFunctionalOrZero_regLocusDim I)
    (𝒜.regLocusBoundaryHomeomorph I hf).toContinuousMap (Homeomorph.isHomeomorph _) x :=
  (rfl)

/-- `regLocusBoundaryOrientationStalkIso` sends the germ at `x` of a section of the orientation
sheaf of `∂X_I^reg` over the preimage of an open set `V` of the regular locus of the boundary atlas
to the germ at `x` of its image over `V` under `regLocusBoundaryOrientationSheafIso`. -/
@[reassoc]
theorem germ_regLocusBoundaryOrientationStalkIso_hom (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0)
    (V : Opens (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I))
    (x : letI := 𝒜.regLocusChartedSpace I
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus I))
    (hx : 𝒜.regLocusBoundaryHomeomorph I hf x ∈ V) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (orientationSheaf k
        (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
          (𝒜.regLocus I))
        𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
          ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))).presheaf.germ
        ((Opens.map (TopCat.ofHom (𝒜.regLocusBoundaryHomeomorph I hf).toContinuousMap)).obj V)
        x hx ≫
      (𝒜.regLocusBoundaryOrientationStalkIso k I hf x).hom =
    (𝒜.regLocusBoundaryOrientationSheafIso k I hf).hom.hom.app (Opposite.op V) ≫
      (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
        (modelWithCornersHalfSpaceOrSelf
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))).presheaf.germ
        V (𝒜.regLocusBoundaryHomeomorph I hf x) hx :=
  letI := 𝒜.regLocusChartedSpace I
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  germ_orientationSheafStalkIsoOfFinrankEq_hom k _ _
    (𝒜.finrank_ker_halfSpaceFunctionalOrZero_regLocusDim I)
    (𝒜.regLocusBoundaryHomeomorph I hf).toContinuousMap (Homeomorph.isHomeomorph _) V x hx

/-- **The identification of the orientation sheaves is `Γ_I`-equivariant.** For `g ∈ Γ_I` and a
point `x` of the manifold boundary of `X_I^reg`, the stalk isomorphism
`regLocusBoundaryOrientationStalkIso` at `x`, followed by the stalk isomorphism of the action of
`g` on the regular locus of the boundary atlas, equals the stalk isomorphism of the restriction to
`∂X_I^reg` of the action of `g` on `X_I^reg`, followed by `regLocusBoundaryOrientationStalkIso` at
`g x` and the identification of the stalks at the two equal points
(`regLocusBoundaryHomeomorph_act`). -/
@[reassoc]
theorem regLocusBoundaryOrientationStalkIso_hom_comp_act (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) (g : (α : I) → Γ α)
    (x : letI := 𝒜.regLocusChartedSpace I
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus I)) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (𝒜.regLocusBoundaryOrientationStalkIso k I hf x).hom ≫
        (orientationSheafStalkIsoOfIsHomeomorph k
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct I g).toContinuousMap
          (Homeomorph.isHomeomorph _) (𝒜.regLocusBoundaryHomeomorph I hf x)).hom =
      (orientationSheafStalkIsoOfIsHomeomorph k
          𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
            ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))
          𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
            ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))
          ((𝒜.regLocusAct I g).restrictModelWithCornersBoundary
            ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
            ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
            rfl).toContinuousMap
          (Homeomorph.isHomeomorph _) x).hom ≫
        (𝒜.regLocusBoundaryOrientationStalkIso k I hf
          ((𝒜.regLocusAct I g).restrictModelWithCornersBoundary
            ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
            ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
            rfl x)).hom ≫
        eqToHom (congrArg
          (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))).presheaf.stalk
          (𝒜.regLocusBoundaryHomeomorph_act I hf g x)) := by
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  rw [regLocusBoundaryOrientationStalkIso_def, regLocusBoundaryOrientationStalkIso_def]
  exact orientationSheafStalkIsoOfFinrankEq_hom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom
    k _ _ _ _ _ _ (Homeomorph.isHomeomorph _) _ (Homeomorph.isHomeomorph _)
    (𝒜.regLocusBoundaryHomeomorph_act I hf g) x (by simp [ModelWithCorners.interior_eq_univ])

end TauCeti.ImplicitAtlasWithBoundary

end
