/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.RegLocusOrientation.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.LocalHomeomorph
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.HomeomorphFinrank
public import SymplecticGeometry.Topology.Sheaves.Pushforward
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Pushforward
public import SymplecticGeometry.Topology.Sheaves.Equivariant.HomEquiv
import SymplecticGeometry.Topology.Category.TopCat.Homeomorph

/-!
# The boundary map of the orientation sheaf of a regular locus

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`, Pardon,
Definition 3.2.1), `I` a finite set of indices and `N = regLocusDim I`. The regular locus of the
boundary atlas (`TauCeti.ImplicitAtlasWithBoundary.boundaryAtlas`, Pardon, Definition 3.2.3) at `I`
consists of the points of `X_I^reg` that lie on the boundary `∂X_I`; write
`j_I : 𝒜.boundaryAtlas.regLocus I → 𝒜.regLocus I` for its inclusion. This file defines the boundary
map of the orientation sheaf (Pardon, Definition A.6.2) of `X_I^reg`, with its charts
`regLocusChartedSpace I`, as a morphism of sheaves on `X_I^reg` into the pushforward along `j_I`
of the orientation sheaf of the regular locus of the boundary atlas. It is the map on `X_I^reg`
from which the boundary map of the orientation sheaf of the charts `V_I` (Pardon, Section 4.1) is
built, by restriction to `Z_I`, a twist and the passage to `Γ_I`-invariants.

Where `f = halfSpaceFunctionalOrZero N` is nonzero, that is where `N ≥ 1`, the map is
`SymplecticGeometry.orientationSheafBoundaryMapOfHomeomorph` for the homeomorphism
`regLocusBoundaryHomeomorph` of the manifold boundary `∂X_I^reg` onto the regular locus of the
boundary atlas and the map `j_I`. It is therefore
`SymplecticGeometry.orientationSheafBoundaryMap`, into the pushforward of the orientation sheaf of
`∂X_I^reg` along its inclusion into `X_I^reg`, followed by the identification
`TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryOrientationSheafIso` of that sheaf with the
orientation sheaf of the regular locus of the boundary atlas, through the factorization of the
inclusion `∂X_I^reg → X_I^reg` as `regLocusBoundaryHomeomorph` followed by `j_I`
(`SymplecticGeometry.orientationSheafBoundaryMapOfHomeomorph_eq`); its germs and its stalk maps
come from those of `orientationSheafBoundaryMapOfHomeomorph`. Where `N = 0` the model has no
boundary, the regular locus of the boundary atlas is empty, and the map is zero.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryAtlasInclusion I`: the inclusion `j_I`, a
  topological embedding (`isEmbedding_regLocusBoundaryAtlasInclusion`).
  The inclusion of `∂X_I^reg` into `X_I^reg` factors through it
  (`regLocusBoundaryHomeomorph_comp_regLocusBoundaryAtlasInclusion`), and it commutes with the
  actions of `Γ_I` (`TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryAtlasInclusion_act`).
* `TauCeti.ImplicitAtlasWithBoundary.regLocusOrientationSheafBoundaryMap k I`: the boundary map,
  with its value in each case (`regLocusOrientationSheafBoundaryMap_of_ne_zero`,
  `regLocusOrientationSheafBoundaryMap_of_eq_zero`).
* `TauCeti.ImplicitAtlasWithBoundary.regLocusOrientationSheafBoundaryMap_app_germ`: its germs at
  boundary points, through those of `orientationSheafBoundaryMap` and the stalk isomorphisms
  `regLocusBoundaryOrientationStalkIso`.
* `TauCeti.ImplicitAtlasWithBoundary.isHom_regLocusOrientationSheafBoundaryMap`: the boundary map
  is `Γ_I`-equivariant, from the equivariant structure of the orientation sheaf of `X_I^reg` to
  the pushforward along `j_I` (`SymplecticGeometry.EquivariantStructure.pushforward`) of that of
  the regular locus of the boundary atlas.
* `TauCeti.ImplicitAtlasWithBoundary.isIso_stalkFunctor_map_regLocusOrientationSheafBoundaryMap`:
  the boundary map is an isomorphism on the stalks at the points `j_I y` of the regular locus of
  the boundary atlas.
* `TauCeti.ImplicitAtlasWithBoundary.regLocusOrientationSheafBoundaryIso k I`: the orientation
  sheaf of the regular locus of the boundary atlas as an inverse image. The adjoint transpose of
  the boundary map under `j_I^* ⊣ (j_I)_*` is an isomorphism `j_I^* o_(X_I^reg) ≅ o_(X'_I^reg)`
  (`regLocusOrientationSheafBoundaryIso_hom`), since `j_I` is an embedding and the boundary map
  is an isomorphism on the stalks at its points (`TopCat.Sheaf.pullbackIsoOfIsIsoStalkFunctorMap`).
  Its germs and stalk maps are those of the boundary map
  (`germ_stalkPullbackIso_hom_stalkFunctor_map_regLocusOrientationSheafBoundaryIso_hom`,
  `stalkFunctor_map_regLocusOrientationSheafBoundaryIso_hom`), and it is `Γ_I`-equivariant from
  the pullback along `j_I` of the equivariant structure of `o_(X_I^reg)`
  (`isHom_regLocusOrientationSheafBoundaryIso_hom`, through
  `SymplecticGeometry.EquivariantStructure.IsHom.homEquiv_symm`).

## Implementation notes

The equivariance is checked on germs at the points of the regular locus of the boundary atlas.
There it follows from the germ lemma of the map, the germs of the equivariant structure of the
orientation sheaf (`SymplecticGeometry.orientationSheafEquivariantStructure_iso_hom_app_germ`),
the naturality of `orientationSheafBoundaryMap` under homeomorphisms
(`SymplecticGeometry.orientationSheafBoundaryMap_germ_homeomorph`) and the equivariance of the
stalk comparison with the boundary atlas
(`TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryOrientationStalkIso_hom_comp_act`). In the
case `regLocusDim I = 0` the map is zero, which is equivariant for any structures
(`SymplecticGeometry.EquivariantStructure.IsHom.zero`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1,
  3.2.3 and A.6.2, and Sections 4.1 and 6.1.
-/

public section

noncomputable section

open Set Topology CategoryTheory TopologicalSpace Opposite
open TopCat (actionHom)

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

/-- A point of the regular locus of the boundary atlas at `I` lies in the regular locus `X_I^reg`
of `𝒜`. -/
theorem coe_mem_regLocus_of_mem_regLocus_boundaryAtlas (I : Finset A)
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I) :
    ((y : 𝒜.boundary I) : T I) ∈ 𝒜.regLocus I :=
  (𝒜.regLocus_toImplicitAtlasWithBoundary_boundaryAtlas I).subset y.property

/-- **The inclusion `j_I`** of the regular locus of the boundary atlas at `I` into the regular
locus `X_I^reg` of `𝒜`, sending a point to itself in `T I`: the restriction
`ContinuousMap.restrictMapsTo` of the inclusion of `𝒜.boundary I` into `T I`. -/
def regLocusBoundaryAtlasInclusion (I : Finset A) :
    C(𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I, 𝒜.regLocus I) :=
  (ContinuousMap.subtypeVal (𝒜.boundary I)).restrictMapsTo (t := 𝒜.regLocus I) fun y hy ↦
    𝒜.coe_mem_regLocus_of_mem_regLocus_boundaryAtlas I ⟨y, hy⟩

/-- The inclusion `j_I` is the restriction `ContinuousMap.restrictMapsTo` of the inclusion of
`𝒜.boundary I` into `T I`. -/
theorem regLocusBoundaryAtlasInclusion_def (I : Finset A) :
    𝒜.regLocusBoundaryAtlasInclusion I =
      (ContinuousMap.subtypeVal (𝒜.boundary I)).restrictMapsTo fun y hy ↦
        𝒜.coe_mem_regLocus_of_mem_regLocus_boundaryAtlas I ⟨y, hy⟩ :=
  (rfl)

/-- The inclusion `j_I` sends a point to itself. -/
@[simp]
theorem coe_regLocusBoundaryAtlasInclusion_apply (I : Finset A)
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I) :
    (𝒜.regLocusBoundaryAtlasInclusion I y : T I) = (y : 𝒜.boundary I) := by
  rw [regLocusBoundaryAtlasInclusion_def]
  exact ContinuousMap.coe_restrictMapsTo_apply _ _ y

/-- The inclusion `j_I` is a topological embedding: both its domain and its codomain carry the
topology induced from `T I`. -/
theorem isEmbedding_regLocusBoundaryAtlasInclusion (I : Finset A) :
    IsEmbedding (𝒜.regLocusBoundaryAtlasInclusion I) := by
  rw [regLocusBoundaryAtlasInclusion_def]
  exact ContinuousMap.isEmbedding_restrictMapsTo IsEmbedding.subtypeVal _

/-- The range of the inclusion `j_I` is the set of points of `X_I^reg` that lie in
`𝒜.boundary I`. -/
theorem range_regLocusBoundaryAtlasInclusion (I : Finset A) :
    range (𝒜.regLocusBoundaryAtlasInclusion I) =
      {x : 𝒜.regLocus I | (x : T I) ∈ 𝒜.boundary I} := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    rw [mem_ofPred_eq, coe_regLocusBoundaryAtlasInclusion_apply]
    exact (y : 𝒜.boundary I).property
  · have hy : (⟨x, hx⟩ : 𝒜.boundary I) ∈
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I := by
      rw [regLocus_toImplicitAtlasWithBoundary_boundaryAtlas]
      exact x.property
    exact ⟨⟨_, hy⟩, Subtype.ext (𝒜.coe_regLocusBoundaryAtlasInclusion_apply I _)⟩

/-- Where `f = halfSpaceFunctionalOrZero (regLocusDim I)` is nonzero, `j_I` sends the image of a
point `x` of the manifold boundary of `X_I^reg` under `regLocusBoundaryHomeomorph` back to `x`. -/
@[simp]
theorem regLocusBoundaryAtlasInclusion_regLocusBoundaryHomeomorph_apply (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0)
    (x : letI := 𝒜.regLocusChartedSpace I
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus I)) :
    𝒜.regLocusBoundaryAtlasInclusion I (𝒜.regLocusBoundaryHomeomorph I hf x) = x := by
  ext
  simp

/-- **The inclusion of `∂X_I^reg` factors through `j_I`.** Where
`f = halfSpaceFunctionalOrZero (regLocusDim I)` is nonzero, the homeomorphism
`regLocusBoundaryHomeomorph` of the manifold boundary of `X_I^reg` onto the regular locus of the
boundary atlas, followed by `j_I`, is the inclusion of the manifold boundary into `X_I^reg`. -/
theorem regLocusBoundaryHomeomorph_comp_regLocusBoundaryAtlasInclusion (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace I
    (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (𝒜.regLocusBoundaryHomeomorph I hf)).hom ≫
        TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I) =
      TopCat.ofHom (ContinuousMap.subtypeVal
        (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
          (𝒜.regLocus I))) :=
  letI := 𝒜.regLocusChartedSpace I
  TopCat.isoOfHomeo_hom_comp_ofHom_eq_ofHom_subtypeVal _
    (𝒜.regLocusBoundaryAtlasInclusion_regLocusBoundaryHomeomorph_apply I hf)

/-- **The inclusion `j_I` is equivariant**: it intertwines the action of `g ∈ Γ_I` on the regular
locus of the boundary atlas with its action on `X_I^reg`. -/
theorem regLocusBoundaryAtlasInclusion_act (I : Finset A) (g : (α : I) → Γ α)
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I) :
    𝒜.regLocusBoundaryAtlasInclusion I
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct I g y) =
      𝒜.regLocusAct I g (𝒜.regLocusBoundaryAtlasInclusion I y) := by
  ext
  simp

variable (k : Type w) [Ring k]

/-- The orientation sheaf of `X_I^reg` for the model `modelWithCornersHalfSpaceOrSelf
(regLocusDim I)` of its charts is that for the half-space model of
`halfSpaceFunctionalOrZero (regLocusDim I)`, where this functional is nonzero
(`halfSpaceModelWithCorners_halfSpaceFunctionalOrZero`). -/
theorem orientationSheaf_regLocus_halfSpaceModelWithCorners (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace I
    orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) =
      orientationSheaf k (𝒜.regLocus I)
        ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf) := by
  rw [halfSpaceModelWithCorners_halfSpaceFunctionalOrZero]

open Classical in
/-- **The boundary map of the orientation sheaf of `X_I^reg`**, a morphism of sheaves on
`X_I^reg`, for its charts `regLocusChartedSpace I`, from its orientation sheaf to the pushforward
along `j_I` of the orientation sheaf of the regular locus of the boundary atlas. Where
`halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0` it is `orientationSheafBoundaryMapOfHomeomorph`
for `regLocusBoundaryHomeomorph` and `j_I`, that is `orientationSheafBoundaryMap` followed by the
identification `regLocusBoundaryOrientationSheafIso`
(`regLocusOrientationSheafBoundaryMap_of_ne_zero`); otherwise `regLocusDim I = 0`, the regular
locus of the boundary atlas is empty, and it is zero
(`regLocusOrientationSheafBoundaryMap_of_eq_zero`). -/
def regLocusOrientationSheafBoundaryMap (I : Finset A) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj
        (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))) :=
  letI := 𝒜.regLocusChartedSpace I
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  if hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0 then
    eqToHom (𝒜.orientationSheaf_regLocus_halfSpaceModelWithCorners k I hf) ≫
      orientationSheafBoundaryMapOfHomeomorph k (𝒜.regLocus I) hf
        (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) _
        (𝒜.finrank_ker_halfSpaceFunctionalOrZero_regLocusDim I) (𝒜.regLocusBoundaryHomeomorph I hf)
        (𝒜.regLocusBoundaryAtlasInclusion_regLocusBoundaryHomeomorph_apply I hf)
  else 0

open Classical in
theorem regLocusOrientationSheafBoundaryMap_def (I : Finset A) :
    𝒜.regLocusOrientationSheafBoundaryMap k I =
      letI := 𝒜.regLocusChartedSpace I
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
      if hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0 then
        eqToHom (𝒜.orientationSheaf_regLocus_halfSpaceModelWithCorners k I hf) ≫
          orientationSheafBoundaryMapOfHomeomorph k (𝒜.regLocus I) hf
            (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) _
            (𝒜.finrank_ker_halfSpaceFunctionalOrZero_regLocusDim I)
            (𝒜.regLocusBoundaryHomeomorph I hf)
            (𝒜.regLocusBoundaryAtlasInclusion_regLocusBoundaryHomeomorph_apply I hf)
      else 0 :=
  (rfl)

/-- Where `halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`, the boundary map of the orientation
sheaf of `X_I^reg` is `orientationSheafBoundaryMap` followed by the pushforward along `j_I` of
`regLocusBoundaryOrientationSheafIso`. -/
theorem regLocusOrientationSheafBoundaryMap_of_ne_zero (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regLocusOrientationSheafBoundaryMap k I =
      letI := 𝒜.regLocusChartedSpace I
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
      eqToHom (𝒜.orientationSheaf_regLocus_halfSpaceModelWithCorners k I hf) ≫
        orientationSheafBoundaryMap k (𝒜.regLocus I) hf
          (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) ≫
        (TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k)
          (𝒜.regLocusBoundaryHomeomorph_comp_regLocusBoundaryAtlasInclusion I hf)).inv.app _ ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).map
          (𝒜.regLocusBoundaryOrientationSheafIso k I hf).hom := by
  rw [regLocusOrientationSheafBoundaryMap_def, dite_eq_left hf,
    orientationSheafBoundaryMapOfHomeomorph_eq, regLocusBoundaryOrientationSheafIso_def]

/-- Where `halfSpaceFunctionalOrZero (regLocusDim I) = 0`, that is where `regLocusDim I = 0`, the
boundary map of the orientation sheaf of `X_I^reg` is zero. -/
theorem regLocusOrientationSheafBoundaryMap_of_eq_zero (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) = 0) :
    𝒜.regLocusOrientationSheafBoundaryMap k I = 0 := by
  rw [regLocusOrientationSheafBoundaryMap_def, dite_eq_right (not_not.2 hf)]

/-- **The boundary map of the orientation sheaf of `X_I^reg` on germs.** Let
`f = halfSpaceFunctionalOrZero (regLocusDim I)` be nonzero, `x` a point of the manifold boundary of
`X_I^reg` and `s` a section of the orientation sheaf of `X_I^reg` over an open `U ∋ x`. The germ at
`x` of the image of `s` under the boundary map, a section of the orientation sheaf of the regular
locus of the boundary atlas over `j_I⁻¹ U`, is the germ at `x` of the image of `s` under
`orientationSheafBoundaryMap`, a section of the orientation sheaf of `∂X_I^reg` charted on
`ker f`, sent to the regular locus of the boundary atlas by the stalk isomorphism
`regLocusBoundaryOrientationStalkIso`. The section `s` is first read for the half-space model of
`f`, through `orientationSheaf_regLocus_halfSpaceModelWithCorners`. -/
theorem regLocusOrientationSheafBoundaryMap_app_germ (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) (U : Opens (𝒜.regLocus I))
    (x : letI := 𝒜.regLocusChartedSpace I
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus I))
    (hx : (x : 𝒜.regLocus I) ∈ U) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (𝒜.regLocusOrientationSheafBoundaryMap k I).hom.app (op U) ≫
        (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))).presheaf.germ
          ((Opens.map (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj U)
          (𝒜.regLocusBoundaryHomeomorph I hf x)
          (Opens.mem_map.2 (by simpa using hx)) =
      (eqToHom (𝒜.orientationSheaf_regLocus_halfSpaceModelWithCorners k I hf)).hom.app (op U) ≫
        (orientationSheafBoundaryMap k (𝒜.regLocus I) hf
          (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)).hom.app (op U) ≫
        (orientationSheaf k
            (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
              (𝒜.regLocus I))
            𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
              ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))).presheaf.germ
          ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj U) x hx ≫
        (𝒜.regLocusBoundaryOrientationStalkIso k I hf x).hom := by
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  rw [regLocusOrientationSheafBoundaryMap_def, dite_eq_left hf,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    regLocusBoundaryOrientationStalkIso_def]
  -- the composites meet at objects that agree only after unfolding the pushforward, where
  -- `rw` with `Category.assoc` does not see them
  exact (Category.assoc _ _ _).trans (whisker_eq _
    (orientationSheafBoundaryMapOfHomeomorph_app_germ k (𝒜.regLocus I) hf
      (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) _
      (𝒜.finrank_ker_halfSpaceFunctionalOrZero_regLocusDim I) (𝒜.regLocusBoundaryHomeomorph I hf)
      (𝒜.regLocusBoundaryAtlasInclusion_regLocusBoundaryHomeomorph_apply I hf) U x hx))

/-- `regLocusOrientationSheafBoundaryMap_app_germ` followed by a morphism `h` out of the stalk at
`b x` of the orientation sheaf of the regular locus of the boundary atlas, with both composites
associated to the right. -/
theorem regLocusOrientationSheafBoundaryMap_app_germ_assoc (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) (U : Opens (𝒜.regLocus I))
    (x : letI := 𝒜.regLocusChartedSpace I
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus I))
    (hx : (x : 𝒜.regLocus I) ∈ U) {Z : ModuleCat.{w} k}
    (h : letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
      (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))).presheaf.stalk
        (𝒜.regLocusBoundaryHomeomorph I hf x) ⟶ Z) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (𝒜.regLocusOrientationSheafBoundaryMap k I).hom.app (op U) ≫
        (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))).presheaf.germ
          ((Opens.map (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj U)
          (𝒜.regLocusBoundaryHomeomorph I hf x)
          (Opens.mem_map.2 (by simpa using hx)) ≫ h =
      (eqToHom (𝒜.orientationSheaf_regLocus_halfSpaceModelWithCorners k I hf)).hom.app (op U) ≫
        (orientationSheafBoundaryMap k (𝒜.regLocus I) hf
          (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)).hom.app (op U) ≫
        (orientationSheaf k
            (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
              (𝒜.regLocus I))
            𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
              ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))).presheaf.germ
          ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj U) x hx ≫
        (𝒜.regLocusBoundaryOrientationStalkIso k I hf x).hom ≫ h :=
  -- not generated by `@[reassoc]`: the composites meet at objects that agree only after unfolding
  -- the pushforward, where `Category.assoc` does not match them
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (𝒜.regLocusOrientationSheafBoundaryMap_app_germ k I hf U x hx) h).trans <|
    (Category.assoc _ _ _).trans <| whisker_eq _ <| (Category.assoc _ _ _).trans <|
    whisker_eq _ (Category.assoc _ _ _)

/-- A step of `isHom_regLocusOrientationSheafBoundaryMap`: for `g ∈ Γ_I`, an open `V` of `X_I^reg`
and a boundary point `x` of `X_I^reg` with `σ_g (b x) ∈ j_I⁻¹ V`, the germ at `σ_g (b x)` of the
image of a section over `g⁻¹ V` under the boundary map followed by the isomorphism of `g`, through
the germ lemma of the boundary map at `x`. -/
private theorem germ_isHom_regLocusOrientationSheafBoundaryMap_left (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) (g : (α : I) → Γ α)
    (V : Opens (TopCat.of (𝒜.regLocus I)))
    (x : letI := 𝒜.regLocusChartedSpace I
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus I))
    (hx : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct I g
        (𝒜.regLocusBoundaryHomeomorph I hf x) ∈
      (Opens.map (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj V)
    (hW : (x : 𝒜.regLocus I) ∈
      (Opens.map (actionHom (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) g)).obj V) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (𝒜.regLocusOrientationSheafBoundaryMap k I).hom.app
        (op ((Opens.map (actionHom (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) g)).obj V)) ≫
      ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusOrientationSheafEquivariantStructure
          k I).pushforward (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))
        (𝒜.regLocusBoundaryAtlasInclusion_act I) |>.iso g).hom.app (op V) ≫
      (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))).presheaf.germ
        ((Opens.map (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj V) _ hx =
    (eqToHom (𝒜.orientationSheaf_regLocus_halfSpaceModelWithCorners k I hf)).hom.app
        (op ((Opens.map (actionHom (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) g)).obj V)) ≫
      (orientationSheafBoundaryMap k (𝒜.regLocus I) hf
        (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)).hom.app
        (op ((Opens.map (actionHom (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) g)).obj V)) ≫
      (orientationSheaf k
          (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
            (𝒜.regLocus I))
          𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
            ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))).presheaf.germ
        ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj
          ((Opens.map (actionHom (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) g)).obj V))
        x hW ≫
      (𝒜.regLocusBoundaryOrientationStalkIso k I hf x).hom ≫
      (orientationSheafStalkIsoOfHomeomorph k
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct I g)
          (𝒜.regLocusBoundaryHomeomorph I hf x)).hom := by
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  rw [EquivariantStructure.pushforward_iso_hom_app, TopCat.Sheaf.pushforwardObjObjIso_hom_def,
    TopCat.Sheaf.pushforwardObjObjIso_inv_def, regLocusOrientationSheafEquivariantStructure_def]
  -- `erw`: the identities are those of the sections of the pushforward, which agree with the
  -- sections of the orientation sheaf only after unfolding the pushforward
  erw [Category.id_comp, Category.comp_id]
  -- the composites meet at objects that agree only after unfolding the pushforward, where `rw`
  -- with `Category.assoc` does not see them
  refine (whisker_eq _ ((Category.assoc _ _ _).trans ?_)).trans ((Category.assoc _ _ _).symm.trans
    ((eq_whisker (𝒜.regLocusOrientationSheafBoundaryMap_app_germ k I hf _ x hW)
      (orientationSheafStalkIsoOfHomeomorph k _ _
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct I g)
        (𝒜.regLocusBoundaryHomeomorph I hf x)).hom).trans ?_))
  · exact (whisker_eq _
      (orientationSheafEquivariantStructure_iso_hom_app_germ k _ _ g _ _ hx)).trans
        (TopCat.Presheaf.germ_res'_assoc _ _ _ _ _)
  · exact (Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
      (whisker_eq _ (Category.assoc _ _ _))))

/-- A step of `isHom_regLocusOrientationSheafBoundaryMap`: for `g ∈ Γ_I`, an open `V` of `X_I^reg`
and a boundary point `x` of `X_I^reg` with `σ_g (b x) ∈ j_I⁻¹ V`, the germ at `σ_g (b x)` of the
image of a section over `g⁻¹ V` under the isomorphism of `g` followed by the boundary map, through
the germ lemma of the boundary map at `g x` and its naturality under the action of `g`. -/
private theorem germ_isHom_regLocusOrientationSheafBoundaryMap_right (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) (g : (α : I) → Γ α)
    (V : Opens (TopCat.of (𝒜.regLocus I)))
    (x : letI := 𝒜.regLocusChartedSpace I
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus I))
    (hx : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct I g
        (𝒜.regLocusBoundaryHomeomorph I hf x) ∈
      (Opens.map (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj V)
    (hW : (x : 𝒜.regLocus I) ∈
      (Opens.map (actionHom (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) g)).obj V) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    ((𝒜.regLocusOrientationSheafEquivariantStructure k I).iso g).hom.app (op V) ≫
      (𝒜.regLocusOrientationSheafBoundaryMap k I).hom.app (op V) ≫
      (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))).presheaf.germ
        ((Opens.map (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj V) _ hx =
    (eqToHom (𝒜.orientationSheaf_regLocus_halfSpaceModelWithCorners k I hf)).hom.app
        (op ((Opens.map (actionHom (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) g)).obj V)) ≫
      (orientationSheafBoundaryMap k (𝒜.regLocus I) hf
        (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)).hom.app
        (op ((Opens.map (actionHom (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) g)).obj V)) ≫
      (orientationSheaf k
          (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
            (𝒜.regLocus I))
          𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
            ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))).presheaf.germ
        ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj
          ((Opens.map (actionHom (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) g)).obj V))
        x hW ≫
      (orientationSheafStalkIsoOfHomeomorph k
        𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
          ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))
        𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
          ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))
        ((𝒜.regLocusAct I g).restrictModelWithCornersBoundary
          ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
          ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
          rfl) x).hom ≫
      (𝒜.regLocusBoundaryOrientationStalkIso k I hf
        ((𝒜.regLocusAct I g).restrictModelWithCornersBoundary
          ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
          ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
          rfl x)).hom ≫
      eqToHom (congrArg (orientationSheaf k
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))).presheaf.stalk
        (𝒜.regLocusBoundaryHomeomorph_act I hf g x)) := by
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  set x' := (𝒜.regLocusAct I g).restrictModelWithCornersBoundary
    ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
    ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf) rfl x
  have e := 𝒜.regLocusBoundaryHomeomorph_act I hf g x
  have hx' : 𝒜.regLocusBoundaryHomeomorph I hf x' ∈
      (Opens.map (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj V := e ▸ hx
  have hV : (x' : 𝒜.regLocus I) ∈ V :=
    (𝒜.regLocusBoundaryAtlasInclusion_regLocusBoundaryHomeomorph_apply I hf x') ▸
      Opens.mem_map.1 hx'
  rw [← TopCat.Presheaf.germ_comp_eqToHom_stalk _ e _ hx']
  -- the composites meet at objects that agree only after unfolding the pushforward, where `rw`
  -- with `Category.assoc` does not see them
  refine (whisker_eq _ ((Category.assoc _ _ _).symm.trans
    (eq_whisker (𝒜.regLocusOrientationSheafBoundaryMap_app_germ k I hf V x' hV) _))).trans ?_
  simp only [Category.assoc]
  rw [regLocusOrientationSheafEquivariantStructure_def, orientationSheafEquivariantStructure_iso,
    Functor.mapIso_hom]
  simp only [TopCat.Sheaf.forget, ObjectProperty.ι_map]
  -- `erw`: the opens of the lemmas are those of `𝒜.regLocus I` and those of the goal are those of
  -- `TopCat.of (𝒜.regLocus I)`, which agree only after unfolding `TopCat.of`
  erw [orientationSheafPushforwardIsoOfHomeomorph_hom_app_comp_eqToHom_hom_app_assoc k
      (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf).symm
      (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf).symm (𝒜.regLocusAct I g)]
  erw [Category.assoc (TopCat.Presheaf.germ _ _ _ _)]
  refine whisker_eq _ ?_
  exact (orientationSheafBoundaryMap_germ_homeomorph_assoc k hf
    (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusAct I g) V x
    hV _).symm

/-- **The boundary map of the orientation sheaf of `X_I^reg` is `Γ_I`-equivariant**, from the
equivariant structure `regLocusOrientationSheafEquivariantStructure` of the orientation sheaf of
`X_I^reg` to the pushforward along the equivariant inclusion `j_I`
(`regLocusBoundaryAtlasInclusion_act`) of that of the regular locus of the boundary atlas. -/
theorem isHom_regLocusOrientationSheafBoundaryMap (I : Finset A) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    EquivariantStructure.IsHom (𝒜.regLocusOrientationSheafEquivariantStructure k I)
      ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusOrientationSheafEquivariantStructure
          k I).pushforward (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))
        (𝒜.regLocusBoundaryAtlasInclusion_act I))
      (𝒜.regLocusOrientationSheafBoundaryMap k I) := by
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  by_cases hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) = 0
  · rw [𝒜.regLocusOrientationSheafBoundaryMap_of_eq_zero k I hf]
    exact .zero _ _
  set F₂ := orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
    (modelWithCornersHalfSpaceOrSelf (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
  set b := 𝒜.regLocusBoundaryHomeomorph I hf
  set σ := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct I
  refine ⟨fun g ↦ NatTrans.ext (funext fun ⟨V⟩ ↦ ?_)⟩
  rw [NatTrans.comp_app, NatTrans.comp_app, TopCat.Presheaf.pushforward_map_app']
  -- Both sides are sections of `F₂` over `j⁻¹ V`; compare their germs at the points
  -- `σ_g (b x)`, which are all the points since `σ_g` and `b` are homeomorphisms.
  have ext : ∀ {W : Opens (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)}
      {Z : ModuleCat.{w} k} (α β : Z ⟶ F₂.obj.obj (op W)),
      (∀ x hx, α ≫ F₂.presheaf.germ W (σ g (b x)) hx = β ≫ F₂.presheaf.germ W (σ g (b x)) hx) →
        α = β := by
    intro W Z α β h
    refine ConcreteCategory.hom_ext _ _ fun s ↦ TopCat.Presheaf.section_ext F₂ _ _ _ fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ : ∃ x, σ g (b x) = y := ⟨b.symm ((σ g).symm y), by simp⟩
    simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom (h x hy) s
  refine ext _ _ fun x hx ↦ ?_
  have h1 : b x ∈ (Opens.map (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj
      ((Opens.map (actionHom (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) g)).obj V) :=
    Opens.mem_map.2 (Opens.mem_map.2
      (𝒜.regLocusBoundaryAtlasInclusion_act I g (b x) ▸ Opens.mem_map.1 hx))
  have hW := (𝒜.regLocusBoundaryAtlasInclusion_regLocusBoundaryHomeomorph_apply I hf x) ▸
    Opens.mem_map.1 h1
  -- the composites meet at objects that agree only after unfolding the pushforward, where `rw`
  -- with `Category.assoc` does not see them
  refine (Category.assoc _ _ _).trans
    ((𝒜.germ_isHom_regLocusOrientationSheafBoundaryMap_left k I hf g V x hx hW).trans
      (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (𝒜.germ_isHom_regLocusOrientationSheafBoundaryMap_right k I hf g V x hx hW)).symm))
  rw [regLocusBoundaryOrientationStalkIso_hom_comp_act]

/-- **The boundary map of the orientation sheaf of `X_I^reg` is an isomorphism on stalks** at the
points `j_I y` of the regular locus of the boundary atlas. Such a point is the image of the
boundary point `b⁻¹ y` of `X_I^reg` (`regLocusBoundaryHomeomorph`), so
`halfSpaceFunctionalOrZero (regLocusDim I)` is nonzero; there the boundary map is
`orientationSheafBoundaryMapOfHomeomorph`, an isomorphism on stalks at the points of the range of
`j_I` (`isIso_stalkFunctor_map_orientationSheafBoundaryMapOfHomeomorph`), after an isomorphism
of sheaves. -/
theorem isIso_stalkFunctor_map_regLocusOrientationSheafBoundaryMap (I : Finset A)
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
        (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I) y)).map
      (𝒜.regLocusOrientationSheafBoundaryMap k I).hom) := by
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  have hf := 𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero I y
  rw [regLocusOrientationSheafBoundaryMap_def, dite_eq_left hf,
    ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp]
  have := isIso_stalkFunctor_map_orientationSheafBoundaryMapOfHomeomorph k (𝒜.regLocus I) hf
    (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)
    (modelWithCornersHalfSpaceOrSelf (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
    (𝒜.finrank_ker_halfSpaceFunctionalOrZero_regLocusDim I) (𝒜.regLocusBoundaryHomeomorph I hf)
    (𝒜.regLocusBoundaryAtlasInclusion_regLocusBoundaryHomeomorph_apply I hf) y
  infer_instance

/-- The boundary map of the orientation sheaf of `X_I^reg` induces isomorphisms on the stalks at
the points of the range of `j_I`, so its adjoint transpose `j_I^* o_(X_I^reg) ⟶ o_(X'_I^reg)` is
an isomorphism. -/
instance isIso_homEquiv_symm_regLocusOrientationSheafBoundaryMap (I : Finset A) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    IsIso (((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k)
        (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).homEquiv _ _).symm
      (𝒜.regLocusOrientationSheafBoundaryMap k I)) :=
  TopCat.Sheaf.isIso_homEquiv_symm_of_isIso_stalkFunctor_map
    (𝒜.isEmbedding_regLocusBoundaryAtlasInclusion I).isInducing _
    (𝒜.isIso_stalkFunctor_map_regLocusOrientationSheafBoundaryMap k I)

/-- **The orientation sheaf of the regular locus of the boundary atlas as an inverse image.** The
isomorphism `j_I^* o_(X_I^reg) ≅ o_(X'_I^reg)` of sheaves of `k`-modules on `X'_I^reg`, for the
charts `regLocusChartedSpace I` of both regular loci, whose morphism is the adjoint transpose
under `j_I^* ⊣ (j_I)_*` of the boundary map `regLocusOrientationSheafBoundaryMap k I`. -/
def regLocusOrientationSheafBoundaryIso (I : Finset A) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≅
      orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
        (modelWithCornersHalfSpaceOrSelf
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)) :=
  letI := 𝒜.regLocusChartedSpace I
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  TopCat.Sheaf.pullbackIsoOfIsIsoStalkFunctorMap
    (𝒜.isEmbedding_regLocusBoundaryAtlasInclusion I).isInducing
    (𝒜.regLocusOrientationSheafBoundaryMap k I)
    (𝒜.isIso_stalkFunctor_map_regLocusOrientationSheafBoundaryMap k I)

/-- The morphism of `regLocusOrientationSheafBoundaryIso` is the adjoint transpose of the
boundary map `regLocusOrientationSheafBoundaryMap`. -/
theorem regLocusOrientationSheafBoundaryIso_hom (I : Finset A) :
    (𝒜.regLocusOrientationSheafBoundaryIso k I).hom =
      letI := 𝒜.regLocusChartedSpace I
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k)
        (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).homEquiv _ _).symm
          (𝒜.regLocusOrientationSheafBoundaryMap k I) :=
  TopCat.Sheaf.pullbackIsoOfIsIsoStalkFunctorMap_hom _ _ _

/-- **`regLocusOrientationSheafBoundaryIso` on germs.** Through `stalkPullbackIso`, the germ at
`j_I y` of a section `s` of `o_(X_I^reg)` over `U` is sent to the germ at `y` of the image of `s`
under the boundary map, a section of `o_(X'_I^reg)` over `j_I⁻¹ U`. -/
@[reassoc]
theorem germ_stalkPullbackIso_hom_stalkFunctor_map_regLocusOrientationSheafBoundaryIso_hom
    (I : Finset A) (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
    (U : Opens (𝒜.regLocus I)) (hy : 𝒜.regLocusBoundaryAtlasInclusion I y ∈ U) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.germ U
          (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I) y) hy ≫
        (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))
          _ y).hom ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
          (𝒜.regLocusOrientationSheafBoundaryIso k I).hom.hom =
      (𝒜.regLocusOrientationSheafBoundaryMap k I).hom.app (op U) ≫
        (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))).presheaf.germ
          ((Opens.map (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj U) y
          (Opens.mem_map.2 hy) :=
  TopCat.Sheaf.germ_stalkPullbackIso_hom_stalkFunctor_map_pullbackIsoOfIsIsoStalkFunctorMap_hom
    (𝒜.isEmbedding_regLocusBoundaryAtlasInclusion I).isInducing
    (𝒜.regLocusOrientationSheafBoundaryMap k I)
    (𝒜.isIso_stalkFunctor_map_regLocusOrientationSheafBoundaryMap k I) y U hy

/-- **`regLocusOrientationSheafBoundaryIso` on stalks.** Its map on the stalks at `y` is the map
of the boundary map on the stalks at `j_I y`, read through the inverse of `stalkPullbackIso` on
the source and `TopCat.Presheaf.stalkPushforwardIso` of the embedding `j_I` on the target. -/
theorem stalkFunctor_map_regLocusOrientationSheafBoundaryIso_hom (I : Finset A)
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (𝒜.regLocusOrientationSheafBoundaryIso k I).hom.hom =
      (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))
          _ y).inv ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I) y)).map
          (𝒜.regLocusOrientationSheafBoundaryMap k I).hom ≫
        (TopCat.Presheaf.stalkPushforwardIso
          (𝒜.isEmbedding_regLocusBoundaryAtlasInclusion I).isInducing
          (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))).presheaf y).hom :=
  TopCat.Sheaf.stalkFunctor_map_pullbackIsoOfIsIsoStalkFunctorMap_hom
    (𝒜.isEmbedding_regLocusBoundaryAtlasInclusion I).isInducing
    (𝒜.regLocusOrientationSheafBoundaryMap k I)
    (𝒜.isIso_stalkFunctor_map_regLocusOrientationSheafBoundaryMap k I) y

/-- **`regLocusOrientationSheafBoundaryIso` is `Γ_I`-equivariant**, from the pullback along the
equivariant inclusion `j_I` (`regLocusBoundaryAtlasInclusion_act`) of the equivariant structure
`regLocusOrientationSheafEquivariantStructure` of `o_(X_I^reg)` to that of `o_(X'_I^reg)`. -/
theorem isHom_regLocusOrientationSheafBoundaryIso_hom (I : Finset A) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    EquivariantStructure.IsHom
      ((𝒜.regLocusOrientationSheafEquivariantStructure k I).pullback
        (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))
        (𝒜.regLocusBoundaryAtlasInclusion_act I))
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusOrientationSheafEquivariantStructure k I)
      (𝒜.regLocusOrientationSheafBoundaryIso k I).hom := by
  rw [regLocusOrientationSheafBoundaryIso_hom]
  exact (𝒜.isHom_regLocusOrientationSheafBoundaryMap k I).homEquiv_symm _

end TauCeti.ImplicitAtlasWithBoundary

end
