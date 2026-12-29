/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.RegLocusOrientationBoundaryMap
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.Pushforward
public import SymplecticGeometry.Topology.Sheaves.ExtensionByZero
import SymplecticGeometry.CategoryTheory.Monoidal.Closed.Preadditive
import SymplecticGeometry.Topology.Sheaves.Abelian
import SymplecticGeometry.Topology.Sheaves.Equivariant.InvariantPushforwardStalk
import SymplecticGeometry.Topology.Sheaves.Pullback.Basic
import SymplecticGeometry.Topology.Sheaves.Stalks
import TauCeti.CategoryTheory.Linear.FullSubcategory

/-!
# The boundary map and the short exact sequence of the orientation sheaf of a chart

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`, Pardon,
Definition 3.2.1) and `I` a finite set of indices. Write `∂V_I` for the regular footprint of the
boundary atlas (`TauCeti.ImplicitAtlasWithBoundary.boundaryAtlas`, Pardon, Definition 3.2.3) at
`I`, which is `V_I ∩ ∂X` read in `∂X` (`TauCeti.ImplicitAtlasWithBoundary.footprint_boundaryAtlas`),
`i_I : ∂V_I → V_I` for its inclusion, `𝓛_I` for the orientation sheaf `chartOrientationSheaf` of
the chart at `I` and `𝓛^∂_I` for that of the boundary atlas. This file defines the boundary map
`δ'_I : 𝓛_I ⟶ (i_I)_* 𝓛^∂_I` of the chart orientation sheaves (Pardon, Section 4.1). It then
proves that, for the inclusion `u_I` of the open subset `V_I ∖ ∂X` of `V_I`, the sequence of
sheaves `0 ⟶ (u_I)_! u_I^* 𝓛_I ⟶ 𝓛_I ⟶ (i_I)_* 𝓛^∂_I ⟶ 0` is short exact, its first map being
the counit of extension by zero and its second `δ'_I`.

It is built from the boundary map of the orientation sheaf of the regular locus `X_I^reg`
(`TauCeti.ImplicitAtlasWithBoundary.regLocusOrientationSheafBoundaryMap`, from Pardon's
Definition A.6.2), into the pushforward along the inclusion `j_I` of the regular locus of the
boundary atlas, in four steps:

* restriction to the regular zero set `Z_I`: the pullback along `Z_I → X_I^reg`, followed by the
  base change morphism `TopCat.Sheaf.pullbackPushforwardBaseChange` of the square formed by `j_I`,
  its restriction `j'_I` from the regular zero set `Z^∂_I` of the boundary atlas to `Z_I`
  (`regZeroSetBoundaryAtlasInclusion`) and the two inclusions of the regular zero sets;
* the twist by the orientation line `k ⊗ o_(E_I)`, with the identity on the twist, followed by the
  identification of the twist of `(j'_I)_*` with the pushforward of the twist;
* the passage to `Γ_I`-invariants of the pushforward to `V_I`
  (`SymplecticGeometry.EquivariantStructure.invariantPushforwardMap`), which needs the equivariance
  of the map before it (`isHom_regZeroSetOrientationSheafBoundaryMap`);
* the comparison `SymplecticGeometry.EquivariantStructure.invariantPushforwardPushforwardIsoOfComm`
  of the invariants of the pushforward of `(j'_I)_*` to `V_I` with `(i_I)_* 𝓛^∂_I`, for the square
  of footprint maps `regZeroSetFootprint_comp_footprintBoundaryInclusion`.

Call the result the raw map `δ_I`. The boundary map is `δ'_I = (-1)^(e_I) δ_I`, for
`e_I = dim E_I`, the sign that makes the maps of the charts agree on overlaps. Pardon leaves this
sign implicit. Where `regLocusDim I = 0` the raw map on `X_I^reg` is zero, and so is `δ'_I`
(`chartOrientationSheafBoundaryMap_of_eq_zero`).

## Main definitions

* `TauCeti.ImplicitAtlasWithBoundary.footprintBoundaryInclusion I`: the inclusion `i_I`.
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOrientationSheafUntwistedBoundaryMap k I`: the
  first of the four steps, the raw boundary map on `Z_I` before its twist.
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOrientationSheafBoundaryMap k I`: the raw boundary
  map before the passage to invariants, a morphism of sheaves on `Z_I`, with its equivariance
  `TauCeti.ImplicitAtlasWithBoundary.isHom_regZeroSetOrientationSheafBoundaryMap`.
* `TauCeti.ImplicitAtlasWithBoundary.chartOrientationSheafBoundaryMap k I`: the boundary map
  `δ'_I`, with `chartOrientationSheafBoundaryMap_def`.
* `stalkFunctor_map_regZeroSetOrientationSheafUntwistedBoundaryMap`:
  the first of the four steps on stalks at the points of `Z^∂_I`; it is an isomorphism there
  (`isIso_stalkFunctor_map_regZeroSetOrientationSheafUntwistedBoundaryMap`), since
  `j_I` and `j'_I` are embeddings (`isEmbedding_regZeroSetBoundaryAtlasInclusion`).
* `TauCeti.ImplicitAtlasWithBoundary.isIso_stalkFunctor_map_regZeroSetOrientationSheafBoundaryMap`:
  the raw map on `Z_I` is an isomorphism on the stalks at the points of `Z^∂_I`.
* `TauCeti.ImplicitAtlasWithBoundary.chartOrientationSheafBoundaryMap_hom_app_apply` and
  `TauCeti.ImplicitAtlasWithBoundary.stalkPullbackIso_inv_germ_chartOrientationSheafBoundaryMap`:
  the boundary map on sections and on germs at the points of `Z^∂_I`, through the raw map on
  sections (`regZeroSetOrientationSheafBoundaryMap_hom_app_hom_apply`).
  `TauCeti.ImplicitAtlasWithBoundary.germ_chartOrientationSheafBoundaryMap` gives the germs of the
  twisted sheaves directly, through the raw map on stalks.
* `TauCeti.ImplicitAtlasWithBoundary.isIso_stalkFunctor_map_chartOrientationSheafBoundaryMap`:
  the boundary map is an isomorphism on the stalks at the points `i_I v` of `∂V_I`.
* `TauCeti.ImplicitAtlasWithBoundary.footprintInteriorOpens I`: the open subset `V_I ∖ ∂X` of
  `V_I`, the complement of the range of `i_I` (`range_footprintBoundaryInclusion`); write `u_I`
  for its inclusion.
* `TauCeti.ImplicitAtlasWithBoundary.chartOrientationSheaf_shortExact`: the sequence
  `0 ⟶ (u_I)_! u_I^* 𝓛_I ⟶ 𝓛_I ⟶ (i_I)_* 𝓛^∂_I ⟶ 0`, whose first map is the counit of
  extension by zero and whose second is `δ'_I`, is short exact. It is checked on stalks, as
  `SymplecticGeometry.orientationSheaf_shortExact` is for a manifold with boundary (Pardon,
  Definition A.6.2), from the stalks of extension by zero and of `(i_I)_*` and the stalkwise
  invertibility of `δ'_I` on `∂V_I`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1,
  3.2.3 and A.6.2, and Section 4.1.
-/

public section

noncomputable section

open Set Topology CategoryTheory TopologicalSpace Opposite TopCat

open scoped Manifold TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open SymplecticGeometry

section Inclusions

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- A point of the regular footprint `∂V_I` of the boundary atlas lies in the regular footprint
`V_I` of `𝒜`. -/
theorem coe_mem_footprint_of_mem_footprint_boundaryAtlas (I : Finset A)
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I) :
    ((y : bd) : X) ∈ 𝒜.footprint I := by
  exact (Set.ext_iff.1 (𝒜.footprint_boundaryAtlas I) _).1 (by
    simpa only [ImplicitAtlas.footprint_toImplicitAtlasWithBoundary] using y.property)

/-- **The inclusion `i_I : ∂V_I → V_I`** of the regular footprint of the boundary atlas at `I`,
a subset of `∂X`, into the regular footprint of `𝒜`, sending a point to itself in `X`: the
restriction `ContinuousMap.restrictMapsTo` of the inclusion `∂X → X`. -/
def footprintBoundaryInclusion (I : Finset A) :
    C(𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I, 𝒜.footprint I) :=
  (ContinuousMap.subtypeVal bd).restrictMapsTo fun y hy ↦
    𝒜.coe_mem_footprint_of_mem_footprint_boundaryAtlas I ⟨y, hy⟩

/-- The inclusion `i_I` is the restriction `ContinuousMap.restrictMapsTo` of the inclusion
`∂X → X`. -/
theorem footprintBoundaryInclusion_def (I : Finset A) :
    𝒜.footprintBoundaryInclusion I =
      (ContinuousMap.subtypeVal bd).restrictMapsTo fun y hy ↦
        𝒜.coe_mem_footprint_of_mem_footprint_boundaryAtlas I ⟨y, hy⟩ :=
  (rfl)

/-- The inclusion `i_I` sends a point to itself. -/
@[simp]
theorem coe_footprintBoundaryInclusion_apply (I : Finset A)
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I) :
    (𝒜.footprintBoundaryInclusion I y : X) = (y : bd) := by
  rw [footprintBoundaryInclusion_def]
  exact ContinuousMap.coe_restrictMapsTo_apply _ _ y

/-- The square of inclusions of the regular footprints, in `TopCat`: `i_I : ∂V_I → V_I` followed
by `V_I → X` is `∂V_I → ∂X` followed by `∂X → X`. -/
theorem ofHom_footprintBoundaryInclusion_comp_subtypeVal (I : Finset A) :
    ofHom (𝒜.footprintBoundaryInclusion I) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)) =
      ofHom (ContinuousMap.subtypeVal
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I)) ≫
        ofHom (ContinuousMap.subtypeVal bd) := by
  ext y
  simp

/-- The preimage in `∂X` of an open `U ⊆ V_I` of `X` lies in the regular footprint `∂V_I` of the
boundary atlas. -/
theorem coe_map_subtypeVal_subset_footprint_boundaryAtlas {I : Finset A}
    {U : Opens (TopCat.of X)} (hU : (U : Set X) ⊆ 𝒜.footprint I) :
    ((Opens.map (ofHom (ContinuousMap.subtypeVal bd))).obj U : Set bd) ⊆
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I := by
  intro y hy
  rw [ImplicitAtlas.footprint_toImplicitAtlasWithBoundary, footprint_boundaryAtlas]
  exact hU hy

/-- Conversely to `coe_map_subtypeVal_subset_footprint_boundaryAtlas`, an open `U'` of `∂X` inside
the regular footprints `∂V_I` and `∂V_J` of the boundary atlas is the preimage in `∂X` of an open
`U` of `X` inside `V_I ∩ V_J`: for an open `W` of `X` with preimage `U'`, take
`U = W ∩ V_I ∩ V_J`, since `∂V_I` is the preimage of `V_I` (`footprint_boundaryAtlas`). -/
theorem exists_map_subtypeVal_obj_eq_of_subset_footprint_boundaryAtlas {I J : Finset A}
    {U' : Opens (TopCat.of bd)}
    (hU'I : (U' : Set bd) ⊆ 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I)
    (hU'J : (U' : Set bd) ⊆ 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint J) :
    ∃ U : Opens (TopCat.of X), (U : Set X) ⊆ 𝒜.footprint I ∧ (U : Set X) ⊆ 𝒜.footprint J ∧
      (Opens.map (ofHom (ContinuousMap.subtypeVal bd))).obj U = U' := by
  obtain ⟨W, hW, hWU'⟩ := isOpen_induced_iff.1 U'.isOpen
  refine ⟨⟨W ∩ 𝒜.footprint I ∩ 𝒜.footprint J,
    (hW.inter (𝒜.isOpen_footprint I)).inter (𝒜.isOpen_footprint J)⟩,
    fun _ hx ↦ hx.1.2, fun _ hx ↦ hx.2, ?_⟩
  rw [ImplicitAtlas.footprint_toImplicitAtlasWithBoundary, footprint_boundaryAtlas] at hU'I hU'J
  ext x
  -- membership in the preimage is membership of `x : X`
  change (x : X) ∈ W ∩ 𝒜.footprint I ∩ 𝒜.footprint J ↔ x ∈ (U' : Set bd)
  rw [← hWU']
  exact ⟨fun hx ↦ hx.1.1, fun hx ↦ ⟨⟨hx, hU'I (hWU' ▸ hx)⟩, hU'J (hWU' ▸ hx)⟩⟩

/-- The inclusion `j_I` of the regular locus of the boundary atlas into `X_I^reg` maps the
regular zero set `Z^∂_I` of the boundary atlas into the regular zero set `Z_I` of `𝒜`. -/
theorem mapsTo_regLocusBoundaryAtlasInclusion_regZeroSet (I : Finset A) :
    MapsTo (𝒜.regLocusBoundaryAtlasInclusion I)
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I) (𝒜.regZeroSet I) := by
  intro z hz
  rw [ImplicitAtlas.Core.mem_regZeroSet, coe_regLocusBoundaryAtlasInclusion_apply]
  refine 𝒜.mem_kuranishiZeroSet_boundaryAtlas.1 ?_
  simpa only [ImplicitAtlas.kuranishi_toImplicitAtlasWithBoundary] using
    (ImplicitAtlas.Core.mem_regZeroSet _).1 hz

/-- **The inclusion `j'_I : Z^∂_I → Z_I`** of the regular zero set of the boundary atlas at `I`
into that of `𝒜`, the restriction of `j_I` (`regLocusBoundaryAtlasInclusion`). -/
def regZeroSetBoundaryAtlasInclusion (I : Finset A) :
    C(𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I, 𝒜.regZeroSet I) :=
  (𝒜.regLocusBoundaryAtlasInclusion I).restrictMapsTo
    (𝒜.mapsTo_regLocusBoundaryAtlasInclusion_regZeroSet I)

/-- The inclusion `j'_I` is the restriction `ContinuousMap.restrictMapsTo` of `j_I`. -/
theorem regZeroSetBoundaryAtlasInclusion_def (I : Finset A) :
    𝒜.regZeroSetBoundaryAtlasInclusion I =
      (𝒜.regLocusBoundaryAtlasInclusion I).restrictMapsTo
        (𝒜.mapsTo_regLocusBoundaryAtlasInclusion_regZeroSet I) :=
  (rfl)

/-- The inclusion `j'_I` is `j_I` on points. -/
@[simp]
theorem coe_regZeroSetBoundaryAtlasInclusion_apply (I : Finset A)
    (z : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I) :
    (𝒜.regZeroSetBoundaryAtlasInclusion I z : 𝒜.regLocus I) =
      𝒜.regLocusBoundaryAtlasInclusion I z := by
  rw [regZeroSetBoundaryAtlasInclusion_def, ContinuousMap.coe_restrictMapsTo_apply]

/-- The inclusion `j'_I` is a topological embedding, as the restriction of the embedding `j_I`
(`isEmbedding_regLocusBoundaryAtlasInclusion`) to subspaces. -/
theorem isEmbedding_regZeroSetBoundaryAtlasInclusion (I : Finset A) :
    IsEmbedding (𝒜.regZeroSetBoundaryAtlasInclusion I) := by
  rw [regZeroSetBoundaryAtlasInclusion_def]
  exact ContinuousMap.isEmbedding_restrictMapsTo
    (𝒜.isEmbedding_regLocusBoundaryAtlasInclusion I) _

/-- The square of the inclusions of the regular zero sets into the regular loci, with `j_I` and
`j'_I`, commutes. -/
@[elementwise nosimp]
theorem ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion (I : Finset A) :
    ofHom (ContinuousMap.subtypeVal (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I)) ≫
        ofHom (𝒜.regLocusBoundaryAtlasInclusion I) =
      ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)) := by
  rw [← ofHom_comp, ← ofHom_comp, regZeroSetBoundaryAtlasInclusion_def]
  exact congrArg ofHom (ContinuousMap.subtypeVal_comp_restrictMapsTo _ _).symm

/-- **The inclusion `j'_I` is equivariant**: it intertwines the actions of `g ∈ Γ_I` on the
regular zero sets. -/
theorem regZeroSetBoundaryAtlasInclusion_restrictAction (I : Finset A) (g : (α : I) → Γ α)
    (z : TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I)) :
    ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I)
        (restrictAction
          (Y := TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I))
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct I)
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I)
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.mapsTo_regLocusAct_regZeroSet I) g z) =
      restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
        (𝒜.mapsTo_regLocusAct_regZeroSet I) g (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) z) := by
  refine Subtype.ext ?_
  simp only [ConcreteCategory.hom_ofHom, coe_regZeroSetBoundaryAtlasInclusion_apply]
  exact (congrArg (𝒜.regLocusBoundaryAtlasInclusion I)
    (restrictAction_apply_coe
      (Y := TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I))
      _ _ _ g z)).trans
    ((𝒜.regLocusBoundaryAtlasInclusion_act I g z).trans
      (restrictAction_apply_coe (Y := TopCat.of (𝒜.regLocus I)) _ _
        (𝒜.mapsTo_regLocusAct_regZeroSet I) g (𝒜.regZeroSetBoundaryAtlasInclusion I z)).symm)

/-- **The square of footprint maps commutes**: the footprint map `Z^∂_I → ∂V_I` of the boundary
atlas followed by `i_I` is `j'_I` followed by the footprint map `Z_I → V_I` of `𝒜`. -/
@[elementwise nosimp]
theorem regZeroSetFootprint_comp_footprintBoundaryInclusion (I : Finset A) :
    ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I) ≫
        ofHom (𝒜.footprintBoundaryInclusion I) =
      ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) ≫ ofHom (𝒜.regZeroSetFootprint I) := by
  -- the core of `𝒜.boundaryAtlas.toImplicitAtlasWithBoundary` is that of `𝒜.boundaryAtlas`, which
  -- `simp` cannot rewrite under the dependent pairs, so the claim is proved for any equal core
  have key : ∀ (c : type_of% 𝒜.boundaryAtlas.toCore) (hc : c = 𝒜.boundaryAtlas.toCore)
      (y : 𝒜.boundary I) (hy : y ∈ kuranishiZeroSet c.kuranishi ∅ I),
      (c.baseHomeomorph (c.footprintMap (Finset.empty_subset I) ⟨y, hy⟩) : X) =
        𝒜.baseHomeomorph (𝒜.footprintMap (Finset.empty_subset I)
          ⟨y, 𝒜.mem_kuranishiZeroSet_boundaryAtlas.1 (hc ▸ hy)⟩) := by
    rintro c rfl y hy
    rw [coe_baseHomeomorph_boundaryAtlas, coe_footprintMap_boundaryAtlas]
  ext z
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom,
    coe_footprintBoundaryInclusion_apply, ImplicitAtlas.Core.coe_regZeroSetFootprint_apply,
    coe_regZeroSetBoundaryAtlasInclusion_apply, coe_regLocusBoundaryAtlasInclusion_apply]
  exact key _ (ImplicitAtlas.toCore_toImplicitAtlasWithBoundary _) _ _

/-- **The open subset `V_I ∖ ∂X`** of the regular footprint `V_I`: its points off the boundary
`∂X`, open since `∂X` is closed (`isClosed_baseBoundary`). It is the complement of the range of
`i_I` (`range_footprintBoundaryInclusion`). -/
def footprintInteriorOpens (I : Finset A) : Opens (TopCat.of (𝒜.footprint I)) :=
  ⟨{x | (x : X) ∉ bd}, 𝒜.isClosed_baseBoundary.isOpen_compl.preimage continuous_subtypeVal⟩

@[simp]
theorem mem_footprintInteriorOpens {I : Finset A} {x : 𝒜.footprint I} :
    x ∈ 𝒜.footprintInteriorOpens I ↔ (x : X) ∉ bd :=
  Iff.rfl

/-- The range of the inclusion `i_I : ∂V_I → V_I` is the set of points of `V_I` on the boundary
`∂X`. -/
theorem range_footprintBoundaryInclusion (I : Finset A) :
    Set.range (𝒜.footprintBoundaryInclusion I) = {x : 𝒜.footprint I | (x : X) ∈ bd} := by
  refine Set.Subset.antisymm ?_ fun x hx ↦ ⟨⟨⟨x, hx⟩, ?_⟩, rfl⟩
  · rintro _ ⟨y, rfl⟩
    exact (y : bd).property
  · simpa only [ImplicitAtlas.footprint_toImplicitAtlasWithBoundary] using
      (Set.ext_iff.1 (𝒜.footprint_boundaryAtlas I) ⟨x, hx⟩).2 x.property

/-- The range of the inclusion `i_I : ∂V_I → V_I` is closed in `V_I`, the boundary `∂X` being
closed. -/
theorem isClosed_range_footprintBoundaryInclusion (I : Finset A) :
    IsClosed (Set.range (𝒜.footprintBoundaryInclusion I)) := by
  rw [range_footprintBoundaryInclusion]
  exact 𝒜.isClosed_baseBoundary.preimage continuous_subtypeVal

/-- At a point of `V_I ∖ ∂X`, the stalk of the pushforward `(i_I)_* F` of any sheaf `F` on `∂V_I`
vanishes, the range of `i_I` being closed. -/
theorem isZero_stalk_pushforward_footprintBoundaryInclusion {C : Type*} [Category.{w} C]
    [Limits.HasColimits.{w} C] [Limits.HasZeroMorphisms C] (I : Finset A)
    (F : TopCat.Sheaf C (TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I)))
    {x : 𝒜.footprint I} (hx : x ∈ 𝒜.footprintInteriorOpens I) :
    Limits.IsZero
      (((Sheaf.pushforward C (ofHom (𝒜.footprintBoundaryInclusion I))).obj F).presheaf.stalk x) :=
  TopCat.Sheaf.isZero_stalk_pushforward_of_isClosed_range _
    (by rw [ConcreteCategory.hom_ofHom]; exact 𝒜.isClosed_range_footprintBoundaryInclusion I) F
    (by rw [ConcreteCategory.hom_ofHom, range_footprintBoundaryInclusion]; exact hx)

end Inclusions

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

variable (k : Type w) [CommRing k]

/-- **The untwisted raw boundary map on the regular zero set** `Z_I`: the boundary map
`regLocusOrientationSheafBoundaryMap` of the orientation sheaf of `X_I^reg`, pulled back along the
inclusion `Z_I → X_I^reg` and followed by the base change morphism of the square
`ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion`. It is a morphism from the sheaf
`o_(X_I^reg)` on `Z_I` to the pushforward along `j'_I` of the same sheaf for the boundary atlas on
`Z^∂_I`. -/
def regZeroSetOrientationSheafUntwistedBoundaryMap (I : Finset A) :
    𝒜.regZeroSetOrientationSheaf k I ⟶
      (Sheaf.pushforward _ (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I))).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I) :=
  (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))).map
      (𝒜.regLocusOrientationSheafBoundaryMap k I) ≫
    (Sheaf.pullbackPushforwardBaseChange _
      (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I)).app _

theorem regZeroSetOrientationSheafUntwistedBoundaryMap_def (I : Finset A) :
    𝒜.regZeroSetOrientationSheafUntwistedBoundaryMap k I =
      (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))).map
          (𝒜.regLocusOrientationSheafBoundaryMap k I) ≫
        (Sheaf.pullbackPushforwardBaseChange _
          (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I)).app _ :=
  (rfl)

/-- The map of the untwisted raw boundary map on the stalks at a point `x` of `Z_I` is the composite
of the maps of its two factors (`regZeroSetOrientationSheafUntwistedBoundaryMap_def`). -/
theorem stalkFunctor_map_regZeroSetOrientationSheafUntwistedBoundaryMap_eq_comp (I : Finset A)
    (x : 𝒜.regZeroSet I) :
    (Presheaf.stalkFunctor _ x).map (𝒜.regZeroSetOrientationSheafUntwistedBoundaryMap k I).hom =
      (Presheaf.stalkFunctor _ x).map
          ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))).map
            (𝒜.regLocusOrientationSheafBoundaryMap k I)).hom ≫
        (Presheaf.stalkFunctor _ x).map
          ((Sheaf.pullbackPushforwardBaseChange _
            (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I)).app _).hom := by
  rw [regZeroSetOrientationSheafUntwistedBoundaryMap_def, ObjectProperty.FullSubcategory.comp_hom]
  -- the map on stalks has `regZeroSetOrientationSheaf` as its source and the composite has it
  -- unfolded, so `rw [Functor.map_comp]` finds no match and the lemma applies only up to that
  exact Functor.map_comp _ _ _

/-- **The untwisted raw boundary map on stalks.** At a point `z` of the regular zero set `Z^∂_I` of
the boundary atlas, the map `regZeroSetOrientationSheafUntwistedBoundaryMap`, read on the
stalks at `j'_I z` and then at `z` through `TopCat.Presheaf.stalkPushforward` and
`TopCat.Sheaf.stalkPullbackIso`, is the map of `regLocusOrientationSheafBoundaryMap` on the stalks
at `j'_I z` in `X_I^reg`, read at `z` in the regular locus of the boundary atlas through
`TopCat.Presheaf.stalkSpecializes` and `TopCat.Presheaf.stalkPushforward`. -/
@[reassoc]
theorem stalkFunctor_map_regZeroSetOrientationSheafUntwistedBoundaryMap
    (I : Finset A)
    (z : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (Presheaf.stalkFunctor _ (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) z)).map
        (𝒜.regZeroSetOrientationSheafUntwistedBoundaryMap k I).hom ≫
        Presheaf.stalkPushforward _ (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I))
          ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I)))).obj
            (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
              (modelWithCornersHalfSpaceOrSelf
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)))).presheaf z ≫
        (Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I)))
          (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))) z).inv =
      (Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))
          (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))
          (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) z)).inv ≫
        (Presheaf.stalkFunctor _ _).map (𝒜.regLocusOrientationSheafBoundaryMap k I).hom ≫
        Presheaf.stalkSpecializes _ (specializes_of_eq
          (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion_apply I z)) ≫
        Presheaf.stalkPushforward _ _ _ _ := by
  rw [stalkFunctor_map_regZeroSetOrientationSheafUntwistedBoundaryMap_eq_comp]
  -- the regular zero set orientation sheaves are folded in the statement and unfolded in the
  -- factors, so `rw` cannot reassociate or apply the base change lemma, and both go by unification
  refine (Category.assoc _ _ _).trans ((congrArg (CategoryStruct.comp _)
    (Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app _
      (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I) _ z)).trans ?_)
  rw [← Sheaf.stalkPullbackIso_inv_naturality_assoc]
  -- the two sides differ only in proofs: the specializations of the two points
  congr 1

/-- **The untwisted raw boundary map is an isomorphism on stalks** at the points `j'_I z` of
`Z^∂_I`. Of its two factors (`regZeroSetOrientationSheafUntwistedBoundaryMap_def`), the
pullback is one at `j'_I z` (`TopCat.Sheaf.isIso_stalkFunctor_map_pullback_map`), since
`regLocusOrientationSheafBoundaryMap` is one at the image `j_I z` of that point
(`isIso_stalkFunctor_map_regLocusOrientationSheafBoundaryMap`); the base change morphism is one
there since `j_I` and `j'_I` are embeddings
(`TopCat.Sheaf.isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app`). -/
theorem isIso_stalkFunctor_map_regZeroSetOrientationSheafUntwistedBoundaryMap
    (I : Finset A) (z : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    IsIso ((Presheaf.stalkFunctor _ (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) z)).map
      (𝒜.regZeroSetOrientationSheafUntwistedBoundaryMap k I).hom) := by
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  have h := 𝒜.isIso_stalkFunctor_map_regLocusOrientationSheafBoundaryMap k I
    (ofHom (ContinuousMap.subtypeVal
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I)) z)
  rw [𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion_apply I z] at h
  have h1 := Sheaf.isIso_stalkFunctor_map_pullback_map
    (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I))) (𝒜.regLocusOrientationSheafBoundaryMap k I)
    (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) z)
  have h2 := Sheaf.isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app _
    (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I)
    (𝒜.isEmbedding_regLocusBoundaryAtlasInclusion I).isInducing
    (𝒜.isEmbedding_regZeroSetBoundaryAtlasInclusion I).isInducing
    (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
      (modelWithCornersHalfSpaceOrSelf
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))) z
  rw [stalkFunctor_map_regZeroSetOrientationSheafUntwistedBoundaryMap_eq_comp]
  -- the factors match `h1` and `h2` only up to unfolding `regZeroSetOrientationSheaf`, which
  -- instance search does not do, so they are passed by name
  exact IsIso.comp_isIso' h1 h2

/-- **The raw boundary map on the regular zero set** `Z_I`, before the passage to invariants: the
untwisted raw boundary map `regZeroSetOrientationSheafUntwistedBoundaryMap` (the boundary map
`regLocusOrientationSheafBoundaryMap` of the orientation sheaf of `X_I^reg`, pulled back to `Z_I`
and followed by the base change morphism of the square
`ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion`), then twisted by the orientation line
`k ⊗ o_(E_I)` with the identity on the twist, and read in the pushforward along `j'_I` of the
twisted sheaf of the boundary atlas. It is a morphism from `o_(X_I^reg) ⊗ o_(E_I)^∨` on `Z_I` to
the pushforward along `j'_I` of the same sheaf for the boundary atlas on `Z^∂_I`. -/
def regZeroSetOrientationSheafBoundaryMap (I : Finset A) :
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I) ⟶
      (Sheaf.pushforward _ (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I))).obj
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I)) :=
  (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).map
      (𝒜.regZeroSetOrientationSheafUntwistedBoundaryMap k I) ≫
    (Sheaf.pushforwardSheafComposeIso
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
      (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I))
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I)).hom

theorem regZeroSetOrientationSheafBoundaryMap_def (I : Finset A) :
    𝒜.regZeroSetOrientationSheafBoundaryMap k I =
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).map
          (𝒜.regZeroSetOrientationSheafUntwistedBoundaryMap k I) ≫
        (Sheaf.pushforwardSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
          (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I))
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I)).hom :=
  (rfl)

/-- **The raw boundary map on `Z_I` is `Γ_I`-equivariant**, from the equivariant sheaf
`o_(X_I^reg) ⊗ o_(E_I)^∨` on `Z_I` (`regZeroSetOrientationEquivariantStructure`) to the
pushforward along `j'_I` of that of the boundary atlas. -/
theorem isHom_regZeroSetOrientationSheafBoundaryMap (I : Finset A) :
    EquivariantStructure.IsHom (𝒜.regZeroSetOrientationEquivariantStructure k I)
      ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
          k I).pushforward (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I))
        (𝒜.regZeroSetBoundaryAtlasInclusion_restrictAction I))
      (𝒜.regZeroSetOrientationSheafBoundaryMap k I) := by
  have h := (𝒜.isHom_regLocusOrientationSheafBoundaryMap k I).restrict (𝒜.regZeroSet I)
    (𝒜.mapsTo_regLocusAct_regZeroSet I)
  simp only [EquivariantStructure.restrict_def] at h
  have h' := ((h.comp (EquivariantStructure.IsHom.pullbackPushforwardBaseChange_app _
      (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I)
      (𝒜.regLocusBoundaryAtlasInclusion_act I)
      (ofHom_subtypeVal_restrictAction (Y := TopCat.of (𝒜.regLocus I)) _ _
        (𝒜.mapsTo_regLocusAct_regZeroSet I))
      (ofHom_subtypeVal_restrictAction
        (Y := TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)) _ _
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.mapsTo_regLocusAct_regZeroSet I))
      (𝒜.regZeroSetBoundaryAtlasInclusion_restrictAction I))).twist
    ((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k)).comp
    (EquivariantStructure.IsHom.pushforwardSheafComposeIso_hom_twist _ _
      (𝒜.regZeroSetBoundaryAtlasInclusion_restrictAction I))
  rw [regZeroSetOrientationEquivariantStructure_def, regZeroSetOrientationEquivariantStructure_def,
    EquivariantStructure.restrict_def, EquivariantStructure.restrict_def,
    regZeroSetOrientationSheafBoundaryMap_def]
  exact h'

/-- **The raw boundary map on `Z_I` is an isomorphism on stalks** at the points `j'_I z` of the
regular zero set `Z^∂_I` of the boundary atlas. Its first factor, the untwisted raw boundary map
`regZeroSetOrientationSheafUntwistedBoundaryMap`, is one
(`isIso_stalkFunctor_map_regZeroSetOrientationSheafUntwistedBoundaryMap`); the twist
by `k ⊗ o_(E_I)` keeps it one, since `ihom` preserves the colimits that define stalks
(`TopCat.Presheaf.isIso_stalkFunctor_map_sheafCompose_map`); and the last factor is an isomorphism
of sheaves. -/
theorem isIso_stalkFunctor_map_regZeroSetOrientationSheafBoundaryMap (I : Finset A)
    (z : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I) :
    IsIso ((Presheaf.stalkFunctor (ModuleCat.{w} k)
        (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) z)).map
      (𝒜.regZeroSetOrientationSheafBoundaryMap k I).hom) := by
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  have := 𝒜.isIso_stalkFunctor_map_regZeroSetOrientationSheafUntwistedBoundaryMap k I z
  have := Presheaf.isIso_stalkFunctor_map_sheafCompose_map
    (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
    (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) z)
    (𝒜.regZeroSetOrientationSheafUntwistedBoundaryMap k I)
  rw [regZeroSetOrientationSheafBoundaryMap_def, ObjectProperty.FullSubcategory.comp_hom,
    Functor.map_comp]
  infer_instance

/-- **The boundary map of the orientation sheaf of the chart at `I`**, the morphism
`δ'_I : 𝓛_I ⟶ (i_I)_* 𝓛^∂_I` from the orientation sheaf `chartOrientationSheaf 𝒜 k I` of the
chart to the pushforward along `i_I : ∂V_I → V_I` of that of the boundary atlas. It is
`(-1)^(e_I)`, for `e_I = dim E_I`, times the raw map: the map on `Γ_I`-invariants of the
pushforwards to `V_I` induced by the equivariant map `regZeroSetOrientationSheafBoundaryMap`,
read in `(i_I)_* 𝓛^∂_I` through `invariantPushforwardPushforwardIsoOfComm`. Pardon's boundary map
(Section 4.1) carries no explicit sign. -/
def chartOrientationSheafBoundaryMap (I : Finset A) :
    𝒜.chartOrientationSheaf k I ⟶
      (Sheaf.pushforward _ (ofHom (𝒜.footprintBoundaryInclusion I))).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf k I) :=
  ((-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α)) •
    (eqToHom (𝒜.chartOrientationSheaf_def k I) ≫
      EquivariantStructure.invariantPushforwardMap (ofHom (𝒜.regZeroSetFootprint I))
        (𝒜.regZeroSetFootprint_restrictAction I) _
        (𝒜.isHom_regZeroSetOrientationSheafBoundaryMap k I) ≫
      ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
          k I).invariantPushforwardPushforwardIsoOfComm
        (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I)) (ofHom (𝒜.regZeroSetFootprint I))
        (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I))
        (ofHom (𝒜.footprintBoundaryInclusion I))
        (𝒜.regZeroSetBoundaryAtlasInclusion_restrictAction I)
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint_restrictAction I)
        (𝒜.regZeroSetFootprint_restrictAction I)
        (𝒜.regZeroSetFootprint_comp_footprintBoundaryInclusion I)).inv ≫
      (Sheaf.pushforward _ (ofHom (𝒜.footprintBoundaryInclusion I))).map
        (eqToHom
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf_def k I).symm))

theorem chartOrientationSheafBoundaryMap_def (I : Finset A) :
    𝒜.chartOrientationSheafBoundaryMap k I =
      ((-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α)) •
        (eqToHom (𝒜.chartOrientationSheaf_def k I) ≫
          EquivariantStructure.invariantPushforwardMap (ofHom (𝒜.regZeroSetFootprint I))
            (𝒜.regZeroSetFootprint_restrictAction I) _
            (𝒜.isHom_regZeroSetOrientationSheafBoundaryMap k I) ≫
          ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
              k I).invariantPushforwardPushforwardIsoOfComm
            (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I)) (ofHom (𝒜.regZeroSetFootprint I))
            (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I))
            (ofHom (𝒜.footprintBoundaryInclusion I))
            (𝒜.regZeroSetBoundaryAtlasInclusion_restrictAction I)
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint_restrictAction I)
            (𝒜.regZeroSetFootprint_restrictAction I)
            (𝒜.regZeroSetFootprint_comp_footprintBoundaryInclusion I)).inv ≫
          (Sheaf.pushforward _ (ofHom (𝒜.footprintBoundaryInclusion I))).map
            (eqToHom
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf_def k I).symm)) :=
  (rfl)

/-- Where `halfSpaceFunctionalOrZero (regLocusDim I) = 0`, that is where `regLocusDim I = 0`, the
untwisted raw boundary map on `Z_I` is zero, since the boundary map of the orientation sheaf of
`X_I^reg` is (`regLocusOrientationSheafBoundaryMap_of_eq_zero`). -/
theorem regZeroSetOrientationSheafUntwistedBoundaryMap_of_eq_zero (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) = 0) :
    𝒜.regZeroSetOrientationSheafUntwistedBoundaryMap k I = 0 := by
  rw [regZeroSetOrientationSheafUntwistedBoundaryMap_def,
    𝒜.regLocusOrientationSheafBoundaryMap_of_eq_zero k I hf, Functor.map_zero]
  -- the zero morphisms have `regZeroSetOrientationSheaf` unfolded on one side only
  exact Limits.zero_comp

/-- Where `halfSpaceFunctionalOrZero (regLocusDim I) = 0`, that is where `regLocusDim I = 0`, the
raw boundary map on `Z_I` is zero, since its untwisted part is
(`regZeroSetOrientationSheafUntwistedBoundaryMap_of_eq_zero`). -/
theorem regZeroSetOrientationSheafBoundaryMap_of_eq_zero (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) = 0) :
    𝒜.regZeroSetOrientationSheafBoundaryMap k I = 0 := by
  rw [regZeroSetOrientationSheafBoundaryMap_def,
    𝒜.regZeroSetOrientationSheafUntwistedBoundaryMap_of_eq_zero k I hf, Functor.map_zero,
    Limits.zero_comp]

/-- Where `halfSpaceFunctionalOrZero (regLocusDim I) = 0`, that is where `regLocusDim I = 0`, the
boundary map of the orientation sheaf of the chart at `I` is zero. -/
theorem chartOrientationSheafBoundaryMap_of_eq_zero (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) = 0) :
    𝒜.chartOrientationSheafBoundaryMap k I = 0 := by
  rw [chartOrientationSheafBoundaryMap_def,
    ← EquivariantStructure.invariantPushforwardMap_unique _ _
      (𝒜.isHom_regZeroSetOrientationSheafBoundaryMap k I) 0
      (by rw [𝒜.regZeroSetOrientationSheafBoundaryMap_of_eq_zero k I hf, Functor.map_zero,
        Limits.comp_zero, Limits.zero_comp])]
  simp

/-- **The raw boundary map on `Z_I` on sections.** Over an open `W` of `Z_I`, with the sections of
the pushforward along `j'_I` read over `j'_I⁻¹ W` through `TopCat.Sheaf.pushforwardObjObjIso`,
the raw map `regZeroSetOrientationSheafBoundaryMap` sends a linear map `φ` from `k ⊗ o_(E_I)` to
the sections over `W` to `φ` followed by the map on sections of the untwisted raw boundary map
`regZeroSetOrientationSheafUntwistedBoundaryMap`. -/
theorem regZeroSetOrientationSheafBoundaryMap_hom_app_comp_pushforwardObjObjIso_hom
    (I : Finset A) (W : Opens (𝒜.regZeroSet I)) :
    (𝒜.regZeroSetOrientationSheafBoundaryMap k I).hom.app (op W) ≫
        (Sheaf.pushforwardObjObjIso (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I)) _ W).hom =
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).map
        ((𝒜.regZeroSetOrientationSheafUntwistedBoundaryMap k I).hom.app (op W) ≫
          (Sheaf.pushforwardObjObjIso (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I))
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I)
            W).hom) := by
  rw [regZeroSetOrientationSheafBoundaryMap_def, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, Category.assoc,
    Sheaf.pushforwardSheafComposeIso_hom_hom_app_comp_pushforwardObjObjIso_hom,
    sheafCompose_map_hom, Functor.whiskerRight_app, Functor.map_comp]

/-- **The raw boundary map on `Z_I` at an element of the orientation line**: the pointwise form
of `regZeroSetOrientationSheafBoundaryMap_hom_app_comp_pushforwardObjObjIso_hom`. -/
theorem regZeroSetOrientationSheafBoundaryMap_hom_app_hom_apply (I : Finset A)
    (W : Opens (𝒜.regZeroSet I))
    (x : ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
      (𝒜.regZeroSetOrientationSheaf k I)).obj.obj (op W))
    (ℓ : k ⊗[ℤ] orientationModule ((α : I) → E α)) :
    ModuleCat.Hom.hom (A := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))
        ((Sheaf.pushforwardObjObjIso (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I))
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I)) W).hom
          ((𝒜.regZeroSetOrientationSheafBoundaryMap k I).hom.app (op W) x)) ℓ =
      (Sheaf.pushforwardObjObjIso (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I))
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I) W).hom
        ((𝒜.regZeroSetOrientationSheafUntwistedBoundaryMap k I).hom.app (op W)
          (ModuleCat.Hom.hom (A := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))
            x ℓ)) := by
  rw [← ConcreteCategory.comp_apply,
    regZeroSetOrientationSheafBoundaryMap_hom_app_comp_pushforwardObjObjIso_hom]
  exact ModuleCat.ihom_map_hom_apply _ x ℓ

/-- **The boundary map of the chart orientation sheaves on sections.** Let `U` be open in `V_I`
and `s` a section of `𝓛_I` over `U`. Read the image of `s` under
`chartOrientationSheafBoundaryMap`, a section of `𝓛^∂_I` over `i_I⁻¹ U`, as a section of
`o_(X^∂_I^reg) ⊗ o_(E_I)^∨` over the preimage of `i_I⁻¹ U` in `Z^∂_I`, through
`SymplecticGeometry.EquivariantStructure.invariantPushforwardObjEquiv`. It is `(-1)^(e_I)` times
the image under the raw map `regZeroSetOrientationSheafBoundaryMap` of the section of
`o_(X_I^reg) ⊗ o_(E_I)^∨` that `s` is, read over `j'_I⁻¹` of the preimage of `U` in `Z_I` and
restricted along the equality of that open with the first one. -/
theorem chartOrientationSheafBoundaryMap_hom_app_apply (I : Finset A)
    (U : Opens (TopCat.of (𝒜.footprint I))) (s : (𝒜.chartOrientationSheaf k I).obj.obj (op U)) :
    ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
        k I).invariantPushforwardObjEquiv
      (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I))
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint_restrictAction I)
      ((Opens.map (ofHom (𝒜.footprintBoundaryInclusion I))).obj U)
      ((eqToHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf_def
          k I)).hom.app _
        ((Sheaf.pushforwardObjObjIso (ofHom (𝒜.footprintBoundaryInclusion I))
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf k I) U).hom
          ((𝒜.chartOrientationSheafBoundaryMap k I).hom.app (op U) s))) :
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf
            k I)).obj.obj _) =
      ((-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α)) •
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf
            k I)).obj.map (eqToHom (show op ((Opens.map (ofHom
                (𝒜.regZeroSetBoundaryAtlasInclusion I))).obj
                ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj U)) =
              op ((Opens.map (ofHom
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I))).obj
                ((Opens.map (ofHom (𝒜.footprintBoundaryInclusion I))).obj U)) by
              rw [← Opens.map_comp_obj, ← Opens.map_comp_obj,
                𝒜.regZeroSetFootprint_comp_footprintBoundaryInclusion I]))
          ((Sheaf.pushforwardObjObjIso (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I))
              ((sheafCompose _ (ihom (ModuleCat.of k
                (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I))
              ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj U)).hom
            ((𝒜.regZeroSetOrientationSheafBoundaryMap k I).hom.app _
              ((𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardObjEquiv
                (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) U
                ((eqToHom (𝒜.chartOrientationSheaf_def k I)).hom.app _ s)))) := by
  have h1 := (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
    k I).coe_invariantPushforwardObjEquiv_invariantPushforwardPushforwardIsoOfComm_hom_app_apply
    (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I)) (ofHom (𝒜.regZeroSetFootprint I))
    (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I))
    (ofHom (𝒜.footprintBoundaryInclusion I))
    (𝒜.regZeroSetBoundaryAtlasInclusion_restrictAction I)
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint_restrictAction I)
    (𝒜.regZeroSetFootprint_restrictAction I)
    (𝒜.regZeroSetFootprint_comp_footprintBoundaryInclusion I) U
    ((Sheaf.pushforwardObjObjIso (ofHom (𝒜.footprintBoundaryInclusion I))
      ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
        k I).invariantPushforward
        (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I))
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint_restrictAction I))
      U).hom
      (((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
        k I).invariantPushforwardPushforwardIsoOfComm
        (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I)) (ofHom (𝒜.regZeroSetFootprint I))
        (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I))
        (ofHom (𝒜.footprintBoundaryInclusion I))
        (𝒜.regZeroSetBoundaryAtlasInclusion_restrictAction I)
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint_restrictAction I)
        (𝒜.regZeroSetFootprint_restrictAction I)
        (𝒜.regZeroSetFootprint_comp_footprintBoundaryInclusion I)).inv.hom.app (op U)
        (EquivariantStructure.invariantPushforwardMap (ofHom (𝒜.regZeroSetFootprint I))
          (𝒜.regZeroSetFootprint_restrictAction I) _
          (𝒜.isHom_regZeroSetOrientationSheafBoundaryMap k I) |>.hom.app (op U)
          ((eqToHom (𝒜.chartOrientationSheaf_def k I)).hom.app _ s))))
  rw [Iso.hom_inv_id_apply, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id,
    ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, ConcreteCategory.id_apply,
    EquivariantStructure.coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply]
    at h1
  have hF : ∀ {V W : (Opens (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I))ᵒᵖ}
      (p : V = W) (q : W = V) (x : _),
      ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I)).obj.map
          (eqToHom q)
        (((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I)).obj.map
          (eqToHom p) x) = x := by
    intro V W p q x
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  rw [chartOrientationSheafBoundaryMap_def]
  simp only [ObjectProperty.zsmul_hom, NatTrans.app_zsmul, ModuleCat.hom_smul,
    LinearMap.smul_apply]
  rw [map_zsmul, map_zsmul, map_zsmul,
    Submodule.coe_smul_of_tower, h1, hF]
  congr 3
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  rw [← ConcreteCategory.comp_apply (((Sheaf.pushforward _ _).map _).hom.app _),
    Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom, ConcreteCategory.comp_apply]
  have hE : ∀ {P Q : (TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I)).Sheaf
      (ModuleCat.{w} k)} (p : P = Q) (q : Q = P) (W) (x : P.obj.obj W),
      (eqToHom q).hom.app W ((eqToHom p).hom.app W x) = x := by
    rintro P Q rfl _ W x
    simp
  -- the middle object is `chartOrientationSheaf` on one side and its definition on the other
  exact hE _ _ _ _

/-- **The boundary map of the chart orientation sheaves on germs.** Let `U` be open in `V_I`, `s`
a section of `𝓛_I` over `U`, `ℓ` an element of `k ⊗ o_(E_I)`, and `z` a point of the regular zero
set `Z^∂_I` of the boundary atlas whose footprint lies in `U`. Read `s` and its image under
`chartOrientationSheafBoundaryMap` as linear maps from `k ⊗ o_(E_I)` to sections of the
orientation sheaves of `X_I^reg` and of the regular locus of the boundary atlas, pulled back to
`Z_I` and `Z^∂_I` (`SymplecticGeometry.EquivariantStructure.invariantPushforwardObjEquiv`). Then
the germ at `z` of the image at `ℓ`, moved to the stalk of the orientation sheaf at `z` by Tau
Ceti's `TopCat.Sheaf.stalkPullbackIso`, is `(-1)^(e_I)` times the image of the germ at `j'_I z` of
`s` at `ℓ` under the map of `regLocusOrientationSheafBoundaryMap` on stalks at `j'_I z`, read at
`z` as in `stalkFunctor_map_regZeroSetOrientationSheafUntwistedBoundaryMap`. -/
theorem stalkPullbackIso_inv_germ_chartOrientationSheafBoundaryMap (I : Finset A)
    (U : Opens (TopCat.of (𝒜.footprint I))) (s : (𝒜.chartOrientationSheaf k I).obj.obj (op U))
    (ℓ : k ⊗[ℤ] orientationModule ((α : I) → E α))
    (z : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I)
    (hz : z ∈ (Opens.map (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint
      I))).obj ((Opens.map (ofHom (𝒜.footprintBoundaryInclusion I))).obj U)) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I)))
      (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
        (modelWithCornersHalfSpaceOrSelf
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))) z).inv
      ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I).presheaf.germ
        _ z hz
        (ModuleCat.Hom.hom (A := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))
          (((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
              k I).invariantPushforwardObjEquiv
            (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I))
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint_restrictAction I)
            ((Opens.map (ofHom (𝒜.footprintBoundaryInclusion I))).obj U)
            ((eqToHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf_def
                k I)).hom.app _
              ((Sheaf.pushforwardObjObjIso (ofHom (𝒜.footprintBoundaryInclusion I))
                  (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf k I) U).hom
                ((𝒜.chartOrientationSheafBoundaryMap k I).hom.app (op U) s)))).val :
            ((sheafCompose _ (ihom (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf
                k I)).obj.obj _) ℓ)) =
      ((-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α)) •
        ((Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))
            (orientationSheaf k (𝒜.regLocus I)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))
            (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) z)).inv ≫
          (Presheaf.stalkFunctor _ _).map (𝒜.regLocusOrientationSheafBoundaryMap k I).hom ≫
          Presheaf.stalkSpecializes _ (specializes_of_eq
            (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion_apply I z)) ≫
          Presheaf.stalkPushforward _ _ _ _)
        ((𝒜.regZeroSetOrientationSheaf k I).presheaf.germ _
          (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) z) (by
            rw [Opens.mem_map, ← 𝒜.regZeroSetFootprint_comp_footprintBoundaryInclusion_apply I]
            exact hz)
          (ModuleCat.Hom.hom (A := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))
            (((𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardObjEquiv
              (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) U
              ((eqToHom (𝒜.chartOrientationSheaf_def k I)).hom.app _ s)).val :
              ((sheafCompose _ (ihom (ModuleCat.of k
                (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
                (𝒜.regZeroSetOrientationSheaf k I)).obj.obj _) ℓ)) := by
  rw [chartOrientationSheafBoundaryMap_hom_app_apply, ← Int.cast_smul_eq_zsmul k,
    ModuleCat.ihom_hom_smul_apply, Int.cast_smul_eq_zsmul,
    map_zsmul]
  -- the stalk is that of `regZeroSetOrientationSheaf`, written as a pullback in the statement
  erw [map_zsmul]
  congr 1
  have hR : ∀ {V W : (Opens (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I))ᵒᵖ}
      (p : V = W) (x : ((sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I)).obj.obj V),
      ModuleCat.Hom.hom (A := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))
          (((sheafCompose _ (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I)).obj.map
            (eqToHom p) x) ℓ =
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I).obj.map
          (eqToHom p) (ModuleCat.Hom.hom (A := ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : I) → E α))) x ℓ) :=
    fun p x ↦ ModuleCat.ihom_map_hom_apply _ x ℓ
  rw [hR, Presheaf.germ_res_apply']
  rw [regZeroSetOrientationSheafBoundaryMap_hom_app_hom_apply]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom
    (𝒜.stalkFunctor_map_regZeroSetOrientationSheafUntwistedBoundaryMap k I z) _)
  symm
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  congr 1
  refine (congrArg _ (Presheaf.stalkFunctor_map_germ_apply _ _ _ _ _)).trans ?_
  exact (Sheaf.germ_pushforwardObjObjIso_hom_apply _ _ _ _ _ _).symm

/-- **The boundary map of the chart orientation sheaves on germs of the twisted sheaves.** Let `U`
be open in `V_I`, `s` a section of `𝓛_I` over `U`, `z` a point of the regular zero set `Z^∂_I` of
the boundary atlas whose footprint lies in `U`, and `p = j'_I z` its image in `Z_I`. Read `s` and
its image under `chartOrientationSheafBoundaryMap` as sections of the twisted sheaves
`Hom(k ⊗ o(E_I), o_(X_I^reg))` on `Z_I` and `Z^∂_I`
(`SymplecticGeometry.EquivariantStructure.invariantPushforwardObjEquiv`). Then the germ at `z` of
the image is `(-1)^(e_I)` times the image of the germ of `s` at `p` under the map of the raw
boundary map `regZeroSetOrientationSheafBoundaryMap` on stalks at `p`, read at `z` through
`TopCat.Presheaf.stalkSpecializes` and `TopCat.Presheaf.stalkPushforward`. -/
theorem germ_chartOrientationSheafBoundaryMap (I : Finset A)
    (U : Opens (TopCat.of (𝒜.footprint I))) (s : (𝒜.chartOrientationSheaf k I).obj.obj (op U))
    (z : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I)
    (hz : z ∈ (Opens.map (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint
      I))).obj ((Opens.map (ofHom (𝒜.footprintBoundaryInclusion I))).obj U))
    (p : 𝒜.regZeroSet I) (hp : ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) z = p) :
    Presheaf.germ (Sheaf.presheaf ((sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I))) _ z hz
      (((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
          k I).invariantPushforwardObjEquiv
        (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I))
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint_restrictAction I)
        ((Opens.map (ofHom (𝒜.footprintBoundaryInclusion I))).obj U)
        ((eqToHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf_def
            k I)).hom.app _
          ((Sheaf.pushforwardObjObjIso (ofHom (𝒜.footprintBoundaryInclusion I))
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf k I) U).hom
            ((𝒜.chartOrientationSheafBoundaryMap k I).hom.app (op U) s)))).val) =
      ((-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α)) •
        ((Presheaf.stalkFunctor _ p).map (𝒜.regZeroSetOrientationSheafBoundaryMap k I).hom ≫
          Presheaf.stalkSpecializes _ (specializes_of_eq hp) ≫
          Presheaf.stalkPushforward _ _ _ _)
        (Presheaf.germ (Sheaf.presheaf ((sheafCompose _ (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k I))) _ p (by
              rw [← hp, Opens.mem_map,
                ← 𝒜.regZeroSetFootprint_comp_footprintBoundaryInclusion_apply I]
              exact hz)
          ((𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardObjEquiv
            (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) U
            ((eqToHom (𝒜.chartOrientationSheaf_def k I)).hom.app _ s)).val) := by
  subst hp
  rw [chartOrientationSheafBoundaryMap_hom_app_apply, map_zsmul]
  congr 1
  rw [Presheaf.germ_res_apply']
  -- `erw`: the statement's `stalkPushforward` has as source the stalk of a pushforward of
  -- presheaves, which is that of the pushforward of sheaves in the goal only after unfolding, so
  -- the goal does not type-check at the transparency of `rw`
  erw [Sheaf.germ_pushforwardObjObjIso_hom_apply]
  simp only [ConcreteCategory.comp_apply, Presheaf.stalkSpecializes_refl]
  rw [Presheaf.stalkFunctor_map_germ_apply]
  -- `rfl`: the sides differ by the identity left by `stalkSpecializes_refl` and, as above, by the
  -- source of `stalkPushforward`, which `rw` cannot reach without unfolding
  rfl

/-- **The boundary map of the chart orientation sheaves is an isomorphism on stalks** at the
points `i_I v` of `∂V_I`. Choose `z ∈ Z^∂_I` over `v`; then `i_I v` is the footprint of `j'_I z`
(`regZeroSetFootprint_comp_footprintBoundaryInclusion`). The raw map on `Z_I` is an isomorphism on
the stalk at `j'_I z` (`isIso_stalkFunctor_map_regZeroSetOrientationSheafBoundaryMap`), so the map
it induces on `Γ_I`-invariants is one at the footprint of `j'_I z`
(`SymplecticGeometry.EquivariantStructure.isIso_stalkFunctor_map_invariantPushforwardMap`), and the
other factors of `chartOrientationSheafBoundaryMap` are isomorphisms of sheaves or the unit
`(-1)^(e_I)`. -/
theorem isIso_stalkFunctor_map_chartOrientationSheafBoundaryMap (I : Finset A)
    (v : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I) :
    IsIso ((Presheaf.stalkFunctor (ModuleCat.{w} k)
        (ofHom (𝒜.footprintBoundaryInclusion I) v)).map
      (𝒜.chartOrientationSheafBoundaryMap k I).hom) := by
  obtain ⟨z, rfl⟩ := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.surjective_regZeroSetFootprint I v
  have hz : ofHom (𝒜.footprintBoundaryInclusion I)
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I z) =
      ofHom (𝒜.regZeroSetFootprint I) (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) z) :=
    𝒜.regZeroSetFootprint_comp_footprintBoundaryInclusion_apply I z
  rw [hz]
  have := 𝒜.isIso_stalkFunctor_map_regZeroSetOrientationSheafBoundaryMap k I z
  have h := EquivariantStructure.isIso_stalkFunctor_map_invariantPushforwardMap
    (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I)
    (𝒜.isOpenMap_regZeroSetFootprint I)
    (fun _ _ hxy ↦ 𝒜.exists_restrictAction_eq_of_regZeroSetFootprint_eq hxy)
    (𝒜.isHom_regZeroSetOrientationSheafBoundaryMap k I)
    (y := ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) z)
  let G := sheafToPresheaf (Opens.grothendieckTopology (TopCat.of (𝒜.footprint I)))
      (ModuleCat.{w} k) ⋙ Presheaf.stalkFunctor (ModuleCat.{w} k)
    (ofHom (𝒜.regZeroSetFootprint I) (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) z))
  -- the unit `(-1)^(e_I)` times the identity is its own inverse
  have : IsIso (((-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α)) •
      𝟙 (𝒜.chartOrientationSheaf k I)) :=
    Linear.isIso_of_smul_eq_id (c := (-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α))
      (by rw [smul_smul, ← mul_pow]; simp)
  have hG : IsIso (G.map (𝒜.chartOrientationSheafBoundaryMap k I)) := by
    rw [chartOrientationSheafBoundaryMap_def, ← Preadditive.zsmul_comp,
      ← Category.id_comp (eqToHom _), ← Preadditive.zsmul_comp]
    have h' : IsIso (G.map (EquivariantStructure.invariantPushforwardMap
        (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) _
        (𝒜.isHom_regZeroSetOrientationSheafBoundaryMap k I))) := by
      rwa [Functor.comp_map, ObjectProperty.ι_map]
    simp only [Functor.map_comp]
    infer_instance
  rwa [Functor.comp_map, ObjectProperty.ι_map] at hG

/-- **The composite of the two maps of the short exact sequence of chart orientation sheaves is
zero.** The counit `(u_I)_! u_I^* 𝓛_I ⟶ 𝓛_I` of extension by zero along the inclusion `u_I` of
`V_I ∖ ∂X` (`footprintInteriorOpens`), followed by the boundary map
`chartOrientationSheafBoundaryMap : 𝓛_I ⟶ (i_I)_* 𝓛^∂_I`, is zero: on the stalk at a point of
`∂X` the source vanishes, and at a point off `∂X` the target does, the range of `i_I` being
closed. -/
@[reassoc (attr := simp)]
theorem extendByZeroAdjunction_counit_app_comp_chartOrientationSheafBoundaryMap (I : Finset A) :
    ((𝒜.footprintInteriorOpens I).extendByZeroAdjunction (ModuleCat.{w} k)).counit.app
        (𝒜.chartOrientationSheaf k I) ≫ 𝒜.chartOrientationSheafBoundaryMap k I = 0 :=
  TopCat.Sheaf.comp_eq_zero_of_isZero_stalk _ _ fun x ↦ by
    by_cases hx : x ∈ 𝒜.footprintInteriorOpens I
    · exact .inr (𝒜.isZero_stalk_pushforward_footprintBoundaryInclusion I _ hx)
    · exact .inl (Opens.isZero_stalk_extendByZero_obj _ _ hx)

/-- **The short exact sequence of chart orientation sheaves.** For the orientation sheaf
`𝓛_I = chartOrientationSheaf 𝒜 k I` of the chart at `I` on its regular footprint `V_I`, the
inclusion `u_I` of `V_I ∖ ∂X` (`footprintInteriorOpens`) and the inclusion `i_I : ∂V_I → V_I` of
the regular footprint of the boundary atlas, the sequence of sheaves of `k`-modules on `V_I`
`0 ⟶ (u_I)_! u_I^* 𝓛_I ⟶ 𝓛_I ⟶ (i_I)_* 𝓛^∂_I ⟶ 0` is short exact. The first map is the counit
of extension by zero along `u_I`, the second the boundary map `chartOrientationSheafBoundaryMap`.
No condition on the orders of the groups `Γ_α` in `k` is needed.

It is checked on stalks
(`TopCat.Sheaf.shortExact_of_isZero_stalk_of_isIso_stalkFunctor_map`), as
`SymplecticGeometry.orientationSheaf_shortExact` is for a manifold with boundary: off `∂X` the
counit is an isomorphism on stalks and the stalk of `(i_I)_* 𝓛^∂_I` vanishes; at a point `i_I v`
of `∂X` the stalk of `(u_I)_! u_I^* 𝓛_I` vanishes and the boundary map is an isomorphism on
stalks (`isIso_stalkFunctor_map_chartOrientationSheafBoundaryMap`). -/
theorem chartOrientationSheaf_shortExact (I : Finset A) :
    (ShortComplex.mk _ _
      (𝒜.extendByZeroAdjunction_counit_app_comp_chartOrientationSheafBoundaryMap k I)).ShortExact :=
  TopCat.Sheaf.shortExact_of_isZero_stalk_of_isIso_stalkFunctor_map _
    (𝒜.footprintInteriorOpens I : Set (𝒜.footprint I))ᶜ
    (fun _ hx ↦ (𝒜.footprintInteriorOpens I).isZero_stalk_extendByZero_obj _ hx)
    (fun x hx ↦ by
      obtain ⟨v, rfl⟩ : x ∈ Set.range (𝒜.footprintBoundaryInclusion I) := by
        rw [range_footprintBoundaryInclusion]
        exact notMem_compl_iff.1 hx
      exact 𝒜.isIso_stalkFunctor_map_chartOrientationSheafBoundaryMap k I v)
    (fun _ hx ↦ 𝒜.isZero_stalk_pushforward_footprintBoundaryInclusion I _
      (Set.notMem_compl_iff.1 hx))
    (fun _ hx ↦
      (𝒜.footprintInteriorOpens I).isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app _
        (Set.notMem_compl_iff.1 hx))

end TauCeti.ImplicitAtlasWithBoundary

end
