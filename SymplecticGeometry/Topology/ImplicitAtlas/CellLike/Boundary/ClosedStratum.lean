/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.ClosedStratum
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.RegLocusOrientation.BoundaryMap
public import SymplecticGeometry.Topology.Homeomorph.RestrictAction
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.HomeomorphFinrank
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RestrictMapHomeomorph

/-!
# The closed strata of the boundary stratification

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by `(S, ∂S)`, and
`σ' = σ.boundaryStratification` its restriction to the boundary atlas `𝒜.boundaryAtlas` on `∂X`,
stratified by the lower set `∂S`. For a boundary face `s ∈ ∂S`, the closed stratum `σ'.regStratumIic
I s` of the regular locus of the boundary atlas and the closed stratum `σ.regStratumIic I s` of the
regular locus `X_I^reg` of `𝒜` consist of the same points of `T I`: a point of stratum at most
`s` lies in `∂X_I = σ_I⁻¹(∂S)`, since `∂S` is a lower set. This file identifies them:

* `boundaryRegStratumIicHomeomorph I s`: the homeomorphism `σ'.regStratumIic I s ≃ₜ
  σ.regStratumIic I s`, which is the inclusion `regLocusBoundaryAtlasInclusion I` of the regular
  locus of the boundary atlas into `X_I^reg` on points
  (`coe_boundaryRegStratumIicHomeomorph_apply`);
* `boundaryRegStratumIioHomeomorph I s`: the same for the boundaries `σ'.regStratumIio I s` and
  `σ.regStratumIio I s` of the closed strata, the restriction of `boundaryRegStratumIicHomeomorph`
  (`inclusion_boundaryRegStratumIioHomeomorph`);
* `ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion`: followed by the inclusion of `Y_I^s` in
  `X_I^reg`, the homeomorphism is the inclusion of the closed stratum of `s` of the boundary
  stratification followed by `regLocusBoundaryAtlasInclusion I`, as a square in `TopCat`;
* `inclusion_boundaryRegStratumIicHomeomorph`: for `s ≤ t` in `∂S`, the homeomorphisms commute
  with the inclusions of the closed strata of `s` in those of `t`, also as a square in `TopCat`
  (`ofHom_inclusion_comp_boundaryRegStratumIicHomeomorph`);
* `boundaryRegStratumIicHomeomorph_restrictAction`: the homeomorphism intertwines the actions of
  `Γ_I`, restricted to the closed strata from the regular loci.
* `boundaryRegStratumIicOrientationSheafIso I k s`: the pushforward along
  `boundaryRegStratumIicHomeomorph I s` of the orientation sheaf of the closed stratum of `s` of
  the boundary stratification is the orientation sheaf of `Y_I^s`. Both closed strata are
  manifolds with boundary of dimension `dim s + m_I`, but each has charts of its own, so it is
  the transport between two such pairs, in the namespace `TauCeti.IsManifoldBoundaryPair`,
  `orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair`.
* `isHom_boundaryRegStratumIicOrientationSheafIso_hom`: that isomorphism, read in the orientation
  sheaves for the charts of the closed strata, is a morphism of `Γ_I`-equivariant sheaves, by
  `isHom_orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_hom` in the namespace
  `TauCeti.IsManifoldBoundaryPair` and the equivariance of the homeomorphism.
* `isHom_pullbackCompIsoOfEq_hom_app_comp_inv_app_boundaryRegStratumIicHomeomorph`: for a
  `Γ_I`-equivariant sheaf on `X_I^reg`, the identification of its pullbacks to the closed stratum
  of `s` of the boundary stratification along the two sides of that square is equivariant.
* `pushforward_map_regStratumBoundaryMap_boundaryStratification`: for `t < t'` in `∂S` with
  `dim t' = dim t + 1`, the boundary map `regStratumBoundaryMap` of the boundary stratification,
  pushed forward along `boundaryRegStratumIicHomeomorph I t`, is `σ.regStratumBoundaryMap I k`
  once `boundaryRegStratumIicOrientationSheafIso` at `t` and at `t'` is inserted through the base
  change isomorphism of the square of the inclusions of closed strata. The proof compares stalks
  at the points outside `∂Y_I^t`, where both boundary maps are read on stalks.

These follow `restrictRegStratumIicHomeomorph`, `restrictRegStratumIioHomeomorph`,
`restrictRegStratumIicOrientationSheafIso`, `isHom_restrictRegStratumIicOrientationSheafIso_hom`
and `pushforward_map_regStratumBoundaryMap_restrictCellLikeStratification`
(`CellLike/Restrict/Basic.lean`), which do the same for the restricted stratification
`σ.restrictCellLikeStratification s`; the proof of the last is adapted here step for step.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

noncomputable section

open Set

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

open _root_.TopCat (restrictAction restrictAction_apply_coe)

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  (I : Finset A)

variable {σ I} in
/-- A point of the regular locus of the boundary atlas lies in the closed stratum of a boundary
face `s` for the boundary stratification if and only if its image in `X_I^reg` lies in the closed
stratum `Y_I^s` of `σ`. -/
theorem mem_regStratumIic_boundaryStratification_iff {s : bdS}
    {y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I} :
    y ∈ σ.boundaryStratification.regStratumIic I s ↔
      𝒜.regLocusBoundaryAtlasInclusion I y ∈ σ.regStratumIic I s := by
  simp [← Subtype.coe_le_coe]

variable {σ I} in
/-- A point of the regular locus of the boundary atlas lies in the boundary of the closed stratum
of a boundary face `s` for the boundary stratification if and only if its image in `X_I^reg` lies
in the boundary `∂Y_I^s` of the closed stratum of `σ`. -/
theorem mem_regStratumIio_boundaryStratification_iff {s : bdS}
    {y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I} :
    y ∈ σ.boundaryStratification.regStratumIio I s ↔
      𝒜.regLocusBoundaryAtlasInclusion I y ∈ σ.regStratumIio I s := by
  simp [← Subtype.coe_lt_coe]

variable {σ I} in
/-- A point of `X_I^reg` whose stratum lies below a boundary face lies in the image of the regular
locus of the boundary atlas, since the boundary faces `∂S` form a lower set. -/
theorem mem_range_regLocusBoundaryAtlasInclusion_of_mem_regStratumIic {s : bdS}
    {z : 𝒜.regLocus I} (hz : z ∈ σ.regStratumIic I s) :
    z ∈ range (𝒜.regLocusBoundaryAtlasInclusion I) := by
  rw [range_regLocusBoundaryAtlasInclusion]
  exact σ.mem_boundary_iff.2 (bdS.lower (mem_regStratumIic_iff.1 hz) s.property)

/-- The image of the closed stratum of a boundary face `s` for the boundary stratification under
the inclusion `regLocusBoundaryAtlasInclusion I` is the closed stratum `Y_I^s` of `σ`. -/
theorem image_regLocusBoundaryAtlasInclusion_regStratumIic (s : bdS) :
    𝒜.regLocusBoundaryAtlasInclusion I '' σ.boundaryStratification.regStratumIic I s =
      σ.regStratumIic I s := by
  ext z
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact mem_regStratumIic_boundaryStratification_iff.1 hy
  · obtain ⟨y, rfl⟩ := mem_range_regLocusBoundaryAtlasInclusion_of_mem_regStratumIic hz
    exact ⟨y, mem_regStratumIic_boundaryStratification_iff.2 hz, rfl⟩

/-- The image of the boundary of the closed stratum of a boundary face `s` for the boundary
stratification under the inclusion `regLocusBoundaryAtlasInclusion I` is the boundary `∂Y_I^s` of
the closed stratum of `σ`. -/
theorem image_regLocusBoundaryAtlasInclusion_regStratumIio (s : bdS) :
    𝒜.regLocusBoundaryAtlasInclusion I '' σ.boundaryStratification.regStratumIio I s =
      σ.regStratumIio I s := by
  ext z
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact mem_regStratumIio_boundaryStratification_iff.1 hy
  · obtain ⟨y, rfl⟩ := mem_range_regLocusBoundaryAtlasInclusion_of_mem_regStratumIic
      (regStratumIio_subset_regStratumIic hz)
    exact ⟨y, mem_regStratumIio_boundaryStratification_iff.2 hz, rfl⟩

/-- **The closed strata of the boundary stratification.** For a boundary face `s ∈ ∂S`, the closed
stratum of `s` of the regular locus at `I` of the boundary stratification `σ.boundaryStratification`
is homeomorphic to the closed stratum `Y_I^s` of the regular locus of `σ`: both consist of the
points of `𝒜.regLocus I` whose stratum is at most `s`, and the homeomorphism is the identity on
them. It is the embedding `regLocusBoundaryAtlasInclusion I` onto its image. -/
def boundaryRegStratumIicHomeomorph (s : bdS) :
    σ.boundaryStratification.regStratumIic I s ≃ₜ σ.regStratumIic I s :=
  ((𝒜.isEmbedding_regLocusBoundaryAtlasInclusion I).homeomorphImage _).trans
    (Homeomorph.setCongr (σ.image_regLocusBoundaryAtlasInclusion_regStratumIic I s))

/-- `boundaryRegStratumIicHomeomorph` commutes with the inclusions into `X_I^reg`: followed by the
inclusion of `Y_I^s`, it is the inclusion `regLocusBoundaryAtlasInclusion I` of the regular locus
of the boundary atlas, restricted to the closed stratum of `s`. -/
@[simp]
theorem coe_boundaryRegStratumIicHomeomorph_apply (s : bdS)
    (y : σ.boundaryStratification.regStratumIic I s) :
    (σ.boundaryRegStratumIicHomeomorph I s y : 𝒜.regLocus I) =
      𝒜.regLocusBoundaryAtlasInclusion I y :=
  (rfl)

/-- The inverse of `boundaryRegStratumIicHomeomorph`, followed by the inclusion
`regLocusBoundaryAtlasInclusion I`, is the inclusion of `Y_I^s` into `X_I^reg`. -/
@[simp]
theorem regLocusBoundaryAtlasInclusion_boundaryRegStratumIicHomeomorph_symm_apply (s : bdS)
    (z : σ.regStratumIic I s) :
    𝒜.regLocusBoundaryAtlasInclusion I ((σ.boundaryRegStratumIicHomeomorph I s).symm z) = z :=
  congrArg Subtype.val ((σ.boundaryRegStratumIicHomeomorph I s).apply_symm_apply z)

/-- The inverse of `boundaryRegStratumIicHomeomorph` is the identity on the points of `X_I`. -/
@[simp]
theorem coe_coe_coe_boundaryRegStratumIicHomeomorph_symm_apply (s : bdS)
    (z : σ.regStratumIic I s) :
    ((((σ.boundaryRegStratumIicHomeomorph I s).symm z :
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I) : 𝒜.boundary I) : T I) = z := by
  rw [← coe_regLocusBoundaryAtlasInclusion_apply,
    regLocusBoundaryAtlasInclusion_boundaryRegStratumIicHomeomorph_symm_apply]

/-- `boundaryRegStratumIicHomeomorph` is compatible with the inclusions of closed strata: for
`s ≤ t` in `∂S`, it commutes with the inclusions of the closed strata of `s` in those of `t`, for
the boundary stratification and for `σ`. -/
theorem inclusion_boundaryRegStratumIicHomeomorph {s t : bdS} (hst : s ≤ t)
    (y : σ.boundaryStratification.regStratumIic I s) :
    inclusion (regStratumIic_subset_regStratumIic (σ := σ) (I := I) (Subtype.coe_le_coe.2 hst))
        (σ.boundaryRegStratumIicHomeomorph I s y) =
      σ.boundaryRegStratumIicHomeomorph I t
        (inclusion (regStratumIic_subset_regStratumIic hst) y) :=
  (rfl)

/-- `boundaryRegStratumIicHomeomorph` is compatible with the inclusions of closed strata, as an
equation of continuous maps: for `s ≤ t` in `∂S`, the inclusion `Y_I^s ⊆ Y_I^t` after
`boundaryRegStratumIicHomeomorph I s` is `boundaryRegStratumIicHomeomorph I t` after the inclusion
of the closed strata of the boundary stratification. -/
theorem inclusion_comp_boundaryRegStratumIicHomeomorph {s t : bdS} (hst : s ≤ t) :
    (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic (σ := σ) (I := I)
        (Subtype.coe_le_coe.2 hst))).comp
        (σ.boundaryRegStratumIicHomeomorph I s).toContinuousMap =
      (σ.boundaryRegStratumIicHomeomorph I t).toContinuousMap.comp
        (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hst)) :=
  ContinuousMap.ext <| σ.inclusion_boundaryRegStratumIicHomeomorph I hst

open _root_.CategoryTheory in
/-- `boundaryRegStratumIicHomeomorph` is compatible with the inclusions of closed strata, as a
commutative square in `TopCat`. -/
theorem ofHom_inclusion_comp_boundaryRegStratumIicHomeomorph {s t : bdS} (hst : s ≤ t) :
    TopCat.ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hst)) ≫
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.boundaryRegStratumIicHomeomorph I t)).hom =
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.boundaryRegStratumIicHomeomorph I s)).hom ≫
        TopCat.ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic (σ := σ)
          (I := I) (Subtype.coe_le_coe.2 hst))) :=
  congrArg TopCat.ofHom (σ.inclusion_comp_boundaryRegStratumIicHomeomorph I hst).symm

open _root_.CategoryTheory in
/-- `boundaryRegStratumIicHomeomorph` is compatible with the inclusions into the regular loci, as
a commutative square in `TopCat`: the inclusion of the closed stratum of `s` of the boundary
stratification in the regular locus of the boundary atlas, followed by
`regLocusBoundaryAtlasInclusion I`, is `boundaryRegStratumIicHomeomorph I s` followed by the
inclusion of `Y_I^s` in `X_I^reg`. -/
theorem ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion (s : bdS) :
    TopCat.ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic I s)) ≫
        TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I) =
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.boundaryRegStratumIicHomeomorph I s)).hom ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)) := by
  ext y
  simp only [TopCat.hom_comp, ContinuousMap.comp_apply, TopCat.hom_ofHom, TopCat.isoOfHomeo_hom]
  exact congrArg Subtype.val (σ.coe_boundaryRegStratumIicHomeomorph_apply I s y).symm

/-- **The boundaries of the closed strata of the boundary stratification.** For a boundary face
`s ∈ ∂S`, the boundary of the closed stratum of `s` of the regular locus at `I` of the boundary
stratification is homeomorphic to the boundary `∂Y_I^s` of the closed stratum of `σ`: both
consist of the points of `𝒜.regLocus I` whose stratum lies strictly below `s`, and the
homeomorphism is the identity on them. -/
def boundaryRegStratumIioHomeomorph (s : bdS) :
    σ.boundaryStratification.regStratumIio I s ≃ₜ σ.regStratumIio I s :=
  ((𝒜.isEmbedding_regLocusBoundaryAtlasInclusion I).homeomorphImage _).trans
    (Homeomorph.setCongr (σ.image_regLocusBoundaryAtlasInclusion_regStratumIio I s))

/-- `boundaryRegStratumIioHomeomorph` commutes with the inclusions into `X_I^reg`: followed by the
inclusion of `∂Y_I^s`, it is the inclusion `regLocusBoundaryAtlasInclusion I`, restricted to the
boundary of the closed stratum of `s`. -/
@[simp]
theorem coe_boundaryRegStratumIioHomeomorph_apply (s : bdS)
    (y : σ.boundaryStratification.regStratumIio I s) :
    (σ.boundaryRegStratumIioHomeomorph I s y : 𝒜.regLocus I) =
      𝒜.regLocusBoundaryAtlasInclusion I y :=
  (rfl)

/-- The inverse of `boundaryRegStratumIioHomeomorph`, followed by the inclusion
`regLocusBoundaryAtlasInclusion I`, is the inclusion of `∂Y_I^s` into `X_I^reg`. -/
@[simp]
theorem regLocusBoundaryAtlasInclusion_boundaryRegStratumIioHomeomorph_symm_apply (s : bdS)
    (z : σ.regStratumIio I s) :
    𝒜.regLocusBoundaryAtlasInclusion I ((σ.boundaryRegStratumIioHomeomorph I s).symm z) = z :=
  congrArg Subtype.val ((σ.boundaryRegStratumIioHomeomorph I s).apply_symm_apply z)

/-- The inverse of `boundaryRegStratumIioHomeomorph` is the identity on the points of `X_I`. -/
@[simp]
theorem coe_coe_coe_boundaryRegStratumIioHomeomorph_symm_apply (s : bdS)
    (z : σ.regStratumIio I s) :
    ((((σ.boundaryRegStratumIioHomeomorph I s).symm z :
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I) : 𝒜.boundary I) : T I) = z := by
  rw [← coe_regLocusBoundaryAtlasInclusion_apply,
    regLocusBoundaryAtlasInclusion_boundaryRegStratumIioHomeomorph_symm_apply]

/-- `boundaryRegStratumIicHomeomorph` carries the boundary of the closed stratum of `s` of the
boundary stratification onto `∂Y_I^s`: on it, it is `boundaryRegStratumIioHomeomorph`. -/
theorem inclusion_boundaryRegStratumIioHomeomorph (s : bdS)
    (y : σ.boundaryStratification.regStratumIio I s) :
    inclusion regStratumIio_subset_regStratumIic (σ.boundaryRegStratumIioHomeomorph I s y) =
      σ.boundaryRegStratumIicHomeomorph I s (inclusion regStratumIio_subset_regStratumIic y) :=
  (rfl)

/-- **`boundaryRegStratumIicHomeomorph` is `Γ_I`-equivariant.** For a boundary face `s`, it
intertwines the action of `Γ_I` on the closed stratum of `s` of the boundary stratification,
restricted from the regular locus of the boundary atlas, with the action on `Y_I^s` restricted from
that on `X_I^reg`. -/
theorem boundaryRegStratumIicHomeomorph_restrictAction (s : bdS) (g : (α : I) → Γ α)
    (y : σ.boundaryStratification.regStratumIic I s) :
    σ.boundaryRegStratumIicHomeomorph I s
        (restrictAction (Y := TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I))
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct I)
          (σ.boundaryStratification.regStratumIic I s)
          (σ.boundaryStratification.mapsTo_regLocusAct_regStratumIic I s) g y) =
      restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (σ.regStratumIic I s)
        (σ.mapsTo_regLocusAct_regStratumIic I s) g (σ.boundaryRegStratumIicHomeomorph I s y) := by
  refine Subtype.ext ?_
  rw [coe_boundaryRegStratumIicHomeomorph_apply, restrictAction_apply_coe,
    restrictAction_apply_coe, coe_boundaryRegStratumIicHomeomorph_apply,
    regLocusBoundaryAtlasInclusion_act]

section OrientationSheaf

open _root_.CategoryTheory SymplecticGeometry

variable (k : Type u) [Ring k] (s : bdS)

/-- **The orientation sheaves of the closed strata of the boundary stratification.** For a
boundary face `s ∈ ∂S`, the pushforward along `boundaryRegStratumIicHomeomorph I s` of the
orientation sheaf of the closed stratum of `s` of the boundary stratification is isomorphic to the
orientation sheaf of the closed stratum `Y_I^s` of `σ`. Both are manifolds with boundary of the
same dimension `dim s + m_I`, each with charts of its own, so it is the transport
`TauCeti.IsManifoldBoundaryPair.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair`
along the homeomorphism. -/
def boundaryRegStratumIicOrientationSheafIso :
    (TopCat.Sheaf.pushforward (ModuleCat.{u} k)
        (TopCat.isoOfHomeo (X := TopCat.of (σ.boundaryStratification.regStratumIic I s))
          (Y := TopCat.of (σ.regStratumIic I s)) (σ.boundaryRegStratumIicHomeomorph I s)).hom).obj
        ((σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k) ≅
      (σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k :=
  (σ.isManifoldBoundaryPair_regStratumIic I
    s).orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
    (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I s)
    (σ.boundaryRegStratumIicHomeomorph I s)

theorem boundaryRegStratumIicOrientationSheafIso_def :
    σ.boundaryRegStratumIicOrientationSheafIso I k s =
      (σ.isManifoldBoundaryPair_regStratumIic I
        s).orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
        (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I s)
        (σ.boundaryRegStratumIicHomeomorph I s) :=
  (rfl)

/-- **`boundaryRegStratumIicOrientationSheafIso` is `Γ_I`-equivariant.** For a boundary face `s`,
the transport `boundaryRegStratumIicOrientationSheafIso I k s` of orientation sheaves, read in the
orientation sheaves of the two closed strata of `s` for their charts through
`TauCeti.IsManifoldBoundaryPair.orientationSheaf_def`, is a morphism of equivariant sheaves: from
the pushforward along `boundaryRegStratumIicHomeomorph I s` of the equivariant structure of the
orientation sheaf of the closed stratum of `s` of the boundary stratification, for the action of
`Γ_I` restricted from the regular locus of the boundary atlas, to the equivariant structure of the
orientation sheaf of `Y_I^s` for the action restricted from `X_I^reg`. -/
theorem isHom_boundaryRegStratumIicOrientationSheafIso_hom :
    letI := (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
    EquivariantStructure.IsHom
      ((orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf _)
        (restrictAction (Y := TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I))
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct I)
          (σ.boundaryStratification.regStratumIic I s)
          (σ.boundaryStratification.mapsTo_regLocusAct_regStratumIic I s))).pushforward
        (TopCat.isoOfHomeo (X := TopCat.of (σ.boundaryStratification.regStratumIic I s))
          (Y := TopCat.of (σ.regStratumIic I s)) (σ.boundaryRegStratumIicHomeomorph I s)).hom
        (σ.boundaryRegStratumIicHomeomorph_restrictAction I s))
      (orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf _)
        (restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (σ.regStratumIic I s)
          (σ.mapsTo_regLocusAct_regStratumIic I s)))
      ((TopCat.Sheaf.pushforward _ (TopCat.isoOfHomeo
          (X := TopCat.of (σ.boundaryStratification.regStratumIic I s))
          (Y := TopCat.of (σ.regStratumIic I s)) (σ.boundaryRegStratumIicHomeomorph I s)).hom).map
          (eqToHom ((σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I
            s).orientationSheaf_def k).symm) ≫
        (σ.boundaryRegStratumIicOrientationSheafIso I k s).hom ≫
        eqToHom ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_def k)) := by
  rw [boundaryRegStratumIicOrientationSheafIso_def]
  open IsManifoldBoundaryPair in
  exact isHom_orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_hom
    k _ _ _ _ _ (σ.boundaryRegStratumIicHomeomorph_restrictAction I s)

end OrientationSheaf

section Equivariant

open _root_.CategoryTheory SymplecticGeometry EquivariantStructure

variable (k : Type u) [Ring k] (s : bdS)

/-- **The square of the closed strata is equivariant.** For a `Γ_I`-equivariant sheaf `F` of
`k`-modules on `X_I^reg`, the identification `ι'^* j^* F ≅ φ^* ι^* F` given by the square
`ι' ≫ j = φ ≫ ι` (`ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion`), for the inclusions
`ι'` and `ι` of the closed strata of `s`, `j = regLocusBoundaryAtlasInclusion I` and
`φ = boundaryRegStratumIicHomeomorph I s`, is a morphism of equivariant sheaves: from the
restriction to the closed stratum of `s` of the boundary stratification of the pullback of `F`
along `j`, to the pullback along `φ` of the restriction of `F` to `Y_I^s`. Both identifications
pass through the pullback along the common composite. -/
theorem isHom_pullbackCompIsoOfEq_hom_app_comp_inv_app_boundaryRegStratumIicHomeomorph
    {F : (TopCat.of (𝒜.regLocus I)).Sheaf (ModuleCat.{u} k)}
    (e : EquivariantStructure (𝒜.regLocusAct I) F) :
    IsHom ((e.pullback (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))
        (𝒜.regLocusBoundaryAtlasInclusion_act I)).restrict
        (σ.boundaryStratification.regStratumIic I s)
        (σ.boundaryStratification.mapsTo_regLocusAct_regStratumIic I s))
      ((e.restrict (σ.regStratumIic I s) (σ.mapsTo_regLocusAct_regStratumIic I s)).pullback
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.boundaryRegStratumIicHomeomorph I s)).hom
        -- `by exact`: the action on `Y_I^s` is known only once `e.restrict` is elaborated
        (by exact σ.boundaryRegStratumIicHomeomorph_restrictAction I s))
      ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I s)).hom.app F ≫
        (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (f := (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            (σ.boundaryRegStratumIicHomeomorph I s)).hom)
          (g := TopCat.ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s))) rfl).inv.app
          F) := by
  have hY' := σ.boundaryStratification.mapsTo_regLocusAct_regStratumIic I s
  have hY := σ.mapsTo_regLocusAct_regStratumIic I s
  have hι' := TopCat.ofHom_subtypeVal_restrictAction
    (Y := TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)) _ _ hY'
  have hι := TopCat.ofHom_subtypeVal_restrictAction (Y := TopCat.of (𝒜.regLocus I)) _ _ hY
  -- the composite `φ ≫ ι` intertwines the actions
  have hq : ∀ (g : (α : I) → Γ α) y,
      ((TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.boundaryRegStratumIicHomeomorph I s)).hom ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))
        (restrictAction (Y := TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I))
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct I)
          (σ.boundaryStratification.regStratumIic I s) hY' g y) =
      𝒜.regLocusAct I g (((TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
        (σ.boundaryRegStratumIicHomeomorph I s)).hom ≫
          TopCat.ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s))) y) := fun g y ↦
    (congrArg _ (σ.boundaryRegStratumIicHomeomorph_restrictAction I s g y)).trans (hι g _)
  have h3 := IsHom.pullbackCompIsoOfEq_hom_app_of_eq (A := ModuleCat.{u} k) (e'' := e)
    (π := MonoidHom.id _) (π' := MonoidHom.id _) hι' (𝒜.regLocusBoundaryAtlasInclusion_act I) hq
    (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I s)
  have h4 := IsHom.pullbackCompIsoOfEq_inv_app_of_eq (A := ModuleCat.{u} k) (e'' := e)
    (π := MonoidHom.id _) (π' := MonoidHom.id _)
    (σ.boundaryRegStratumIicHomeomorph_restrictAction I s) hι hq rfl
  simp only [MonoidHom.id_comp, comap_id] at h3 h4
  rw [EquivariantStructure.restrict_def, EquivariantStructure.restrict_def]
  exact h3.comp h4

end Equivariant

section BoundaryMap

open _root_.CategoryTheory _root_.TopCat Module SymplecticGeometry

variable (k : Type u) [Ring k]

/-- **The boundary maps of the boundary stratification.** For boundary faces `t < t'` in `∂S`
with `dim t' = dim t + 1`, write `φ_t`, `φ_t'` for the homeomorphisms
`boundaryRegStratumIicHomeomorph I t`, `boundaryRegStratumIicHomeomorph I t'` of the closed
strata `Y'_t`, `Y'_t'` of the boundary stratification with `Y_I^t`, `Y_I^t'`, and `i'`, `i` for
the inclusions `Y'_t → Y'_t'` and `Y_I^t → Y_I^t'`.

Then the pushforward along `φ_t` of the boundary map `regStratumBoundaryMap` of the boundary
stratification, followed by `boundaryRegStratumIicOrientationSheafIso I k t`, is the inverse
base change isomorphism `(φ_t)_* i'^* ≅ i^* (φ_t')_*` of the square of the inclusions
(`ofHom_inclusion_comp_boundaryRegStratumIicHomeomorph`), followed by `i^*` of
`boundaryRegStratumIicOrientationSheafIso I k t'` and by the boundary map
`σ.regStratumBoundaryMap I k` of `σ`. -/
theorem pushforward_map_regStratumBoundaryMap_boundaryStratification
    {t t' : bdS} (htt' : t < t') (hdim : dim t' = dim t + 1) :
    (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
        (σ.boundaryRegStratumIicHomeomorph I t)).hom).map
        (σ.boundaryStratification.regStratumBoundaryMap I k htt' hdim) ≫
      (σ.boundaryRegStratumIicOrientationSheafIso I k t).hom =
    (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I t'))
        (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I t))
        (f' := ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)))
        (f := ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic (σ := σ)
          (I := I) (Subtype.coe_le_coe.2 htt'.le))))
        (σ.ofHom_inclusion_comp_boundaryRegStratumIicHomeomorph I htt'.le)).inv.app
        ((σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I
          t').orientationSheaf k) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := I)
            (Subtype.coe_le_coe.2 htt'.le))))).map
        (σ.boundaryRegStratumIicOrientationSheafIso I k t').hom ≫
      σ.regStratumBoundaryMap I k (Subtype.coe_lt_coe.2 htt') hdim := by
  -- compare the stalks at the points `φ_t y'` with `y'` outside the boundary of `Y'_t`
  refine (σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf_hom_ext k fun y hy ↦ ?_
  obtain ⟨y', rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I t)).hom).2 y
  have hBC := Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app (ModuleCat.{u} k)
    (i := (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I t')).hom)
    (i' := (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I t)).hom)
    (f' := ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)))
    (f := ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic (σ := σ)
          (I := I) (Subtype.coe_le_coe.2 htt'.le))))
    (σ.ofHom_inclusion_comp_boundaryRegStratumIicHomeomorph I htt'.le)
    ((σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I
          t').orientationSheaf k) y'
  have hL : (Presheaf.stalkFunctor (ModuleCat.{u} k)
      ((isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I t)).hom y')).map
        ((Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
          (σ.boundaryRegStratumIicHomeomorph I t)).hom).map
          (σ.boundaryStratification.regStratumBoundaryMap I k htt' hdim) ≫
        (σ.boundaryRegStratumIicOrientationSheafIso I k t).hom).hom =
      Presheaf.stalkPushforward (ModuleCat.{u} k)
          (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I t)).hom _ y' ≫
        (Presheaf.stalkFunctor (ModuleCat.{u} k) y').map
          (σ.boundaryStratification.regStratumBoundaryMap I k htt' hdim).hom ≫
        ((σ.isManifoldBoundaryPair_regStratumIic I
          t).orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair k
          (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I t)
          (σ.boundaryRegStratumIicHomeomorph I t) y').hom := by
    rw [IsManifoldBoundaryPair.orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_def]
    exact Sheaf.stalkFunctor_map_pushforward_map_comp_iso_hom
      (f := (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I t)).hom)
      (σ.boundaryRegStratumIicHomeomorph I t).isInducing
      (σ.boundaryRegStratumIicOrientationSheafIso I k t)
      (σ.boundaryStratification.regStratumBoundaryMap I k htt' hdim) y'
  have hy' : ((y' : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)) ∉
      σ.boundaryStratification.regStratumIio I t :=
    fun h ↦ hy (mem_regStratumIio_boundaryStratification_iff.1 h)
  let := (σ.isManifoldBoundaryPair_regStratumIic I t').boundary.chartedSpace
  let := (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I
    t').boundary.chartedSpace
  have hR := IsManifoldBoundaryPair.stalkFunctor_map_orientationSheafRestrictMap_hom_naturality k
    (modelWithCornersHalfSpaceOrSelf.{u}
      (dim t' + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
    (modelWithCornersHalfSpaceOrSelf.{u}
      (dim t' + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
    (σ.isManifoldBoundaryPair_regStratumIic I t)
    (regStratumIic_subset_regStratumIio (Subtype.coe_lt_coe.2 htt'))
    (isOpen_regStratumIic_diff_regStratumIio (Subtype.coe_lt_coe.2 htt') hdim)
    (by rw [finrank_ulift, finrank_euclideanSpace_fin]; congr 1; omega)
    (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I t)
    (regStratumIic_subset_regStratumIio htt')
    (isOpen_regStratumIic_diff_regStratumIio htt' hdim)
    (by rw [finrank_ulift, finrank_euclideanSpace_fin]; congr 1; omega)
    (σ.boundaryRegStratumIioHomeomorph I t') (σ.boundaryRegStratumIicHomeomorph I t)
    (fun _ ↦ rfl) y' hy'
  -- the left side is the stalk map of the boundary map of the boundary stratification at `y'`;
  -- cancel the stalk map of the base change isomorphism
  rw [hL]
  refine (cancel_epi ((Presheaf.stalkFunctor (ModuleCat.{u} k) _).map
    ((Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I t'))
        (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I t))
        (f' := ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)))
        (f := ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic (σ := σ)
          (I := I) (Subtype.coe_le_coe.2 htt'.le))))
        (σ.ofHom_inclusion_comp_boundaryRegStratumIicHomeomorph I htt'.le)).hom.app
        ((σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I
          t').orientationSheaf k)).hom)).1 ?_
  have hX : ∀ G, (Presheaf.stalkFunctor (ModuleCat.{u} k)
      ((isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I t)).hom y')).map
      ((Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I t'))
        (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I t))
        (σ.ofHom_inclusion_comp_boundaryRegStratumIicHomeomorph I htt'.le)).hom.app G).hom ≫
      (Presheaf.stalkFunctor (ModuleCat.{u} k)
      ((isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I t)).hom y')).map
      ((Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I t'))
        (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I t))
        (σ.ofHom_inclusion_comp_boundaryRegStratumIicHomeomorph I htt'.le)).inv.app G).hom =
      𝟙 _ := fun G ↦ by
    rw [← Functor.map_comp, ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id_app]
    exact (Presheaf.stalkFunctor _ _).map_id _
  -- `erw`: the stalks of the pushforward sheaves are those of the presheaf pushforwards only by
  -- unfolding, so the goal is not type correct at reducible transparency and `rw` fails
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp]
  erw [reassoc_of% hX]
  erw [Sheaf.pullbackPushforwardBaseChangeIsoOfIso_hom]
  have hBC' := (Iso.comp_inv_eq _).1 ((Category.assoc _ _ _).trans hBC)
  refine ((Category.assoc _ _ _).symm.trans (eq_whisker hBC' _)).trans ?_
  simp only [Category.assoc]
  refine (Iso.inv_comp_eq _).2 ?_
  -- move `boundaryRegStratumIicOrientationSheafIso` at `t'` past the inverse image, and read both
  -- boundary maps on stalks
  refine Eq.trans ?_ (Sheaf.stalkPullbackIso_hom_naturality_assoc (A := ModuleCat.{u} k)
    (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic (σ := σ)
      (I := I) (Subtype.coe_le_coe.2 htt'.le))))
    (σ.boundaryRegStratumIicOrientationSheafIso I k t').hom
    ((isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I t)).hom y') _)
  refine Eq.trans ?_ (whisker_eq _ (stalkPullbackIso_hom_comp_stalkFunctor_map_regStratumBoundaryMap
    I k (Subtype.coe_lt_coe.2 htt') hdim _).symm)
  refine Eq.trans (whisker_eq _ ((Category.assoc _ _ _).symm.trans (eq_whisker
    (stalkPullbackIso_hom_comp_stalkFunctor_map_regStratumBoundaryMap I k htt' hdim y') _))) ?_
  simp only [Category.assoc]
  -- the naturality of `orientationSheafRestrictMap` along `boundaryRegStratumIioHomeomorph` and
  -- `φ_t`, and of `orientationSheafBoundaryIso` along `φ_t'`, after comparing the two transports
  -- of the orientation sheaf of the boundary of `Y'_t'`
  refine Eq.trans (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _ hR))))) ?_
  have hB := (σ.isManifoldBoundaryPair_regStratumIic I t').boundary
  refine Eq.trans (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    (hB.orientationSheaf_def_comp_orientationSheafStalkIsoOfFinrankEqOfHomeomorph_assoc k
      (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I t').boundary
      (σ.boundaryRegStratumIioHomeomorph I t')
      (inclusion (regStratumIic_subset_regStratumIio htt') y') _))))) ?_
  refine Eq.trans (whisker_eq _ (whisker_eq _
    (IsManifoldBoundaryPair.stalkFunctor_map_orientationSheafBoundaryIso_hom_naturality_assoc k
      (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I t')
      (σ.isManifoldBoundaryPair_regStratumIic I t')
      (σ.boundaryRegStratumIicHomeomorph I t') (σ.boundaryRegStratumIioHomeomorph I t')
      (fun _ ↦ rfl) (inclusion (regStratumIic_subset_regStratumIio htt') y') _))) ?_
  -- what is left are identifications of stalks at points equal by definition, which are identities
  -- up to unfolding (hence `erw`), and the stalk isomorphism of the transport along `φ_t'`
  refine Eq.trans (eq_whisker (eq_whisker
    (TopCat.Presheaf.eqToHom_congrArg_stalk _ (show _ = _ from rfl)).symm _) _) ?_
  repeat erw [eqToHom_refl]
  repeat erw [Category.id_comp]
  have hS := Sheaf.stalkFunctor_map_pushforward_map_comp_iso_hom
    (f := (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I t')).hom)
    (TopCat.isInducing_of_isIso _)
    (σ.boundaryRegStratumIicOrientationSheafIso I k t') (𝟙 _)
    (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)) y')
  erw [ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id, Category.id_comp] at hS
  refine (Category.assoc _ _ _).symm.trans (eq_whisker ?_ _)
  erw [CategoryTheory.Functor.map_id, Category.id_comp,
    boundaryRegStratumIicOrientationSheafIso_def,
    ← IsManifoldBoundaryPair.orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_def] at hS
  exact hS.symm

end BoundaryMap

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end

end
