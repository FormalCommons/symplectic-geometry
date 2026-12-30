/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.HomeomorphFinrank
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RestrictMapHomeomorph

/-!
# The restricted atlas on a closed stratum

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite preorder
`S` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`), and `s` a stratum. Tau Ceti's
`σ.restrictAtlas s` is the implicit atlas on the closed stratum `(X^≤s, X^<s)`, with thickenings
the closed strata `X_I^≤s`, and `σ.restrictCellLikeStratification s` is its cell-like
stratification by `Iic s`. Its regular locus at `I` is the preimage of `𝒜.regLocus I`
(`regLocus_restrictAtlas`). This file identifies its spaces and orientation sheaves with those of
`σ`:

* `restrictRegLocusHomeomorph I s`: the regular locus of `σ.restrictAtlas s` at `I` is
  homeomorphic to the closed stratum `Y_I^s = σ.regStratumIic I s` of the regular locus of `σ`;
  both are the points of `X_I^reg` of stratum at most `s`, seen in two subspaces of `X_I`.
* `restrictRegStratumIicHomeomorph I s t`: for `t ≤ s`, the closed stratum of `t` of the
  restricted stratification is homeomorphic to `Y_I^t`. It is compatible with the first
  homeomorphism (`inclusion_restrictRegStratumIicHomeomorph`) and with the inclusions of closed
  strata (`inclusion_restrictRegStratumIicHomeomorph_inclusion`).
* `restrictRegStratumIioHomeomorph I s t`: for `t ≤ s`, the boundary of the closed stratum of `t`
  of the restricted stratification is homeomorphic to `∂Y_I^t`, again by the identity on points.
* `pushforward_map_regStratumBoundaryMap_restrictCellLikeStratification`: for `t < t'` in `Iic s`
  with `dim t' = dim t + 1`, the boundary map `regStratumBoundaryMap` of the restricted
  stratification, pushed forward along `restrictRegStratumIicHomeomorph I s t`, is
  `σ.regStratumBoundaryMap I k` once `restrictRegStratumIicOrientationSheafIso` at `t` and at `t'`
  is inserted through the base change isomorphism of the square of the inclusions of closed strata
  (`ofHom_inclusion_comp_restrictRegStratumIicHomeomorph`). The proof compares stalks at the
  points outside the boundary (`TauCeti.IsManifoldBoundaryPair.orientationSheaf_hom_ext`), reads
  both boundary maps on stalks (`stalkPullbackIso_hom_comp_stalkFunctor_map_regStratumBoundaryMap`)
  and applies the naturality of `orientationSheafBoundaryIso` and of `orientationSheafRestrictMap`
  under homeomorphisms
  (`TauCeti.IsManifoldBoundaryPair.stalkFunctor_map_orientationSheafBoundaryIso_hom_naturality`,
  `TauCeti.IsManifoldBoundaryPair.stalkFunctor_map_orientationSheafRestrictMap_hom_naturality`).
* `restrictRegLocusSliceHomeomorph h s`: for `h : I ⊆ J`, the slice `regLocusSlice h` of the
  restricted atlas is homeomorphic to the part `Y_J^s ↓∩ C_IJ` of the slice `C_IJ` of `𝒜` in
  `Y_J^s`, by the restriction of `restrictRegLocusHomeomorph J s`. It commutes with the inclusions
  of the two slices (`ofHom_subtypeVal_comp_restrictRegLocusHomeomorph`) and with the
  footprint maps to the regular loci at `I`
  (`regLocusSliceInterFootprint_restrictRegLocusSliceHomeomorph`,
  `ofHom_regLocusSliceFootprint_comp_restrictRegLocusHomeomorph`), and the extra obstructions
  `s_(J ∖ I)` of the two atlases agree under `restrictRegLocusHomeomorph J s`
  (`kuranishiSdiff_restrictAtlas`, `kuranishiSdiff_comp_restrictRegLocusHomeomorph`).
* `restrictRegStratumSliceHomeomorph h s t`: for `h : I ⊆ J` and `t ≤ s`, the slice
  `Y ↓∩ C` of the restricted atlas in the closed stratum `Y` of `t` at `J` of the restricted
  stratification is homeomorphic to the slice `Y_J^t ↓∩ C_IJ` of `σ`
  (`CellLike/SliceOrientation.lean`), by the restriction of `restrictRegStratumIicHomeomorph J s t`
  (membership by `mem_regLocusSlice_restrictAtlas_iff`). It is compatible with the inclusions of
  the slices in the closed strata (`subtypeVal_comp_restrictRegStratumSliceHomeomorph`, and as a
  square in `TopCat`, `ofHom_subtypeVal_comp_restrictRegStratumIicHomeomorph`) and with
  the footprint maps `regLocusSliceInterFootprint`
  (`regLocusSliceInterFootprint_comp_restrictRegStratumSliceHomeomorph`), it commutes with
  `restrictRegLocusSliceHomeomorph h s` through the inclusions of `Y ↓∩ C` in the slice of the
  restricted atlas and of `Y_J^t ↓∩ C_IJ` in `Y_J^s ↓∩ C_IJ`
  (`ofHom_regStratumIicSliceInclusion_comp_restrictRegLocusSliceHomeomorph`; the latter inclusion
  is `regStratumIicSliceInclusionOfLE`, whose source is written `Y_J^t ↓∩ C_IJ`, and which commutes
  with the inclusions in `Y_J^t ⊆ Y_J^s` and in `C_IJ`:
  `ofHom_regStratumIicSliceInclusionOfLE_comp_subtypeVal`,
  `ofHom_regStratumIicSliceInclusionOfLE_comp_regStratumIicSliceInclusion`), and the normal
  coordinates `s_(J ∖ I)` of the two atlases agree under it
  (`kuranishiSdiff_restrictRegStratumIicHomeomorph`, from `kuranishiSdiff_restrictAtlas`).
* `restrictRegLocusOrientationSheafIso k I s`: the pushforward along `restrictRegLocusHomeomorph`
  of the orientation sheaf of the regular locus of `σ.restrictAtlas s`, for its charts
  `regLocusChartedSpace`, is the orientation sheaf of the manifold with boundary `Y_I^s`
  (`isManifoldBoundaryPair_regStratumIic`).
* `restrictRegStratumIicOrientationSheafIso k I s t`: the pushforward along
  `restrictRegStratumIicHomeomorph` of the orientation sheaf of the closed stratum of `t` of the
  restricted stratification is the orientation sheaf of `Y_I^t`.
* `pushforward_map_regStratumSliceNormalOrientationIso_restrictCellLikeStratification_hom`: for
  `h : I ⊆ J` and `t ≤ s`, the slice comparison `regStratumSliceNormalOrientationIso k h t` of
  the restricted stratification, pushed forward along `restrictRegStratumSliceHomeomorph h s t`,
  is `σ.regStratumSliceNormalOrientationIso k h t` once `restrictRegStratumIicOrientationSheafIso`
  at `J` and at `I` is inserted through the base change isomorphisms
  `TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso` of the square of the inclusions of the
  slices and of the square of their footprint maps. The proof applies the lemma of
  `SymplecticGeometry.IsNormalCoordinate`
pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_inv
  to the normal coordinates `s_(J∖I)`, which agree under `restrictRegStratumIicHomeomorph J s t`,
  and to the footprint maps; the rest moves the readings of the orientation sheaves of the closed
  strata in their charts (`TauCeti.IsManifoldBoundaryPair.orientationSheaf_def`) past the base
  change isomorphisms.

`restrictRegLocusOrientationSheafIso` and `restrictRegStratumIicOrientationSheafIso` are transports
of the orientation sheaf of a manifold with boundary along a homeomorphism.
The regular locus of `σ.restrictAtlas s` is charted on a model of dimension `regLocusDim`, whose
body is not visible here, equal to the dimension `dim s + m_I` of `Y_I^s`, where
`m_I = ∑ α ∈ I, dim E_α`, by `regLocusDim_def`; so the first isomorphism is
`TauCeti.IsManifoldBoundaryPair.orientationSheafPushforwardIsoOfHomeomorph`. The closed strata of
`t` of the two stratifications are manifolds with boundary of the same dimension `dim t + m_I`, so
the second is
`TauCeti.IsManifoldBoundaryPair.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair`.
Their stalk isomorphisms and germ lemmas are those of these two transports.

Finally, `pushforward_map_regLocusSliceNormalOrientationIso_restrictAtlas_hom` compares the slice
comparisons of orientation sheaves on the two slices: the one of the restricted atlas,
`regLocusSliceNormalOrientationIso`, pushed forward along `restrictRegLocusSliceHomeomorph h s`,
is `σ.regStratumSliceNormalOrientationIso k h s`, once `restrictRegLocusOrientationSheafIso` at
`J` and at `I` is applied through the base change isomorphisms
`TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso` of the squares of the inclusions and of the
footprint maps. Its proof applies the same lemma of `SymplecticGeometry.IsNormalCoordinate`,
pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_inv,
to the normal coordinates matched by `kuranishiSdiff_comp_restrictRegLocusHomeomorph`; what is
left are the readings of the orientation sheaves of `Y_J^s` and `Y_I^s` in their charts.

`pushforward_map_pullback_map_regLocusSliceNormalOrientationIso_restrictAtlas_hom` is the same
comparison on the closed stratum of `t ≤ s`: the slice comparison of the restricted atlas,
pulled back to the slice of the closed stratum of `t` of the restricted stratification and pushed
forward along `restrictRegStratumSliceHomeomorph h s t`, is the pullback along the inclusion
`Y_J^t ↓∩ C_IJ ⊆ Y_J^s ↓∩ C_IJ` of the right side of the comparison on the closed stratum of `s`,
once the base change isomorphism of the square of those inclusions is inserted. It follows from
that comparison by the naturality of the base change isomorphism.

The transports are `Γ_I`-equivariant. `restrictRegLocusHomeomorph I s` and
`restrictRegStratumIicHomeomorph I s t` intertwine the actions of `Γ_I`, restricted from the
regular loci of `σ.restrictAtlas s` and of `𝒜` (`restrictRegLocusHomeomorph_regLocusAct`,
`restrictRegStratumIicHomeomorph_restrictAction`). So `restrictRegLocusOrientationSheafIso` and
`restrictRegStratumIicOrientationSheafIso`, read in the orientation sheaves for the charts of the
closed strata, are morphisms of equivariant sheaves, from the pushforward of the structure of the
source (`isHom_restrictRegLocusOrientationSheafIso_hom`,
`isHom_restrictRegStratumIicOrientationSheafIso_hom`): the transports of orientation sheaves along
such homeomorphisms are equivariant
(`SymplecticGeometry.isHom_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom`,
`SymplecticGeometry.isHom_orientationSheafPushforwardIsoOfHomeomorph_hom`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

noncomputable section

open CategoryTheory Module Set Topology SymplecticGeometry

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)

section Homeomorph

variable (I : Finset A) (s : S)

/-- **The regular locus of the restricted atlas.** The regular locus at `I` of the restricted
atlas `σ.restrictAtlas s` on the closed stratum of `s` is homeomorphic to the closed stratum
`Y_I^s` of the regular locus of `σ`: both consist of the points of `𝒜.regLocus I` whose stratum
is at most `s` (`regLocus_restrictAtlas`), and the homeomorphism is the identity on them. -/
def restrictRegLocusHomeomorph : (σ.restrictAtlas s).regLocus I ≃ₜ σ.regStratumIic I s where
  toFun x := ⟨⟨x.val.val, (Set.ext_iff.1 (regLocus_restrictAtlas (σ := σ) (s := s) I) _).1
    x.property⟩, mem_regStratumIic_iff.2 x.val.property⟩
  invFun y := ⟨⟨y.val.val, mem_regStratumIic_iff.1 y.property⟩,
    (Set.ext_iff.1 (regLocus_restrictAtlas (σ := σ) (s := s) I) _).2 y.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _

/-- The homeomorphism `restrictRegLocusHomeomorph` is the identity on the points of `X_I`. -/
@[simp]
theorem coe_coe_restrictRegLocusHomeomorph_apply (x : (σ.restrictAtlas s).regLocus I) :
    ((σ.restrictRegLocusHomeomorph I s x : 𝒜.regLocus I) : T I) = x :=
  (rfl)

/-- The inverse of `restrictRegLocusHomeomorph` is the identity on the points of `X_I`. -/
@[simp]
theorem coe_coe_restrictRegLocusHomeomorph_symm_apply (y : σ.regStratumIic I s) :
    (((σ.restrictRegLocusHomeomorph I s).symm y : σ.stratum I ⁻¹' Iic s) : T I) = y :=
  (rfl)

variable {σ I s} in
/-- A point of the regular locus of the restricted atlas lies in the closed stratum of `t ≤ s`
of the restricted stratification if and only if its image under `restrictRegLocusHomeomorph`
lies in the closed stratum `Y_I^t` of `σ`. -/
theorem mem_regStratumIic_restrictCellLikeStratification_iff {t : Iic s}
    {x : (σ.restrictAtlas s).regLocus I} :
    x ∈ (σ.restrictCellLikeStratification s).regStratumIic I t ↔
      (σ.restrictRegLocusHomeomorph I s x : 𝒜.regLocus I) ∈ σ.regStratumIic I t := by
  simp [← Subtype.coe_le_coe]

/-- **The closed strata of the restricted stratification.** For `t ≤ s`, the closed stratum of
`t` of the regular locus at `I` of the restricted stratification `σ.restrictCellLikeStratification
s` is homeomorphic to the closed stratum `Y_I^t` of the regular locus of `σ`: both consist of the
points of `𝒜.regLocus I` whose stratum is at most `t`, and the homeomorphism is the identity on
them. -/
def restrictRegStratumIicHomeomorph (t : Iic s) :
    (σ.restrictCellLikeStratification s).regStratumIic I t ≃ₜ σ.regStratumIic I t where
  toFun y := ⟨σ.restrictRegLocusHomeomorph I s y.val,
    mem_regStratumIic_restrictCellLikeStratification_iff.1 y.property⟩
  invFun z := ⟨(σ.restrictRegLocusHomeomorph I s).symm
    ⟨z.val, regStratumIic_subset_regStratumIic t.property z.property⟩,
    mem_regStratumIic_restrictCellLikeStratification_iff.2 (by simp)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((σ.restrictRegLocusHomeomorph I s).continuous.comp continuous_subtypeVal |>.subtypeVal
      |>.subtype_mk _)
  continuous_invFun :=
    ((σ.restrictRegLocusHomeomorph I s).symm.continuous.comp
      (continuous_inclusion (regStratumIic_subset_regStratumIic t.property))).subtype_mk _

/-- The homeomorphism `restrictRegStratumIicHomeomorph` is the identity on the points of `X_I`. -/
@[simp]
theorem coe_coe_restrictRegStratumIicHomeomorph_apply (t : Iic s)
    (y : (σ.restrictCellLikeStratification s).regStratumIic I t) :
    ((σ.restrictRegStratumIicHomeomorph I s t y : 𝒜.regLocus I) : T I) =
      ((y : (σ.restrictAtlas s).regLocus I) : σ.stratum I ⁻¹' Iic s) :=
  (rfl)

/-- The inverse of `restrictRegStratumIicHomeomorph` is the identity on the points of `X_I`. -/
@[simp]
theorem coe_coe_coe_restrictRegStratumIicHomeomorph_symm_apply (t : Iic s)
    (z : σ.regStratumIic I t) :
    ((((σ.restrictRegStratumIicHomeomorph I s t).symm z : (σ.restrictAtlas s).regLocus I) :
        σ.stratum I ⁻¹' Iic s) : T I) = z :=
  (rfl)

/-- `restrictRegStratumIicHomeomorph` is compatible with `restrictRegLocusHomeomorph`: followed
by the inclusion `Y_I^t ⊆ Y_I^s`, it is the restriction of `restrictRegLocusHomeomorph` to the
closed stratum of `t` of the restricted stratification. -/
theorem inclusion_restrictRegStratumIicHomeomorph (t : Iic s)
    (y : (σ.restrictCellLikeStratification s).regStratumIic I t) :
    inclusion (regStratumIic_subset_regStratumIic t.property)
        (σ.restrictRegStratumIicHomeomorph I s t y) =
      σ.restrictRegLocusHomeomorph I s y :=
  (rfl)

/-- `restrictRegStratumIicHomeomorph` is compatible with the inclusions of closed strata: for
`t ≤ t'` in `Iic s`, it commutes with the inclusions of the closed strata of `t` in those of
`t'`, for the restricted stratification and for `σ`. -/
theorem inclusion_restrictRegStratumIicHomeomorph_inclusion {t t' : Iic s} (htt' : t ≤ t')
    (y : (σ.restrictCellLikeStratification s).regStratumIic I t) :
    inclusion (regStratumIic_subset_regStratumIic (σ := σ) (I := I) (Subtype.coe_le_coe.2 htt'))
        (σ.restrictRegStratumIicHomeomorph I s t y) =
      σ.restrictRegStratumIicHomeomorph I s t'
        (inclusion (regStratumIic_subset_regStratumIic htt') y) :=
  (rfl)

variable {σ I s} in
/-- A point of the regular locus of the restricted atlas lies in the boundary of the closed
stratum of `t ≤ s` of the restricted stratification if and only if its image under
`restrictRegLocusHomeomorph` lies in the boundary `∂Y_I^t` of the closed stratum of `σ`. -/
theorem mem_regStratumIio_restrictCellLikeStratification_iff {t : Iic s}
    {x : (σ.restrictAtlas s).regLocus I} :
    x ∈ (σ.restrictCellLikeStratification s).regStratumIio I t ↔
      (σ.restrictRegLocusHomeomorph I s x : 𝒜.regLocus I) ∈ σ.regStratumIio I t := by
  simp [← Subtype.coe_lt_coe]

/-- **The boundaries of the closed strata of the restricted stratification.** For `t ≤ s`, the
boundary of the closed stratum of `t` of the regular locus at `I` of the restricted
stratification is homeomorphic to the boundary `∂Y_I^t` of the closed stratum of `σ`: both
consist of the points of `𝒜.regLocus I` whose stratum lies strictly below `t`, and the
homeomorphism is the identity on them. -/
def restrictRegStratumIioHomeomorph (t : Iic s) :
    (σ.restrictCellLikeStratification s).regStratumIio I t ≃ₜ σ.regStratumIio I t where
  toFun y := ⟨σ.restrictRegLocusHomeomorph I s y.val,
    mem_regStratumIio_restrictCellLikeStratification_iff.1 y.property⟩
  invFun z := ⟨(σ.restrictRegLocusHomeomorph I s).symm
    ⟨z.val, regStratumIic_subset_regStratumIic t.property
      (regStratumIio_subset_regStratumIic z.property)⟩,
    mem_regStratumIio_restrictCellLikeStratification_iff.2 z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((σ.restrictRegLocusHomeomorph I s).continuous.comp continuous_subtypeVal |>.subtypeVal
      |>.subtype_mk _)
  continuous_invFun :=
    ((σ.restrictRegLocusHomeomorph I s).symm.continuous.comp
      (continuous_inclusion ((regStratumIio_subset_regStratumIic (σ := σ) (I := I)
        (s := (t : S))).trans (regStratumIic_subset_regStratumIic t.property)))).subtype_mk _

/-- The homeomorphism `restrictRegStratumIioHomeomorph` is the identity on the points of `X_I`. -/
@[simp]
theorem coe_coe_restrictRegStratumIioHomeomorph_apply (t : Iic s)
    (y : (σ.restrictCellLikeStratification s).regStratumIio I t) :
    ((σ.restrictRegStratumIioHomeomorph I s t y : 𝒜.regLocus I) : T I) =
      ((y : (σ.restrictAtlas s).regLocus I) : σ.stratum I ⁻¹' Iic s) :=
  (rfl)

/-- The inverse of `restrictRegStratumIioHomeomorph` is the identity on the points of `X_I`. -/
@[simp]
theorem coe_coe_coe_restrictRegStratumIioHomeomorph_symm_apply (t : Iic s)
    (z : σ.regStratumIio I t) :
    ((((σ.restrictRegStratumIioHomeomorph I s t).symm z : (σ.restrictAtlas s).regLocus I) :
        σ.stratum I ⁻¹' Iic s) : T I) = z :=
  (rfl)

/-- `restrictRegStratumIicHomeomorph` is compatible with the inclusions of closed strata, as an
equation of continuous maps: for `t ≤ t'` in `Iic s`, the inclusion `Y_I^t ⊆ Y_I^{t'}` after
`restrictRegStratumIicHomeomorph I s t` is `restrictRegStratumIicHomeomorph I s t'` after the
inclusion of the closed strata of the restricted stratification. -/
theorem inclusion_comp_restrictRegStratumIicHomeomorph {t t' : Iic s} (htt' : t ≤ t') :
    (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic (σ := σ) (I := I)
        (Subtype.coe_le_coe.2 htt'))).comp
        (σ.restrictRegStratumIicHomeomorph I s t).toContinuousMap =
      (σ.restrictRegStratumIicHomeomorph I s t').toContinuousMap.comp
        (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt')) :=
  ContinuousMap.ext <| σ.inclusion_restrictRegStratumIicHomeomorph_inclusion I s htt'

/-- `restrictRegStratumIicHomeomorph` is compatible with the inclusions of closed strata, as a
commutative square in `TopCat`. -/
theorem ofHom_inclusion_comp_restrictRegStratumIicHomeomorph {t t' : Iic s} (htt' : t ≤ t') :
    TopCat.ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt')) ≫
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.restrictRegStratumIicHomeomorph I s t')).hom =
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.restrictRegStratumIicHomeomorph I s t)).hom ≫
        TopCat.ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic (σ := σ)
          (I := I) (Subtype.coe_le_coe.2 htt'))) :=
  congrArg TopCat.ofHom (σ.inclusion_comp_restrictRegStratumIicHomeomorph I s htt').symm

/-- `restrictRegStratumIicHomeomorph` is compatible with `restrictRegLocusHomeomorph`, as a
commutative square in `TopCat`: for `t ≤ s`, the inclusion of the closed stratum of `t` of the
restricted stratification in the regular locus of `σ.restrictAtlas s`, followed by
`restrictRegLocusHomeomorph I s`, is `restrictRegStratumIicHomeomorph I s t` followed by the
inclusion `Y_I^t ⊆ Y_I^s`. -/
theorem ofHom_subtypeVal_regStratumIic_comp_restrictRegLocusHomeomorph (t : Iic s) :
    TopCat.ofHom (ContinuousMap.subtypeVal
        ((σ.restrictCellLikeStratification s).regStratumIic I t)) ≫
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.restrictRegLocusHomeomorph I s)).hom =
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.restrictRegStratumIicHomeomorph I s t)).hom ≫
        TopCat.ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic (σ := σ)
          (I := I) t.property)) := by
  ext y : 1
  exact (σ.inclusion_restrictRegStratumIicHomeomorph I s t y).symm

section Slice

open _root_.TopCat Set.Notation

/-- The extra obstruction `s_(J ∖ I)` of the restricted atlas `σ.restrictAtlas s` is the
restriction of that of `𝒜` to the closed stratum `X_J^≤s`. -/
@[simp]
theorem kuranishiSdiff_restrictAtlas (s : S) (I J : Finset A) (x : σ.stratum J ⁻¹' Iic s) :
    kuranishiSdiff (σ.restrictAtlas s).kuranishi I J x = kuranishiSdiff 𝒜.kuranishi I J x := by
  ext α
  simp

/-- The extra obstruction `s_(J ∖ I)` of the restricted atlas on its regular locus at `J` is that
of `𝒜` after `restrictRegLocusHomeomorph J s`. -/
theorem kuranishiSdiff_comp_restrictRegLocusHomeomorph (s : S) (I J : Finset A) :
    (fun y : σ.regStratumIic J s ↦ kuranishiSdiff 𝒜.kuranishi I J ((y : 𝒜.regLocus J) : T J)) ∘
        σ.restrictRegLocusHomeomorph J s =
      fun x : (σ.restrictAtlas s).regLocus J ↦
        kuranishiSdiff (σ.restrictAtlas s).kuranishi I J (x : σ.stratum J ⁻¹' Iic s) := by
  ext x : 1
  simp

variable {I J : Finset A} (h : I ⊆ J) (s : S)

variable {σ h s} in
/-- A point of the regular locus at `J` of the restricted atlas lies in its slice over the regular
locus at `I` if and only if its image under `restrictRegLocusHomeomorph J s` lies in the slice
`C_IJ` of `𝒜`. -/
theorem mem_regLocusSlice_restrictAtlas_iff {x : (σ.restrictAtlas s).regLocus J} :
    x ∈ (σ.restrictAtlas s).regLocusSlice h ↔
      (σ.restrictRegLocusHomeomorph J s x : 𝒜.regLocus J) ∈ 𝒜.regLocusSlice h := by
  simp only [mem_regLocusSlice, coe_coe_restrictRegLocusHomeomorph_apply]
  refine ⟨fun ⟨hx, hreg⟩ ↦ ⟨(σ.mem_kuranishiZeroSet_restrictAtlas s).1 hx, ?_⟩,
    fun ⟨hx, hreg⟩ ↦ ⟨(σ.mem_kuranishiZeroSet_restrictAtlas s).2 hx, ?_⟩⟩
  · simpa using hreg
  · simpa using hreg

/-- **The slice of the restricted atlas.** For `I ⊆ J`, the slice over the regular locus at `I`
of the regular locus at `J` of the restricted atlas `σ.restrictAtlas s` is homeomorphic to the
part `Y_J^s ∩ C_IJ` of the slice `C_IJ` of `𝒜` in the closed stratum `Y_J^s`. It is the
restriction of `restrictRegLocusHomeomorph J s`, so the identity on the points of `X_J`. -/
def restrictRegLocusSliceHomeomorph :
    (σ.restrictAtlas s).regLocusSlice h ≃ₜ σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h :=
  (σ.restrictRegLocusHomeomorph J s).subtype fun _ ↦ mem_regLocusSlice_restrictAtlas_iff

/-- `restrictRegLocusSliceHomeomorph` is compatible with the inclusions: followed by the
inclusion of `Y_J^s ∩ C_IJ` in `Y_J^s`, it is `restrictRegLocusHomeomorph J s` on the slice of
the restricted atlas. -/
@[simp]
theorem coe_restrictRegLocusSliceHomeomorph_apply (x : (σ.restrictAtlas s).regLocusSlice h) :
    (σ.restrictRegLocusSliceHomeomorph h s x : σ.regStratumIic J s) =
      σ.restrictRegLocusHomeomorph J s x :=
  (rfl)

/-- The inverse of `restrictRegLocusSliceHomeomorph`, followed by the inclusion of the slice of
the restricted atlas in its regular locus, is the inverse of `restrictRegLocusHomeomorph J s` on
`Y_J^s ∩ C_IJ`. -/
@[simp]
theorem coe_restrictRegLocusSliceHomeomorph_symm_apply
    (y : σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) :
    ((σ.restrictRegLocusSliceHomeomorph h s).symm y : (σ.restrictAtlas s).regLocus J) =
      (σ.restrictRegLocusHomeomorph J s).symm y :=
  (rfl)

/-- `restrictRegLocusSliceHomeomorph` is compatible with the inclusions, as a commutative square
in `TopCat`: the inclusion of the slice of the restricted atlas followed by
`restrictRegLocusHomeomorph J s` is `restrictRegLocusSliceHomeomorph` followed by the inclusion
of `Y_J^s ∩ C_IJ` in `Y_J^s`. -/
theorem ofHom_subtypeVal_comp_restrictRegLocusHomeomorph :
    ofHom (ContinuousMap.subtypeVal ((σ.restrictAtlas s).regLocusSlice h)) ≫
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusHomeomorph J s)).hom =
      (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s)).hom ≫
        ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)) := by
  ext x : 1
  exact (σ.coe_restrictRegLocusSliceHomeomorph_apply h s x).symm

/-- `restrictRegLocusSliceHomeomorph` is compatible with the footprint maps: the footprint map
`Y_J^s ∩ C_IJ → Y_I^s` after it is `restrictRegLocusHomeomorph I s` after the footprint map of
the restricted atlas. -/
theorem regLocusSliceInterFootprint_restrictRegLocusSliceHomeomorph
    (x : (σ.restrictAtlas s).regLocusSlice h) :
    𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)
        (σ.restrictRegLocusSliceHomeomorph h s x) =
      σ.restrictRegLocusHomeomorph I s ((σ.restrictAtlas s).regLocusSliceFootprint h x) := by
  ext
  simp only [coe_regLocusSliceInterFootprint_apply, coe_regLocusSliceFootprint_apply,
    coe_coe_restrictRegLocusHomeomorph_apply, coe_footprintMap_restrictAtlas]
  -- both sides apply `ψ_IJ` of `𝒜` to the same point of `X_J`, with different membership proofs
  congr 1

/-- `restrictRegLocusSliceHomeomorph` is compatible with the footprint maps, as a commutative
square in `TopCat`: the footprint map of the restricted atlas followed by
`restrictRegLocusHomeomorph I s` is `restrictRegLocusSliceHomeomorph` followed by the footprint
map `Y_J^s ∩ C_IJ → Y_I^s`. -/
theorem ofHom_regLocusSliceFootprint_comp_restrictRegLocusHomeomorph :
    ofHom ((σ.restrictAtlas s).regLocusSliceFootprint h) ≫
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusHomeomorph I s)).hom =
      (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s)).hom ≫
        ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)) := by
  ext x : 1
  exact (σ.regLocusSliceInterFootprint_restrictRegLocusSliceHomeomorph h s x).symm

end Slice

end Homeomorph

section KuranishiSdiff

variable (s : S)

/-- The normal coordinates agree: at a point `y` of the closed stratum of `t ≤ s` of the restricted
stratification, `s_(J ∖ I)` of the restricted atlas is `s_(J ∖ I)` of `𝒜` at the image of `y`
under `restrictRegStratumIicHomeomorph J s t`. -/
theorem kuranishiSdiff_restrictRegStratumIicHomeomorph (I J : Finset A) (t : Iic s)
    (y : (σ.restrictCellLikeStratification s).regStratumIic J t) :
    kuranishiSdiff 𝒜.kuranishi I J
        ((σ.restrictRegStratumIicHomeomorph J s t y : 𝒜.regLocus J) : T J) =
      kuranishiSdiff (σ.restrictAtlas s).kuranishi I J
        ((y : (σ.restrictAtlas s).regLocus J) : σ.stratum J ⁻¹' Iic s) := by
  rw [coe_coe_restrictRegStratumIicHomeomorph_apply, kuranishiSdiff_restrictAtlas]

end KuranishiSdiff

section StratumSlice

open Set.Notation

variable {I J : Finset A} (h : I ⊆ J) (s : S)

/-- **The slices of the closed strata of the restricted stratification.** For `I ⊆ J` and
`t ≤ s`, the part of the slice of the restricted atlas over its regular locus at `I` in the
closed stratum of `t` of the restricted stratification is homeomorphic to the part
`Y_J^t ↓∩ C_IJ` of the slice of `𝒜` in the closed stratum `Y_J^t` of `σ`: it is the restriction
of `restrictRegStratumIicHomeomorph J s t`, and the identity on the points of `X_J`. -/
def restrictRegStratumSliceHomeomorph (t : Iic s) :
    (σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
        (σ.restrictAtlas s).regLocusSlice h ≃ₜ
      σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h :=
  (σ.restrictRegStratumIicHomeomorph J s t).subtype fun _ ↦ mem_regLocusSlice_restrictAtlas_iff

/-- `restrictRegStratumSliceHomeomorph` is compatible with the inclusions of the slices in the
closed strata: followed by the inclusion of `Y_J^t ↓∩ C_IJ` in `Y_J^t`, it is
`restrictRegStratumIicHomeomorph J s t` after the inclusion of the slice of the restricted
stratification. -/
@[simp]
theorem coe_restrictRegStratumSliceHomeomorph_apply (t : Iic s)
    (y : (σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
      (σ.restrictAtlas s).regLocusSlice h) :
    (σ.restrictRegStratumSliceHomeomorph h s t y : σ.regStratumIic J t) =
      σ.restrictRegStratumIicHomeomorph J s t y :=
  (rfl)

/-- The inverse of `restrictRegStratumSliceHomeomorph`, followed by the inclusion of the slice of
the restricted stratification in its closed stratum, is the inverse of
`restrictRegStratumIicHomeomorph J s t` after the inclusion of `Y_J^t ↓∩ C_IJ` in `Y_J^t`. -/
@[simp]
theorem coe_restrictRegStratumSliceHomeomorph_symm_apply (t : Iic s)
    (z : σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h) :
    ((σ.restrictRegStratumSliceHomeomorph h s t).symm z :
        (σ.restrictCellLikeStratification s).regStratumIic J t) =
      (σ.restrictRegStratumIicHomeomorph J s t).symm z :=
  (rfl)

/-- `restrictRegStratumSliceHomeomorph` is compatible with the inclusions of the slices in the
closed strata, as an equation of continuous maps. -/
theorem subtypeVal_comp_restrictRegStratumSliceHomeomorph (t : Iic s) :
    (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)).comp
        (σ.restrictRegStratumSliceHomeomorph h s t).toContinuousMap =
      (σ.restrictRegStratumIicHomeomorph J s t).toContinuousMap.comp
        (ContinuousMap.subtypeVal ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
          (σ.restrictAtlas s).regLocusSlice h)) :=
  ContinuousMap.ext <| σ.coe_restrictRegStratumSliceHomeomorph_apply h s t

/-- `restrictRegStratumSliceHomeomorph` is compatible with the footprint maps: the footprint map
`Y_J^t ↓∩ C_IJ → Y_I^t` of `σ` after it is `restrictRegStratumIicHomeomorph I s t` after the
footprint map of the slice of the restricted stratification. -/
theorem regLocusSliceInterFootprint_restrictRegStratumSliceHomeomorph (t : Iic s)
    (y : (σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
      (σ.restrictAtlas s).regLocusSlice h) :
    𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)
        (σ.restrictRegStratumSliceHomeomorph h s t y) =
      σ.restrictRegStratumIicHomeomorph I s t
        ((σ.restrictAtlas s).regLocusSliceInterFootprint h
          ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff h t)
          y) := by
  refine Subtype.ext <| Subtype.ext ?_
  simp only [coe_coe_regLocusSliceInterFootprint_apply,
    coe_coe_restrictRegStratumIicHomeomorph_apply, coe_footprintMap_restrictAtlas,
    coe_restrictRegStratumSliceHomeomorph_apply]

/-- `restrictRegStratumSliceHomeomorph` is compatible with the footprint maps, as an equation of
continuous maps. -/
theorem regLocusSliceInterFootprint_comp_restrictRegStratumSliceHomeomorph (t : Iic s) :
    (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)).comp
        (σ.restrictRegStratumSliceHomeomorph h s t).toContinuousMap =
      (σ.restrictRegStratumIicHomeomorph I s t).toContinuousMap.comp
        ((σ.restrictAtlas s).regLocusSliceInterFootprint h
          ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff h
            t)) :=
  ContinuousMap.ext <| σ.regLocusSliceInterFootprint_restrictRegStratumSliceHomeomorph h s t

variable {s} in
/-- The inclusion `Y_J^t ↓∩ C_IJ → Y_J^s ↓∩ C_IJ` of the slices of two closed strata, for
`t ≤ s`: `ContinuousMap.restrictPreimage` of the inclusion `Y_J^t → Y_J^s` to `Y_J^s ↓∩ C_IJ`.
Its source is written `Y_J^t ↓∩ C_IJ`, the source of the footprint map and of the inclusion into
`Y_J^t`, and not as the preimage that `ContinuousMap.restrictPreimage` gives it, which agrees
with it only once definitions are unfolded; so morphisms of sheaves pulled back along this map
can be composed and rewritten together with those over `Y_J^t ↓∩ C_IJ`. -/
abbrev regStratumIicSliceInclusionOfLE {t : S} (hts : t ≤ s) :
    C(σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h, σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) :=
  ContinuousMap.restrictPreimage
    (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic (σ := σ) (I := J) hts))
    (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)

variable {s} in
omit [Finite S] in
/-- `regStratumIicSliceInclusionOfLE` keeps the underlying point of the regular locus. -/
@[simp]
theorem coe_coe_regStratumIicSliceInclusionOfLE_apply {t : S} (hts : t ≤ s)
    (x : σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h) :
    ((σ.regStratumIicSliceInclusionOfLE h hts x : σ.regStratumIic J s) : 𝒜.regLocus J) = x :=
  (rfl)

/-- `restrictRegStratumSliceHomeomorph` is compatible with `restrictRegLocusSliceHomeomorph`, as
a commutative square in `TopCat`: for `t ≤ s`, the inclusion of the slice of the closed stratum
of `t` of the restricted stratification in the slice of the restricted atlas, followed by
`restrictRegLocusSliceHomeomorph h s`, is `restrictRegStratumSliceHomeomorph h s t` followed by
the inclusion `Y_J^t ↓∩ C_IJ ⊆ Y_J^s ↓∩ C_IJ`. -/
theorem ofHom_regStratumIicSliceInclusion_comp_restrictRegLocusSliceHomeomorph (t : Iic s) :
    TopCat.ofHom ((σ.restrictCellLikeStratification s).regStratumIicSliceInclusion h t) ≫
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.restrictRegLocusSliceHomeomorph h s)).hom =
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.restrictRegStratumSliceHomeomorph h s t)).hom ≫
        TopCat.ofHom (σ.regStratumIicSliceInclusionOfLE h t.property) := by
  ext y : 1
  exact Subtype.ext ((σ.coe_restrictRegLocusSliceHomeomorph_apply h s _).trans
    (σ.inclusion_restrictRegStratumIicHomeomorph J s t y).symm)

/-- `restrictRegStratumSliceHomeomorph` is compatible with `restrictRegStratumIicHomeomorph`, as a
commutative square in `TopCat`: the inclusion of the slice of the closed stratum of `t` of the
restricted stratification in that closed stratum, followed by
`restrictRegStratumIicHomeomorph J s t`, is `restrictRegStratumSliceHomeomorph h s t` followed by
the inclusion of `Y_J^t ↓∩ C_IJ` in `Y_J^t`. -/
theorem ofHom_subtypeVal_comp_restrictRegStratumIicHomeomorph (t : Iic s) :
    TopCat.ofHom (ContinuousMap.subtypeVal
        ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
          (σ.restrictAtlas s).regLocusSlice h)) ≫
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.restrictRegStratumIicHomeomorph J s t)).hom =
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.restrictRegStratumSliceHomeomorph h s t)).hom ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)) := by
  ext x : 1
  exact DFunLike.congr_fun (σ.subtypeVal_comp_restrictRegStratumSliceHomeomorph h s t).symm x

variable {s} in
omit [Finite S] in
/-- `regStratumIicSliceInclusionOfLE` commutes with the inclusions of the slices in the closed
strata, as a commutative square in `TopCat`: for `t ≤ s`, the inclusion
`Y_J^t ↓∩ C_IJ ⊆ Y_J^s ↓∩ C_IJ` followed by the inclusion in `Y_J^s` is the inclusion in `Y_J^t`
followed by the inclusion `Y_J^t ⊆ Y_J^s`. -/
theorem ofHom_regStratumIicSliceInclusionOfLE_comp_subtypeVal {t : S} (hts : t ≤ s) :
    TopCat.ofHom (σ.regStratumIicSliceInclusionOfLE h hts) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)) =
      TopCat.ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)) ≫
        TopCat.ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := J) hts)) :=
  rfl

variable {s} in
omit [Finite S] in
/-- `regStratumIicSliceInclusionOfLE` commutes with the inclusions of the slices in the slice
`C_IJ`: for `t ≤ s`, the inclusion `Y_J^t ↓∩ C_IJ ⊆ Y_J^s ↓∩ C_IJ` followed by the inclusion of
`Y_J^s ↓∩ C_IJ` in `C_IJ` is the inclusion of `Y_J^t ↓∩ C_IJ` in `C_IJ`. -/
theorem ofHom_regStratumIicSliceInclusionOfLE_comp_regStratumIicSliceInclusion {t : S}
    (hts : t ≤ s) :
    TopCat.ofHom (σ.regStratumIicSliceInclusionOfLE h hts) ≫
        TopCat.ofHom (σ.regStratumIicSliceInclusion h s) =
      TopCat.ofHom (σ.regStratumIicSliceInclusion h t) :=
  rfl

omit [Finite S] in
/-- The footprint maps of `σ` at `t ≤ s` and at `s` commute with the inclusions of the closed
strata, as a commutative square in `TopCat`: the footprint map `Y_J^t ↓∩ C_IJ → Y_I^t` followed
by the inclusion `Y_I^t ⊆ Y_I^s` is the inclusion `Y_J^t ↓∩ C_IJ ⊆ Y_J^s ↓∩ C_IJ` followed by
the footprint map `Y_J^s ↓∩ C_IJ → Y_I^s`. -/
theorem ofHom_regLocusSliceInterFootprint_comp_ofHom_inclusion (t : Iic s) :
    TopCat.ofHom (𝒜.regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)) ≫
        TopCat.ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)) =
      TopCat.ofHom (σ.regStratumIicSliceInclusionOfLE h t.property) ≫
        TopCat.ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)) := by
  ext x : 1
  apply Subtype.ext
  exact (𝒜.coe_regLocusSliceInterFootprint_apply h
    (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t) x).trans
    (𝒜.coe_regLocusSliceInterFootprint_apply h
      (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)
      (σ.regStratumIicSliceInclusionOfLE h t.property x)).symm

end StratumSlice

section OrientationSheaf

variable (k : Type u) [Ring k] (I : Finset A) (s : S)

/-- **The orientation sheaf of the regular locus of the restricted atlas.** The pushforward along
`restrictRegLocusHomeomorph I s` of the orientation sheaf of the regular locus at `I` of
`σ.restrictAtlas s`, for its charts `regLocusChartedSpace`, is isomorphic to the orientation
sheaf of the manifold with boundary `Y_I^s` (`isManifoldBoundaryPair_regStratumIic`). It is the
transport `TauCeti.IsManifoldBoundaryPair.orientationSheafPushforwardIsoOfHomeomorph` along the
homeomorphism. -/
def restrictRegLocusOrientationSheafIso :
    letI := (σ.restrictAtlas s).regLocusChartedSpace I
    (TopCat.Sheaf.pushforward (ModuleCat.{u} k)
        (TopCat.isoOfHomeo (X := TopCat.of ((σ.restrictAtlas s).regLocus I))
          (Y := TopCat.of (σ.regStratumIic I s)) (σ.restrictRegLocusHomeomorph I s)).hom).obj
        (orientationSheaf k ((σ.restrictAtlas s).regLocus I)
          (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))) ≅
      (σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k :=
  letI := (σ.restrictAtlas s).regLocusChartedSpace I
  (σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheafPushforwardIsoOfHomeomorph k
    (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))
    (by rw [Module.finrank_ulift_euclideanSpace_fin, regLocusDim_def])
    (σ.restrictRegLocusHomeomorph I s)

theorem restrictRegLocusOrientationSheafIso_def :
    σ.restrictRegLocusOrientationSheafIso k I s =
      letI := (σ.restrictAtlas s).regLocusChartedSpace I
      (σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheafPushforwardIsoOfHomeomorph k
        (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))
        (by rw [Module.finrank_ulift_euclideanSpace_fin, regLocusDim_def])
        (σ.restrictRegLocusHomeomorph I s) :=
  (rfl)

variable (t : Iic s)

/-- **The orientation sheaves of the closed strata of the restricted stratification.** For
`t ≤ s`, the pushforward along `restrictRegStratumIicHomeomorph I s t` of the orientation sheaf
of the closed stratum of `t` of the restricted stratification is isomorphic to the orientation
sheaf of the closed stratum `Y_I^t` of `σ`. Both are manifolds with boundary of the same
dimension, so it is the transport
`TauCeti.IsManifoldBoundaryPair.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair`
along the homeomorphism. -/
def restrictRegStratumIicOrientationSheafIso :
    (TopCat.Sheaf.pushforward (ModuleCat.{u} k)
        (TopCat.isoOfHomeo
          (X := TopCat.of ((σ.restrictCellLikeStratification s).regStratumIic I t))
          (Y := TopCat.of (σ.regStratumIic I t)) (σ.restrictRegStratumIicHomeomorph I s t)).hom).obj
        (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
          t).orientationSheaf k) ≅
      (σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k :=
  (σ.isManifoldBoundaryPair_regStratumIic I
    t).orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
    ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I t)
    (σ.restrictRegStratumIicHomeomorph I s t)

theorem restrictRegStratumIicOrientationSheafIso_def :
    σ.restrictRegStratumIicOrientationSheafIso k I s t =
      (σ.isManifoldBoundaryPair_regStratumIic I
        t).orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
        ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I t)
        (σ.restrictRegStratumIicHomeomorph I s t) :=
  (rfl)

end OrientationSheaf

section BoundaryMap

open _root_.TopCat

variable (k : Type u) [Ring k] (I : Finset A) (s : S)

/-- **The boundary maps of the restricted stratification.** For `t < t'` in `Iic s` with
`dim t' = dim t + 1`, write `φ_t`, `φ_t'` for the homeomorphisms
`restrictRegStratumIicHomeomorph I s t`, `restrictRegStratumIicHomeomorph I s t'` of the closed
strata `Y'_t`, `Y'_t'` of the restricted stratification with `Y_I^t`, `Y_I^t'`, and `i'`, `i` for
the inclusions `Y'_t → Y'_t'` and `Y_I^t → Y_I^t'`.

Then the pushforward along `φ_t` of the boundary map `regStratumBoundaryMap` of the restricted
stratification, followed by `restrictRegStratumIicOrientationSheafIso k I s t`, is the inverse
base change isomorphism `(φ_t)_* i'^* ≅ i^* (φ_t')_*` of the square of the inclusions
(`ofHom_inclusion_comp_restrictRegStratumIicHomeomorph`), followed by `i^*` of
`restrictRegStratumIicOrientationSheafIso k I s t'` and by the boundary map
`σ.regStratumBoundaryMap I k` of `σ`. -/
theorem pushforward_map_regStratumBoundaryMap_restrictCellLikeStratification
    {t t' : Iic s} (htt' : t < t') (hdim : dim t' = dim t + 1) :
    (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
        (σ.restrictRegStratumIicHomeomorph I s t)).hom).map
        ((σ.restrictCellLikeStratification s).regStratumBoundaryMap I k htt' hdim) ≫
      (σ.restrictRegStratumIicOrientationSheafIso k I s t).hom =
    (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t'))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t))
        (f' := ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)))
        (f := ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic (σ := σ)
          (I := I) (Subtype.coe_le_coe.2 htt'.le))))
        (σ.ofHom_inclusion_comp_restrictRegStratumIicHomeomorph I s htt'.le)).inv.app
        (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
          t').orientationSheaf k) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := I)
            (Subtype.coe_le_coe.2 htt'.le))))).map
        (σ.restrictRegStratumIicOrientationSheafIso k I s t').hom ≫
      σ.regStratumBoundaryMap I k (Subtype.coe_lt_coe.2 htt') hdim := by
  -- compare the stalks at the points `φ_t y'` with `y'` outside the boundary of `Y'_t`
  refine (σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf_hom_ext k fun y hy ↦ ?_
  obtain ⟨y', rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t)).hom).2 y
  have hBC := Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app (ModuleCat.{u} k)
    (i := (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t')).hom)
    (i' := (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t)).hom)
    (f' := ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)))
    (f := ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic (σ := σ)
          (I := I) (Subtype.coe_le_coe.2 htt'.le))))
    (σ.ofHom_inclusion_comp_restrictRegStratumIicHomeomorph I s htt'.le)
    (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
          t').orientationSheaf k) y'
  have hL : (Presheaf.stalkFunctor (ModuleCat.{u} k)
      ((isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t)).hom y')).map
        ((Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
          (σ.restrictRegStratumIicHomeomorph I s t)).hom).map
          ((σ.restrictCellLikeStratification s).regStratumBoundaryMap I k htt' hdim) ≫
        (σ.restrictRegStratumIicOrientationSheafIso k I s t).hom).hom =
      Presheaf.stalkPushforward (ModuleCat.{u} k)
          (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t)).hom _ y' ≫
        (Presheaf.stalkFunctor (ModuleCat.{u} k) y').map
          ((σ.restrictCellLikeStratification s).regStratumBoundaryMap I k htt' hdim).hom ≫
        ((σ.isManifoldBoundaryPair_regStratumIic I
          t).orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair k
          ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I t)
          (σ.restrictRegStratumIicHomeomorph I s t) y').hom := by
    rw [IsManifoldBoundaryPair.orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_def]
    exact Sheaf.stalkFunctor_map_pushforward_map_comp_iso_hom
      (f := (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t)).hom)
      (σ.restrictRegStratumIicHomeomorph I s t).isInducing
      (σ.restrictRegStratumIicOrientationSheafIso k I s t)
      ((σ.restrictCellLikeStratification s).regStratumBoundaryMap I k htt' hdim) y'
  have hy' : ((y' : (σ.restrictAtlas s).regLocus I)) ∉
      (σ.restrictCellLikeStratification s).regStratumIio I t :=
    fun h ↦ hy (mem_regStratumIio_restrictCellLikeStratification_iff.1 h)
  let := (σ.isManifoldBoundaryPair_regStratumIic I t').boundary.chartedSpace
  let := ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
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
    ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I t)
    (regStratumIic_subset_regStratumIio htt')
    (isOpen_regStratumIic_diff_regStratumIio htt' hdim)
    (by rw [finrank_ulift, finrank_euclideanSpace_fin]; congr 1; omega)
    (σ.restrictRegStratumIioHomeomorph I s t') (σ.restrictRegStratumIicHomeomorph I s t)
    (fun _ ↦ rfl) y' hy'
  -- the left side is the stalk map of the boundary map of the restricted stratification at `y'`;
  -- cancel the stalk map of the base change isomorphism
  rw [hL]
  refine (cancel_epi ((Presheaf.stalkFunctor (ModuleCat.{u} k) _).map
    ((Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t'))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t))
        (f' := ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)))
        (f := ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic (σ := σ)
          (I := I) (Subtype.coe_le_coe.2 htt'.le))))
        (σ.ofHom_inclusion_comp_restrictRegStratumIicHomeomorph I s htt'.le)).hom.app
        (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
          t').orientationSheaf k)).hom)).1 ?_
  have hX : ∀ G, (Presheaf.stalkFunctor (ModuleCat.{u} k)
      ((isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t)).hom y')).map
      ((Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t'))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t))
        (σ.ofHom_inclusion_comp_restrictRegStratumIicHomeomorph I s htt'.le)).hom.app G).hom ≫
      (Presheaf.stalkFunctor (ModuleCat.{u} k)
      ((isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t)).hom y')).map
      ((Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t'))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t))
        (σ.ofHom_inclusion_comp_restrictRegStratumIicHomeomorph I s htt'.le)).inv.app G).hom =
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
  -- move `restrictRegStratumIicOrientationSheafIso` at `t'` past the inverse image, and read both
  -- boundary maps on stalks
  have hN := Sheaf.stalkPullbackIso_hom_naturality (A := ModuleCat.{u} k)
    (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic (σ := σ)
      (I := I) (Subtype.coe_le_coe.2 htt'.le))))
    (σ.restrictRegStratumIicOrientationSheafIso k I s t').hom
    ((isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t)).hom y')
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans ((eq_whisker hN _).trans
    (Category.assoc _ _ _)))
  refine Eq.trans ?_ (whisker_eq _ (stalkPullbackIso_hom_comp_stalkFunctor_map_regStratumBoundaryMap
    I k (Subtype.coe_lt_coe.2 htt') hdim _).symm)
  refine Eq.trans (whisker_eq _ ((Category.assoc _ _ _).symm.trans (eq_whisker
    (stalkPullbackIso_hom_comp_stalkFunctor_map_regStratumBoundaryMap I k htt' hdim y') _))) ?_
  simp only [Category.assoc]
  -- the naturality of `orientationSheafRestrictMap` along `restrictRegStratumIioHomeomorph` and
  -- `φ_t`, and of `orientationSheafBoundaryIso` along `φ_t'`, after comparing the two transports
  -- of the orientation sheaf of the boundary of `Y'_t'`
  refine Eq.trans (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _ hR))))) ?_
  have hB := (σ.isManifoldBoundaryPair_regStratumIic I t').boundary
  refine Eq.trans (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    (hB.orientationSheaf_def_comp_orientationSheafStalkIsoOfFinrankEqOfHomeomorph_assoc k
      ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I t').boundary
      (σ.restrictRegStratumIioHomeomorph I s t')
      (inclusion (regStratumIic_subset_regStratumIio htt') y') _))))) ?_
  refine Eq.trans (whisker_eq _ (whisker_eq _
    (IsManifoldBoundaryPair.stalkFunctor_map_orientationSheafBoundaryIso_hom_naturality_assoc k
      ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I t')
      (σ.isManifoldBoundaryPair_regStratumIic I t')
      (σ.restrictRegStratumIicHomeomorph I s t') (σ.restrictRegStratumIioHomeomorph I s t')
      (fun _ ↦ rfl) (inclusion (regStratumIic_subset_regStratumIio htt') y') _))) ?_
  -- what is left are identifications of stalks at points equal by definition, which are identities
  -- up to unfolding (hence `erw`), and the stalk isomorphism of the transport along `φ_t'`
  refine Eq.trans (eq_whisker (eq_whisker
    (TopCat.Presheaf.eqToHom_congrArg_stalk _ (show _ = _ from rfl)).symm _) _) ?_
  repeat erw [eqToHom_refl]
  repeat erw [Category.id_comp]
  have hS := Sheaf.stalkFunctor_map_pushforward_map_comp_iso_hom
    (f := (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t')).hom)
    (TopCat.isInducing_of_isIso _)
    (σ.restrictRegStratumIicOrientationSheafIso k I s t') (𝟙 _)
    (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)) y')
  erw [ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id, Category.id_comp] at hS
  refine (Category.assoc _ _ _).symm.trans (eq_whisker ?_ _)
  erw [CategoryTheory.Functor.map_id, Category.id_comp,
    restrictRegStratumIicOrientationSheafIso_def,
    ← IsManifoldBoundaryPair.orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_def] at hS
  exact hS.symm

end BoundaryMap

section SliceNormalOrientation

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  (k : Type u) [CommRing k]

open _root_.TopCat Set.Notation TensorProduct

/-- **The slice comparison of the restricted atlas.** For `I ⊆ J`, write `φ_I`, `φ_J` for the
homeomorphisms `restrictRegLocusHomeomorph` of the regular loci of `σ.restrictAtlas s` with the
closed strata `Y_I^s`, `Y_J^s`, and `φ_C = restrictRegLocusSliceHomeomorph h s` for that of its
slice `C'` with `C = Y_J^s ↓∩ C_IJ`; let `i'`, `i` be the inclusions of `C'` and `C`, `ψ'`, `ψ`
their footprint maps, and `Λ = k ⊗ o(E_(J∖I))`.

Then the pushforward along `φ_C` of the slice comparison
`(σ.restrictAtlas s).regLocusSliceNormalOrientationIso k h`, followed by the inverse base change
isomorphism `(φ_C)_* ψ'^* ≅ ψ^* (φ_I)_*` of the square of the footprint maps and by `ψ^*` of
`restrictRegLocusOrientationSheafIso k I s`, is the move of the twist `Hom(Λ, -)` past
`(φ_C)_*`, then the twist of the inverse base change isomorphism `(φ_C)_* i'^* ≅ i^* (φ_J)_*` of
the square of the inclusions followed by `i^*` of `restrictRegLocusOrientationSheafIso k J s`,
then the slice comparison `regStratumSliceNormalOrientationIso k h s` of `σ`. -/
theorem pushforward_map_regLocusSliceNormalOrientationIso_restrictAtlas_hom
    {I J : Finset A} (h : I ⊆ J) (s : S) :
    letI := (σ.restrictAtlas s).regLocusChartedSpace J
    letI := (σ.restrictAtlas s).regLocusChartedSpace I
    (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
        (σ.restrictRegLocusSliceHomeomorph h s)).hom).map
        ((σ.restrictAtlas s).regLocusSliceNormalOrientationIso k h).hom ≫
      (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusHomeomorph I s))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s))
        (f' := ofHom ((σ.restrictAtlas s).regLocusSliceFootprint h))
        (f := ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))
        (σ.ofHom_regLocusSliceFootprint_comp_restrictRegLocusHomeomorph h s)).inv.app
        (orientationSheaf k ((σ.restrictAtlas s).regLocus I)
          (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
        (σ.restrictRegLocusOrientationSheafIso k I s).hom =
    (Sheaf.pushforwardSheafComposeIso
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s)).hom
        ((σ.restrictAtlas s).regLocusSliceOrientationSheaf k h)).inv ≫
      (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
          (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusHomeomorph J s))
          (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s))
          (f' := ofHom (ContinuousMap.subtypeVal ((σ.restrictAtlas s).regLocusSlice h)))
          (f := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))
          (σ.ofHom_subtypeVal_comp_restrictRegLocusHomeomorph h s)).inv.app
            (orientationSheaf k ((σ.restrictAtlas s).regLocus J)
              (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim J))) ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
            (σ.restrictRegLocusOrientationSheafIso k J s).hom) ≫
      (σ.regStratumSliceNormalOrientationIso k h s).hom := by
  let := (σ.restrictAtlas s).regLocusChartedSpace J
  let := (σ.restrictAtlas s).regLocusChartedSpace I
  let := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
  let := ((σ.restrictAtlas s).isNormalCoordinate_regLocusSlice h).chartedSpace
  let := (σ.isNormalCoordinate_regStratumSlice h s).chartedSpace
  have hE : ∀ K : Finset A,
      Module.finrank ℝ (ULift.{u} (EuclideanSpace ℝ (Fin ((σ.restrictAtlas s).regLocusDim K)))) =
        Module.finrank ℝ (ULift.{u} (EuclideanSpace ℝ
          (Fin (dim s + ∑ α ∈ K, (Module.finrank ℝ (E α) : ℤ)).toNat))) := fun K ↦ by
    rw [Module.finrank_ulift_euclideanSpace_fin, Module.finrank_ulift_euclideanSpace_fin,
      regLocusDim_def]
  -- the naturality of the slice comparisons along `φ_J`, `φ_C` and `φ_I`
  open IsNormalCoordinate in
  have key :=
    pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_inv
      k (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))
      (σ.isNormalCoordinate_regStratumSlice h s)
      ((σ.restrictAtlas s).isNormalCoordinate_regLocusSlice h) (hE J) (hE I)
      (σ.restrictRegLocusHomeomorph J s) (σ.restrictRegLocusSliceHomeomorph h s)
      (σ.restrictRegLocusHomeomorph I s) (σ.coe_restrictRegLocusSliceHomeomorph_apply h s)
      (σ.kuranishiSdiff_comp_restrictRegLocusHomeomorph s I J).symm
      (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s))
      ((σ.restrictAtlas s).regLocusSliceFootprint h)
      (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s))
      ((σ.restrictAtlas s).isLocalHomeomorph_regLocusSliceFootprint h)
      (fun x ↦ σ.regLocusSliceInterFootprint_restrictRegLocusSliceHomeomorph h s x)
  simp only [Functor.map_comp, Category.assoc] at key
  rw [regLocusSliceNormalOrientationIso_hom, regStratumSliceNormalOrientationIso_hom,
    restrictRegLocusOrientationSheafIso_def, restrictRegLocusOrientationSheafIso_def]
  simp only [IsManifoldBoundaryPair.orientationSheafPushforwardIsoOfHomeomorph_def, Iso.trans_hom,
    Functor.map_comp, Category.assoc]
  rw [reassoc_of% key]
  -- what is left is the readings of the orientation sheaves of `Y_J^s` and `Y_I^s` in their charts
  simp only [eqToIso.hom, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- **The slice comparison of the closed strata of the restricted stratification.** For
`I ⊆ J` and `t ≤ s`, write `φ_I`, `φ_J` for the homeomorphisms
`restrictRegStratumIicHomeomorph I s t`, `restrictRegStratumIicHomeomorph J s t` of the closed
strata `Y'_I`, `Y'_J` of `t` of the restricted stratification with `Y_I^t`, `Y_J^t`, and
`φ_C = restrictRegStratumSliceHomeomorph h s t` for that of the slice `C' = Y'_J ↓∩ C'_IJ` of the
restricted atlas with `C = Y_J^t ↓∩ C_IJ`; let `i'`, `i` be the inclusions of `C'` and `C` in
`Y'_J` and `Y_J^t`, `ψ'`, `ψ` their footprint maps to `Y'_I` and `Y_I^t`, and
`Λ = k ⊗ o(E_(J∖I))`.

Then the pushforward along `φ_C` of the slice comparison
`(σ.restrictCellLikeStratification s).regStratumSliceNormalOrientationIso k h t`, followed by the
inverse base change isomorphism `(φ_C)_* ψ'^* ≅ ψ^* (φ_I)_*` of the square of the footprint maps
and by `ψ^*` of `restrictRegStratumIicOrientationSheafIso k I s t`, is the move of the twist
`Hom(Λ, -)` past `(φ_C)_*`, then the twist of the inverse base change isomorphism
`(φ_C)_* i'^* ≅ i^* (φ_J)_*` of the square of the inclusions followed by `i^*` of
`restrictRegStratumIicOrientationSheafIso k J s t`, then the slice comparison
`σ.regStratumSliceNormalOrientationIso k h t`. -/
theorem pushforward_map_regStratumSliceNormalOrientationIso_restrictCellLikeStratification_hom
    {I J : Finset A} (h : I ⊆ J) (s : S) (t : Iic s) :
    (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
        (σ.restrictRegStratumSliceHomeomorph h s t)).hom).map
        ((σ.restrictCellLikeStratification s).regStratumSliceNormalOrientationIso k h t).hom ≫
      (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
        (f' := ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint h
          ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff h
            t)))
        (f := ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))
        (congrArg ofHom
          (σ.regLocusSliceInterFootprint_comp_restrictRegStratumSliceHomeomorph h s
            t).symm)).inv.app
        (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
          t).orientationSheaf k) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).map
        (σ.restrictRegStratumIicOrientationSheafIso k I s t).hom =
    (Sheaf.pushforwardSheafComposeIso
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)).hom
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal
            ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
              (σ.restrictAtlas s).regLocusSlice h)))).obj
          (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic J
            t).orientationSheaf k))).inv ≫
      (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
          (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph J s t))
          (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
          (f' := ofHom (ContinuousMap.subtypeVal
            ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
              (σ.restrictAtlas s).regLocusSlice h)))
          (f := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))
          (congrArg ofHom
            (σ.subtypeVal_comp_restrictRegStratumSliceHomeomorph h s t).symm)).inv.app
            (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic J
              t).orientationSheaf k) ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).map
            (σ.restrictRegStratumIicOrientationSheafIso k J s t).hom) ≫
      (σ.regStratumSliceNormalOrientationIso k h t).hom := by
  let := ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic J
    t).chartedSpace
  let := ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
    t).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
  let := ((σ.restrictCellLikeStratification s).isNormalCoordinate_regStratumSlice h t).chartedSpace
  let := (σ.isNormalCoordinate_regStratumSlice h t).chartedSpace
  -- the naturality of the slice comparisons along `φ_J`, `φ_C` and `φ_I`
  open IsNormalCoordinate in
  have key :=
    pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_inv
      k (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (σ.isNormalCoordinate_regStratumSlice h t)
      ((σ.restrictCellLikeStratification s).isNormalCoordinate_regStratumSlice h t) rfl rfl
      (σ.restrictRegStratumIicHomeomorph J s t) (σ.restrictRegStratumSliceHomeomorph h s t)
      (σ.restrictRegStratumIicHomeomorph I s t)
      (σ.coe_restrictRegStratumSliceHomeomorph_apply h s t)
      (by ext y : 1; exact (σ.kuranishiSdiff_restrictRegStratumIicHomeomorph s I J t y).symm)
      (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t))
      ((σ.restrictAtlas s).regLocusSliceInterFootprint h
        ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff h t))
      (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t))
      ((σ.restrictAtlas s).isLocalHomeomorph_regLocusSliceInterFootprint h
        ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff h t))
      (fun y ↦ σ.regLocusSliceInterFootprint_restrictRegStratumSliceHomeomorph h s t y)
  simp only [Functor.map_comp, Category.assoc] at key
  rw [regStratumSliceNormalOrientationIso_hom, regStratumSliceNormalOrientationIso_hom,
    restrictRegStratumIicOrientationSheafIso_def, restrictRegStratumIicOrientationSheafIso_def]
  -- unfold the transports of the closed strata into transports across models; the lemma's name
  -- is too long to be indented
  simp only [
    IsManifoldBoundaryPair.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_def,
    ←
orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_eq_orientationSheafPushforwardIsoOfHomeomorph
      _ _ _ rfl,
    Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.map_comp, Category.assoc]
  -- move the reading of the orientation sheaf of the restricted `Y_I^t` in its charts past the
  -- base change isomorphism of the footprint square
  have hnat := (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t))
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
    (f' := ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint h
      ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff h t)))
    (f := ofHom (𝒜.regLocusSliceInterFootprint h
      (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))
    (congrArg ofHom
      (σ.regLocusSliceInterFootprint_comp_restrictRegStratumSliceHomeomorph h s
        t).symm)).inv.naturality
    (eqToHom (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
      t).orientationSheaf_def k))
  simp only [Functor.comp_map] at hnat
  rw [reassoc_of% hnat.symm]
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% key]
  -- what is left is the reading of the orientation sheaf of the restricted `Y_J^t` in its charts,
  -- moved past the twist and the base change isomorphism of the square of the inclusions
  have hJ := (Sheaf.pushforwardSheafComposeIso_inv_naturality
    (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)).hom
    ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
      ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
        (σ.restrictAtlas s).regLocusSlice h)))).map
      (eqToHom (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic J
        t).orientationSheaf_def k)))).symm
  have hnatJ := (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph J s t))
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
    (f' := ofHom (ContinuousMap.subtypeVal
      ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
        (σ.restrictAtlas s).regLocusSlice h)))
    (f := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))
    (congrArg ofHom
      (σ.subtypeVal_comp_restrictRegStratumSliceHomeomorph h s t).symm)).inv.naturality
    (eqToHom (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic J
      t).orientationSheaf_def k))
  simp only [Functor.comp_map] at hnatJ
  rw [reassoc_of% hJ]
  rw [← Functor.map_comp_assoc (sheafCompose _ _), hnatJ]
  simp only [Functor.map_comp, Category.assoc]

/-- **The slice comparison of the restricted atlas on a closed stratum.** For `I ⊆ J` and
`t ≤ s`, write `φ_t = restrictRegStratumSliceHomeomorph h s t` and
`φ_s = restrictRegLocusSliceHomeomorph h s`, `ι'` for the inclusion of the slice
`Y'_J^t ↓∩ C'` of the closed stratum of `t` of the restricted stratification in the slice `C'` of
the restricted atlas, `ι` for the inclusion `Y_J^t ↓∩ C_IJ ⊆ Y_J^s ↓∩ C_IJ`, and `ψ'`, `ψ`, `i`,
`φ_I`, `φ_J`, `Λ` as in `pushforward_map_regLocusSliceNormalOrientationIso_restrictAtlas_hom`.

Then the pushforward along `φ_t` of the pullback along `ι'` of the slice comparison
`(σ.restrictAtlas s).regLocusSliceNormalOrientationIso k h`, followed by the inverse base change
isomorphism `(φ_t)_* ι'^* ≅ ι^* (φ_s)_*` of the square of the inclusions
(`ofHom_regStratumIicSliceInclusion_comp_restrictRegLocusSliceHomeomorph`) and by `ι^*` of the
inverse base change isomorphism of the footprint maps and of `ψ^*` of
`restrictRegLocusOrientationSheafIso k I s`, is the inverse base change isomorphism of the square
of the inclusions, followed by `ι^*` of: the move of the twist `Hom(Λ, -)` past `(φ_s)_*`, the
twist of the inverse base change isomorphism of the square of `i` followed by `i^*` of
`restrictRegLocusOrientationSheafIso k J s`, and the slice comparison
`σ.regStratumSliceNormalOrientationIso k h s`. -/
theorem pushforward_map_pullback_map_regLocusSliceNormalOrientationIso_restrictAtlas_hom
    {I J : Finset A} (h : I ⊆ J) (s : S) (t : Iic s) :
    letI := (σ.restrictAtlas s).regLocusChartedSpace J
    letI := (σ.restrictAtlas s).regLocusChartedSpace I
    (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
        (σ.restrictRegStratumSliceHomeomorph h s t)).hom).map
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom
            ((σ.restrictCellLikeStratification s).regStratumIicSliceInclusion h t))).map
          ((σ.restrictAtlas s).regLocusSliceNormalOrientationIso k h).hom) ≫
      (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
        (σ.ofHom_regStratumIicSliceInclusion_comp_restrictRegLocusSliceHomeomorph
          h s t)).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (σ.regStratumIicSliceInclusionOfLE h t.property))).map
        ((Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
          (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusHomeomorph I s))
          (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s))
          (f' := ofHom ((σ.restrictAtlas s).regLocusSliceFootprint h))
          (f := ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))
          (σ.ofHom_regLocusSliceFootprint_comp_restrictRegLocusHomeomorph h s)).inv.app
          (orientationSheaf k ((σ.restrictAtlas s).regLocus I)
            (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))) ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
          (σ.restrictRegLocusOrientationSheafIso k I s).hom) =
    (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
        (σ.ofHom_regStratumIicSliceInclusion_comp_restrictRegLocusSliceHomeomorph
          h s t)).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (σ.regStratumIicSliceInclusionOfLE h t.property))).map
        ((Sheaf.pushforwardSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
          (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s)).hom
          ((σ.restrictAtlas s).regLocusSliceOrientationSheaf k h)).inv ≫
        (sheafCompose _
            (ihom (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
            (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusHomeomorph J s))
            (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s))
            (f' := ofHom (ContinuousMap.subtypeVal ((σ.restrictAtlas s).regLocusSlice h)))
            (f := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))
            (σ.ofHom_subtypeVal_comp_restrictRegLocusHomeomorph h s)).inv.app
              (orientationSheaf k ((σ.restrictAtlas s).regLocus J)
                (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim J))) ≫
            (Sheaf.pullback (ModuleCat.{u} k)
              (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
              (σ.restrictRegLocusOrientationSheafIso k J s).hom) ≫
        (σ.regStratumSliceNormalOrientationIso k h s).hom) := by
  let := (σ.restrictAtlas s).regLocusChartedSpace J
  let := (σ.restrictAtlas s).regLocusChartedSpace I
  -- move the pullback along `ι'` past the base change isomorphism of the square of the inclusions
  have hn := (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s))
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
    (σ.ofHom_regStratumIicSliceInclusion_comp_restrictRegLocusSliceHomeomorph h s t)).inv.naturality
    ((σ.restrictAtlas s).regLocusSliceNormalOrientationIso k h).hom
  simp only [Functor.comp_map] at hn
  -- and apply the comparison on the closed stratum of `s`, pulled back along `ι`
  have hs := congrArg (fun f ↦ (Sheaf.pullback (ModuleCat.{u} k)
      (ofHom (σ.regStratumIicSliceInclusionOfLE h t.property))).map f)
    (σ.pushforward_map_regLocusSliceNormalOrientationIso_restrictAtlas_hom k h s)
  simp only [Functor.map_comp, Category.assoc] at hs
  simp only [Functor.map_comp, Category.assoc]
  exact ((reassoc_of% hn) _).trans (congrArg (_ ≫ ·) hs)

end SliceNormalOrientation

section Equivariant

open _root_.TopCat (restrictAction restrictAction_apply_coe)

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  (k : Type u) [Ring k] (I : Finset A) (s : S)

/-- **`restrictRegLocusHomeomorph` is `Γ_I`-equivariant.** It intertwines the action of `Γ_I` on
the regular locus of the restricted atlas `σ.restrictAtlas s` with the action on the closed
stratum `Y_I^s` restricted from that on `X_I^reg`. -/
theorem restrictRegLocusHomeomorph_regLocusAct (g : (α : I) → Γ α)
    (x : (σ.restrictAtlas s).regLocus I) :
    σ.restrictRegLocusHomeomorph I s ((σ.restrictAtlas s).regLocusAct I g x) =
      restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (σ.regStratumIic I s)
        (σ.mapsTo_regLocusAct_regStratumIic I s) g (σ.restrictRegLocusHomeomorph I s x) := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [restrictAction_apply_coe, ImplicitAtlas.Core.coe_regLocusAct_apply,
    coe_coe_restrictRegLocusHomeomorph_apply, coe_coe_restrictRegLocusHomeomorph_apply,
    ImplicitAtlas.Core.coe_regLocusAct_apply, ImplicitAtlas.coe_restrictAct_apply]

/-- **`restrictRegStratumIicHomeomorph` is `Γ_I`-equivariant.** For `t ≤ s`, it intertwines the
action of `Γ_I` on the closed stratum of `t` of the restricted stratification, restricted from
the regular locus of `σ.restrictAtlas s`, with the action on `Y_I^t` restricted from that on
`X_I^reg`. -/
theorem restrictRegStratumIicHomeomorph_restrictAction (t : Iic s) (g : (α : I) → Γ α)
    (y : (σ.restrictCellLikeStratification s).regStratumIic I t) :
    σ.restrictRegStratumIicHomeomorph I s t
        (restrictAction (Y := TopCat.of ((σ.restrictAtlas s).regLocus I))
          ((σ.restrictAtlas s).regLocusAct I)
          ((σ.restrictCellLikeStratification s).regStratumIic I t)
          ((σ.restrictCellLikeStratification s).mapsTo_regLocusAct_regStratumIic I t) g y) =
      restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (σ.regStratumIic I t)
        (σ.mapsTo_regLocusAct_regStratumIic I t) g (σ.restrictRegStratumIicHomeomorph I s t y) := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [restrictAction_apply_coe, ImplicitAtlas.Core.coe_regLocusAct_apply,
    coe_coe_restrictRegStratumIicHomeomorph_apply, coe_coe_restrictRegStratumIicHomeomorph_apply,
    restrictAction_apply_coe, ImplicitAtlas.Core.coe_regLocusAct_apply,
    ImplicitAtlas.coe_restrictAct_apply]

/-- **`restrictRegLocusOrientationSheafIso` is `Γ_I`-equivariant.** The transport
`restrictRegLocusOrientationSheafIso k I s` of orientation sheaves, read in the orientation sheaf
of `Y_I^s` for its charts through `TauCeti.IsManifoldBoundaryPair.orientationSheaf_def`, is a
morphism of equivariant sheaves: from the pushforward along `restrictRegLocusHomeomorph I s` of
the equivariant structure of the orientation sheaf of the regular locus of `σ.restrictAtlas s` to
the equivariant structure of the orientation sheaf of `Y_I^s` for the action of `Γ_I` restricted
from `X_I^reg`. -/
theorem isHom_restrictRegLocusOrientationSheafIso_hom :
    letI := (σ.restrictAtlas s).regLocusChartedSpace I
    letI := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
    EquivariantStructure.IsHom
      (((σ.restrictAtlas s).regLocusOrientationSheafEquivariantStructure k I).pushforward
        (TopCat.isoOfHomeo (X := TopCat.of ((σ.restrictAtlas s).regLocus I))
          (Y := TopCat.of (σ.regStratumIic I s)) (σ.restrictRegLocusHomeomorph I s)).hom
        (σ.restrictRegLocusHomeomorph_regLocusAct I s))
      (orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf _)
        (restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (σ.regStratumIic I s)
          (σ.mapsTo_regLocusAct_regStratumIic I s)))
      ((σ.restrictRegLocusOrientationSheafIso k I s).hom ≫
        eqToHom ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_def k)) := by
  rw [restrictRegLocusOrientationSheafIso_def,
    IsManifoldBoundaryPair.orientationSheafPushforwardIsoOfHomeomorph_def, Iso.trans_hom,
    eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    regLocusOrientationSheafEquivariantStructure_def]
  let := (σ.restrictAtlas s).regLocusChartedSpace I
  let := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
  exact isHom_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom k _ _ _ _ _ _
    (σ.restrictRegLocusHomeomorph_regLocusAct I s)

/-- **`restrictRegStratumIicOrientationSheafIso` is `Γ_I`-equivariant.** For `t ≤ s`, the
transport `restrictRegStratumIicOrientationSheafIso k I s t` of orientation sheaves, read in the
orientation sheaves of the two closed strata of `t` for their charts through
`TauCeti.IsManifoldBoundaryPair.orientationSheaf_def`, is a morphism of equivariant sheaves: from
the pushforward along `restrictRegStratumIicHomeomorph I s t` of the equivariant structure of the
orientation sheaf of the closed stratum of `t` of the restricted stratification, for the action of
`Γ_I` restricted from the regular locus of `σ.restrictAtlas s`, to the equivariant structure of
the orientation sheaf of `Y_I^t` for the action restricted from `X_I^reg`. -/
theorem isHom_restrictRegStratumIicOrientationSheafIso_hom (t : Iic s) :
    letI := ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
      t).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
    EquivariantStructure.IsHom
      ((orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf _)
        (restrictAction (Y := TopCat.of ((σ.restrictAtlas s).regLocus I))
          ((σ.restrictAtlas s).regLocusAct I)
          ((σ.restrictCellLikeStratification s).regStratumIic I t)
          ((σ.restrictCellLikeStratification s).mapsTo_regLocusAct_regStratumIic I t))).pushforward
        (TopCat.isoOfHomeo
          (X := TopCat.of ((σ.restrictCellLikeStratification s).regStratumIic I t))
          (Y := TopCat.of (σ.regStratumIic I t)) (σ.restrictRegStratumIicHomeomorph I s t)).hom
        (σ.restrictRegStratumIicHomeomorph_restrictAction I s t))
      (orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf _)
        (restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (σ.regStratumIic I t)
          (σ.mapsTo_regLocusAct_regStratumIic I t)))
      ((TopCat.Sheaf.pushforward _ (TopCat.isoOfHomeo
          (X := TopCat.of ((σ.restrictCellLikeStratification s).regStratumIic I t))
          (Y := TopCat.of (σ.regStratumIic I t)) (σ.restrictRegStratumIicHomeomorph I s t)).hom).map
          (eqToHom (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
            t).orientationSheaf_def k).symm) ≫
        (σ.restrictRegStratumIicOrientationSheafIso k I s t).hom ≫
        eqToHom ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf_def k)) := by
  rw [restrictRegStratumIicOrientationSheafIso_def,
    IsManifoldBoundaryPair.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_def]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id, ← Functor.map_comp_assoc, CategoryTheory.Functor.map_id,
    Category.id_comp]
  let := ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
    t).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
  exact isHom_orientationSheafPushforwardIsoOfHomeomorph_hom k _ _ _ _ _
    (σ.restrictRegStratumIicHomeomorph_restrictAction I s t)

end Equivariant

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
