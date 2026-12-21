/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Interior
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.HalfBall.Interior
public import SymplecticGeometry.Topology.Sheaves.ExtensionByZero

/-!
# The cohomology sheaf of the relative cone is the orientation sheaf over `M° ∪ int N`

Let `M` be a Hausdorff `(n + 1)`-manifold with boundary, `N` a tame boundary subset of `M`, `k` a
ring, `𝒢 = relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` the sheaf of the cohomology in
degree `0` of the relative cone, and `𝔬 = orientationSheaf k M I` for a model
`I : ModelWithCorners ℝ E H` with `[ChartedSpace H M]`, `finrank ℝ E = n + 1` and
`I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M`, such as `I = 𝓡∂ (n + 1)`. Let
`W = (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N` be the open set of the points of the interior
`M°` and of the interior `int N` of `N` in `∂M`. This file shows that the comparison map
`SymplecticGeometry.relativeConeHomologyZeroSheafToOrientationSheaf : 𝒢 ⟶ 𝔬` restricts to an
isomorphism `𝒢|_W ≅ 𝔬|_W`. The hypothesis on the interiors is used only to compare the interior
`I.interiorOpens M`, over which `𝔬` is defined, with that of `𝓡∂ (n + 1)`, over which the
stalks of `𝒢` are computed; it also gives `N ⊆ I.boundary M`
(`SymplecticGeometry.IsTameBoundarySubset.subset_boundary_of_interiorOpens_eq`).

The comparison map is the unit `𝒢 ⟶ ι_* (𝒢|_M°)` of the adjunction between restriction to `M°`
and pushforward along `ι : M° → M`, followed by an isomorphism
(`sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf_comp_restrictIso` describes
its restriction to `W` in this way). At a point `p` of `W`, every open neighbourhood of
`p` contains one, `V`, on which the restriction `𝒢(V) ⟶ 𝒢(V ⊓ M°)` is an isomorphism
(`SymplecticGeometry.exists_isIso_relativeConeHomologyZeroSheaf_map_inf_interiorOpens`: a small
open half-ball when `p` lies on the boundary). So the unit is an isomorphism on the stalk at `p`
(`TopologicalSpace.Opens.isIso_stalkFunctor_map_sheafRestrictPushforwardAdjunction_unit_app`),
hence its restriction to `W` is an isomorphism of sheaves
(`TopologicalSpace.Opens.isIso_sheafRestrict_map_of_isIso_stalkFunctor_map`), and so is that of
the comparison map.

## Main results

* `SymplecticGeometry.isIso_sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf`:
  the restriction of the comparison map to `W` is an isomorphism; so the comparison map is an
  isomorphism on the stalks at the points of `W`
  (`isIso_stalkFunctor_map_relativeConeHomologyZeroSheafToOrientationSheaf`).
* `SymplecticGeometry.relativeConeHomologyZeroSheafInteriorUnionRestrictIso`: the isomorphism
  `𝒢|_W ≅ 𝔬|_W`, whose morphism is the restriction of the comparison map to `W`.
* `restrictAlongInclusion_relativeConeHomologyZeroSheafInteriorUnionRestrictIso`: restricted
  further from `W` to `M°`, it is `SymplecticGeometry.relativeConeHomologyZeroSheafRestrictIso`.
* `SymplecticGeometry.interiorUnionOrientationSheaf`: the sheaf `j_! j^* 𝔬` on `M`, `j : W → M`
  the inclusion and `j_!` extension by zero.
  For `N = ∅` it is `SymplecticGeometry.interiorOrientationSheaf k M I`
  (`SymplecticGeometry.interiorUnionOrientationSheaf_empty`).
* `SymplecticGeometry.interiorUnionOrientationSheafToOrientationSheaf`: the counit
  `j_! j^* 𝔬 ⟶ 𝔬` of the adjunction between extension by zero and restriction along `j`. The
  stalks of `j_! j^* 𝔬` vanish off `W`
  (`SymplecticGeometry.isZero_stalk_interiorUnionOrientationSheaf`), and the counit restricts to
  an isomorphism over `W`
  (`SymplecticGeometry.isIso_sheafRestrict_map_interiorUnionOrientationSheafToOrientationSheaf`).
* `SymplecticGeometry.relativeConeHomologyZeroSheafIso`: `𝒢 ≅ j_! j^* 𝔬`. The stalks of `𝒢`
  vanish off `W` (`SymplecticGeometry.isZero_stalk_relativeConeHomologyZeroSheaf`), so
  `TopologicalSpace.Opens.isoExtendByZeroObj` turns the isomorphism over `W` into this one, as it
  does for the orientation sheaf relative to the boundary in
  `SymplecticGeometry.orientationRelBoundarySheafIso`.
* `relativeConeHomologyZeroSheafIso_inv_comp_relativeConeHomologyZeroSheafToOrientationSheaf`:
  the inverse of `SymplecticGeometry.relativeConeHomologyZeroSheafIso`, followed by the
  comparison map, is that counit; so the comparison map is the isomorphism followed by the
  counit.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold

universe w

namespace SymplecticGeometry

/-- A tame boundary subset of `M` lies in the boundary of `M` for every model on a
finite-dimensional space that gives `M` the interior of `𝓡∂ (n + 1)`. -/
theorem IsTameBoundarySubset.subset_boundary_of_interiorOpens_eq {n : ℕ} {M : Type*}
    [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {N : Set M} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] (hN : IsTameBoundarySubset n N)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) : N ⊆ I.boundary M :=
  hN.subset_boundary.trans (ModelWithCorners.boundary_eq_of_interiorOpens_eq hI).ge

variable {n : ℕ} {M : Type w} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {N : Set M}
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  (k : Type w) [Ring k]

/-- **The comparison map is an isomorphism over `M° ∪ int N`.** For a model `I` on a space of
dimension `n + 1` that gives `M` the interior `M°` of `𝓡∂ (n + 1)`, the restriction of the
comparison map `relativeConeHomologyZeroSheafToOrientationSheaf`, from the cohomology sheaf of the
relative cone to the orientation sheaf `orientationSheaf k M I`, to the open set `W = M° ∪ int N`
of the points of the interior of `M` and of the interior of `N` in the boundary is an isomorphism
of sheaves on `W`. -/
theorem isIso_sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf
    (hE : Module.finrank ℝ E = n + 1) (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M)
    (hN : IsTameBoundarySubset n N) :
    IsIso (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)).sheafRestrict.map
      (relativeConeHomologyZeroSheafToOrientationSheaf k hE
        (hN.subset_boundary_of_interiorOpens_eq hI) hN)) := by
  have hle := (𝓡∂ (n + 1)).interiorOpens_le_interiorUnionInteriorOpens_of_interiorOpens_eq hI N
  -- the unit along `M° → M` is an isomorphism on the stalks at the points of `W`
  have h0 : IsIso (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N :
      Opens (TopCat.of M)).sheafRestrict.map
      ((Opens.sheafRestrictPushforwardAdjunction (X := TopCat.of M)
        (I.interiorOpens M) _).unit.app
          (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN))) :=
    Opens.isIso_sheafRestrict_map_of_isIso_stalkFunctor_map _ _ fun _ hx ↦
      Opens.isIso_stalkFunctor_map_sheafRestrictPushforwardAdjunction_unit_app _ _ fun W hxW ↦
        hI ▸ exists_isIso_relativeConeHomologyZeroSheaf_map_inf_interiorOpens _ hN hx W hxW
  have : IsIso (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N :
      Opens (TopCat.of M)).sheafRestrict.map
      (((I.isOpen_interior_of_finiteDimensional M).sheafRestrictPushforwardAdjunction
        (X := TopCat.of M) _).unit.app
          (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN))) := by
    rw [IsOpen.sheafRestrictPushforwardAdjunction_def]
    -- `unfold`: `h0` and the goal differ in `I.interiorOpens M` against its body, and
    -- `exact` alone does not find that by unfolding it
    unfold ModelWithCorners.interiorOpens at h0
    exact h0
  have : IsIso (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N :
      Opens (TopCat.of M)).sheafRestrict.map
        (relativeConeHomologyZeroSheafToOrientationSheaf k hE
          (hN.subset_boundary_of_interiorOpens_eq hI) hN) ≫
      (orientationSheafRestrictIsoPushforward k M I _ hle).hom) := by
    rw [sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf_comp_restrictIso]
    -- the instances are given: the last two factors are stated for the restriction to the open
    -- `⟨I.interior M, _⟩`, which the instance search does not identify with `I.interiorOpens M`
    exact IsIso.comp_isIso' this (IsIso.comp_isIso' (Iso.isIso_hom _)
      (Iso.isIso_hom ((TopCat.Sheaf.pushforward _
        (TopCat.ofHom (ContinuousMap.inclusion hle))).mapIso
          (relativeConeHomologyZeroSheafRestrictIso k hE
            (hN.subset_boundary_of_interiorOpens_eq hI) hN))))
  exact IsIso.of_isIso_comp_right _
    (orientationSheafRestrictIsoPushforward k M I _ hle).hom

/-- The comparison map `relativeConeHomologyZeroSheafToOrientationSheaf`, from the cohomology sheaf
of the relative cone to the orientation sheaf `orientationSheaf k M I` for a model `I` on a space
of dimension `n + 1` that gives `M` the interior of `𝓡∂ (n + 1)`, is an isomorphism on the stalks
at the points of the interior of `M` and of the interior of `N` in the boundary. -/
theorem isIso_stalkFunctor_map_relativeConeHomologyZeroSheafToOrientationSheaf
    (hE : Module.finrank ℝ E = n + 1) (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M)
    (hN : IsTameBoundarySubset n N) {x : M}
    (hx : x ∈ (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x).map
      (relativeConeHomologyZeroSheafToOrientationSheaf k hE
        (hN.subset_boundary_of_interiorOpens_eq hI) hN).hom) :=
  haveI := isIso_sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf k hE hI hN
  Opens.isIso_stalkFunctor_map_of_isIso_sheafRestrict_map
    ((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)) _ hx

/-- **The cohomology sheaf of the relative cone is the orientation sheaf over `M° ∪ int N`.** For a
Hausdorff `(n + 1)`-manifold with boundary `M`, a tame boundary subset `N`, a ring `k` and a model
`I` on a space of dimension `n + 1` that gives `M` the interior of `𝓡∂ (n + 1)`, the
restrictions of `relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` and of
`orientationSheaf k M I` to the open set `W = M° ∪ int N` of the points of the interior
of `M` and of the interior of `N` in the boundary are isomorphic, by the restriction to `W` of the
comparison map `relativeConeHomologyZeroSheafToOrientationSheaf`. -/
def relativeConeHomologyZeroSheafInteriorUnionRestrictIso (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) (hN : IsTameBoundarySubset n N) :
    ((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)).sheafRestrict.obj
        (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN) ≅
      ((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)).sheafRestrict.obj
        (orientationSheaf k M I) :=
  haveI := isIso_sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf k hE hI hN
  asIso (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)).sheafRestrict.map
    (relativeConeHomologyZeroSheafToOrientationSheaf k hE
      (hN.subset_boundary_of_interiorOpens_eq hI) hN))

/-- The morphism of `relativeConeHomologyZeroSheafInteriorUnionRestrictIso` is the restriction to
`M° ∪ int N` of the comparison map `relativeConeHomologyZeroSheafToOrientationSheaf`. -/
@[simp]
lemma relativeConeHomologyZeroSheafInteriorUnionRestrictIso_hom (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) (hN : IsTameBoundarySubset n N) :
    (relativeConeHomologyZeroSheafInteriorUnionRestrictIso k hE hI hN).hom =
      ((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)).sheafRestrict.map
        (relativeConeHomologyZeroSheafToOrientationSheaf k hE
          (hN.subset_boundary_of_interiorOpens_eq hI) hN) :=
  (rfl)

/-- **The isomorphism over `M° ∪ int N` restricts to the isomorphism on the interior.** Restricting
`relativeConeHomologyZeroSheafInteriorUnionRestrictIso k hE hI hN` from `W = M° ∪ int N` to the
interior `I.interiorOpens M`, the sheaves there being identified with the restrictions from `M` by
Tau Ceti's `TopologicalSpace.Opens.sheafRestrictionCompositionIso`, gives
`relativeConeHomologyZeroSheafRestrictIso`. -/
theorem restrictAlongInclusion_relativeConeHomologyZeroSheafInteriorUnionRestrictIso
    (hE : Module.finrank ℝ E = n + 1) (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M)
    (hN : IsTameBoundarySubset n N) :
    (Opens.sheafRestrictionCompositionIso
          ((𝓡∂ (n + 1)).interiorOpens_le_interiorUnionInteriorOpens_of_interiorOpens_eq hI
            N)).inv.app
          (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN) ≫
        (Opens.restrictAlongInclusion
          ((𝓡∂ (n + 1)).interiorOpens_le_interiorUnionInteriorOpens_of_interiorOpens_eq hI
            N)).map
          (relativeConeHomologyZeroSheafInteriorUnionRestrictIso k hE hI hN).hom ≫
        (Opens.sheafRestrictionCompositionIso
          ((𝓡∂ (n + 1)).interiorOpens_le_interiorUnionInteriorOpens_of_interiorOpens_eq hI
            N)).hom.app
          (orientationSheaf k M I) =
      (relativeConeHomologyZeroSheafRestrictIso k hE (hN.subset_boundary_of_interiorOpens_eq hI)
        hN).hom := by
  rw [relativeConeHomologyZeroSheafInteriorUnionRestrictIso_hom,
    ← sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf]
  exact NatIso.naturality_1 (Opens.sheafRestrictionCompositionIso _) _

/-! ### The cohomology sheaf of the relative cone as an extension by zero -/

variable (n) (I) (N) in
/-- The sheaf `j_! j^* 𝔬` on `M`, for a subset `N` of `M`: the orientation sheaf
`𝔬 = orientationSheaf k M I` restricted to the open subset `W = M° ∪ int N`
(`ModelWithCorners.interiorUnionInteriorOpens`, with `M°` the interior of `M` for `𝓡∂ (n + 1)`)
and extended by zero along the inclusion `j : W → M`. -/
def interiorUnionOrientationSheaf : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M) :=
  (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)).extendByZero
      (ModuleCat.{w} k)).obj
    (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)).sheafRestrict.obj
      (orientationSheaf k M I))

variable (n) (I) (N) in
lemma interiorUnionOrientationSheaf_def :
    interiorUnionOrientationSheaf n N I k =
      (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)).extendByZero
          (ModuleCat.{w} k)).obj
        (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)).sheafRestrict.obj
          (orientationSheaf k M I)) :=
  (rfl)

variable (n) (I) in
/-- For `N = ∅` the open set `W = M° ∪ int N` is the interior `M°`, so for a model `I` that gives
`M` the interior of `𝓡∂ (n + 1)`, the sheaf `j_! j^* 𝔬` is the extension by zero
`interiorOrientationSheaf k M I` of the orientation sheaf restricted to `M°`. -/
lemma interiorUnionOrientationSheaf_empty
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) :
    interiorUnionOrientationSheaf n (∅ : Set M) I k = interiorOrientationSheaf k M I := by
  rw [interiorUnionOrientationSheaf_def, interiorOrientationSheaf_def,
    ModelWithCorners.interiorUnionInteriorOpens_empty, hI]

variable (n) (I) (N) in
/-- The counit `j_! j^* 𝔬 ⟶ 𝔬` of the adjunction between extension by zero and restriction along
the inclusion `j` of `W = M° ∪ int N`, as a morphism from `interiorUnionOrientationSheaf n N I k`
to the orientation sheaf `𝔬 = orientationSheaf k M I`. -/
def interiorUnionOrientationSheafToOrientationSheaf :
    interiorUnionOrientationSheaf n N I k ⟶ orientationSheaf k M I :=
  (Opens.extendByZeroAdjunction (X := TopCat.of M) ((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N)
    (ModuleCat.{w} k)).counit.app (orientationSheaf k M I)

variable (n) (I) (N) in
lemma interiorUnionOrientationSheafToOrientationSheaf_def :
    interiorUnionOrientationSheafToOrientationSheaf n N I k =
      eqToHom (interiorUnionOrientationSheaf_def n N I k) ≫
        (Opens.extendByZeroAdjunction (X := TopCat.of M)
          ((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N) (ModuleCat.{w} k)).counit.app
          (orientationSheaf k M I) :=
  (rfl)

variable (n) (I) in
/-- The stalks of `interiorUnionOrientationSheaf n N I k = j_! j^* 𝔬` vanish at the points off
`W = M° ∪ int N`. -/
theorem isZero_stalk_interiorUnionOrientationSheaf {x : M}
    (hx : x ∉ (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N) :
    Limits.IsZero ((interiorUnionOrientationSheaf n N I k).presheaf.stalk x) := by
  rw [interiorUnionOrientationSheaf_def]
  exact Opens.isZero_stalk_extendByZero_obj _ _ hx

variable (n) (I) (N) in
/-- The restriction to `W = M° ∪ int N` of the counit
`interiorUnionOrientationSheafToOrientationSheaf n N I k : j_! j^* 𝔬 ⟶ 𝔬` is an isomorphism. -/
instance isIso_sheafRestrict_map_interiorUnionOrientationSheafToOrientationSheaf :
    IsIso (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)).sheafRestrict.map
      (interiorUnionOrientationSheafToOrientationSheaf n N I k)) := by
  rw [interiorUnionOrientationSheafToOrientationSheaf_def, Functor.map_comp, eqToHom_map]
  exact IsIso.comp_isIso' inferInstance
    (Opens.isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app le_rfl _)

/-- **The cohomology sheaf of the relative cone is `j_! j^* 𝔬`.** For a Hausdorff
`(n + 1)`-manifold with boundary `M`, a tame boundary subset `N`, a ring `k` and a model `I` on a
space of dimension `n + 1` that gives `M` the interior of `𝓡∂ (n + 1)`, the sheaf
`relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` is isomorphic to the extension by zero
`interiorUnionOrientationSheaf n N I k = j_! j^* 𝔬` of the restriction of the orientation sheaf
`𝔬 = orientationSheaf k M I` to the open set `W = M° ∪ int N`, `j` being the inclusion of
`W`. The stalks of the cohomology sheaf vanish off `W`, so this is
`TopologicalSpace.Opens.isoExtendByZeroObj` applied to
`relativeConeHomologyZeroSheafInteriorUnionRestrictIso`. -/
def relativeConeHomologyZeroSheafIso (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) (hN : IsTameBoundarySubset n N) :
    relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN ≅
      interiorUnionOrientationSheaf n N I k :=
  Opens.isoExtendByZeroObj _ (fun _ hx ↦ isZero_stalk_relativeConeHomologyZeroSheaf _ hN hx)
      (relativeConeHomologyZeroSheafInteriorUnionRestrictIso k hE hI hN) ≪≫
    eqToIso (interiorUnionOrientationSheaf_def n N I k).symm

/-- The isomorphism `relativeConeHomologyZeroSheafIso` is
`TopologicalSpace.Opens.isoExtendByZeroObj` applied to
`relativeConeHomologyZeroSheafInteriorUnionRestrictIso`, followed by the identification
`interiorUnionOrientationSheaf_def`. -/
theorem relativeConeHomologyZeroSheafIso_def (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) (hN : IsTameBoundarySubset n N) :
    relativeConeHomologyZeroSheafIso k hE hI hN =
      Opens.isoExtendByZeroObj _ (fun _ hx ↦ isZero_stalk_relativeConeHomologyZeroSheaf _ hN hx)
          (relativeConeHomologyZeroSheafInteriorUnionRestrictIso k hE hI hN) ≪≫
        eqToIso (interiorUnionOrientationSheaf_def n N I k).symm :=
  (rfl)

/-- The comparison map `𝒢 ⟶ 𝔬` factors through `relativeConeHomologyZeroSheafIso`: the inverse
of `𝒢 ≅ j_! j^* 𝔬`, followed by the comparison map, is the counit
`interiorUnionOrientationSheafToOrientationSheaf n N I k : j_! j^* 𝔬 ⟶ 𝔬`. -/
theorem relativeConeHomologyZeroSheafIso_inv_comp_relativeConeHomologyZeroSheafToOrientationSheaf
    (hE : Module.finrank ℝ E = n + 1) (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M)
    (hN : IsTameBoundarySubset n N) :
    (relativeConeHomologyZeroSheafIso k hE hI hN).inv ≫
        relativeConeHomologyZeroSheafToOrientationSheaf k hE
          (hN.subset_boundary_of_interiorOpens_eq hI) hN =
      interiorUnionOrientationSheafToOrientationSheaf n N I k := by
  rw [interiorUnionOrientationSheafToOrientationSheaf_def, relativeConeHomologyZeroSheafIso_def,
    Iso.trans_inv, eqToIso.inv, Category.assoc,
    Opens.isoExtendByZeroObj_inv_comp_eq_counit _ _ _ _
      (relativeConeHomologyZeroSheafInteriorUnionRestrictIso_hom k hE hI hN).symm]

end SymplecticGeometry

end
