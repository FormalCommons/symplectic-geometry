/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Interior
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.HalfBall.Interior
import SymplecticGeometry.Topology.Sheaves.ExtensionByZero

/-!
# The cohomology sheaf of the relative cone is the orientation sheaf over `M° ∪ int N`

Let `M` be a Hausdorff `(n + 1)`-manifold with boundary, `N` a tame boundary subset of `M`, `k` a
ring, `𝒢 = relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` the sheaf of the cohomology in
degree `0` of the relative cone, and `𝔬 = orientationSheaf k M (𝓡∂ (n + 1))`. Let
`W = (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N` be the open set of the points of the interior
`M°` and of the interior `int N` of `N` in `∂M`. This file shows that the comparison map
`SymplecticGeometry.relativeConeHomologyZeroSheafToOrientationSheaf : 𝒢 ⟶ 𝔬` restricts to an
isomorphism `𝒢|_W ≅ 𝔬|_W`.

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
* `SymplecticGeometry.relativeConeHomologyZeroSheafIso`: `𝒢 ≅ j_! j^* 𝔬`, `j : W → M` the
  inclusion and `j_!` extension by zero. The stalks of `𝒢` vanish off `W`
  (`SymplecticGeometry.isZero_stalk_relativeConeHomologyZeroSheaf`), so the counit
  `j_! j^* 𝒢 ⟶ 𝒢` is an isomorphism
  (`TopologicalSpace.Opens.isIso_extendByZeroAdjunction_counit_app`), and `j_!` of the isomorphism
  over `W` gives the rest, as `SymplecticGeometry.orientationRelBoundarySheafIso` does for the
  orientation sheaf relative to the boundary.
* `relativeConeHomologyZeroSheafIso_inv_comp_relativeConeHomologyZeroSheafToOrientationSheaf`:
  the inverse of `SymplecticGeometry.relativeConeHomologyZeroSheafIso`, followed by the
  comparison map, is the counit `j_! j^* 𝔬 ⟶ 𝔬`; so the comparison map is the isomorphism
  followed by that counit.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold

namespace SymplecticGeometry

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {N : Set M} (k : Type) [Ring k]

/-- **The comparison map is an isomorphism over `M° ∪ int N`.** The restriction of the comparison
map `relativeConeHomologyZeroSheafToOrientationSheaf k hN`, from the cohomology sheaf of the
relative cone to the orientation sheaf, to the open set `W = M° ∪ int N` of the points of the
interior of `M` and of the interior of `N` in the boundary is an isomorphism of sheaves on `W`. -/
instance isIso_sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf
    (hN : IsTameBoundarySubset n N) :
    IsIso (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)).sheafRestrict.map
      (relativeConeHomologyZeroSheafToOrientationSheaf k hN)) := by
  have hle := (𝓡∂ (n + 1)).interiorOpens_le_interiorUnionInteriorOpens M N
  -- the unit along `M° → M` is an isomorphism on the stalks at the points of `W`
  have : IsIso (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N :
      Opens (TopCat.of M)).sheafRestrict.map
      ((Opens.sheafRestrictPushforwardAdjunction (X := TopCat.of M)
        ((𝓡∂ (n + 1)).interiorOpens M) _).unit.app
          (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN))) :=
    Opens.isIso_sheafRestrict_map_of_isIso_stalkFunctor_map _ _ fun _ hx ↦
      Opens.isIso_stalkFunctor_map_sheafRestrictPushforwardAdjunction_unit_app _ _ fun W hxW ↦
        exists_isIso_relativeConeHomologyZeroSheaf_map_inf_interiorOpens _ hN hx W hxW
  have : IsIso (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N :
      Opens (TopCat.of M)).sheafRestrict.map
        (relativeConeHomologyZeroSheafToOrientationSheaf k hN) ≫
      (orientationSheafRestrictIsoPushforward k M (𝓡∂ (n + 1)) _ hle).hom) := by
    rw [sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf_comp_restrictIso k hN _
      hle]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    (orientationSheafRestrictIsoPushforward k M (𝓡∂ (n + 1)) _ hle).hom

/-- The comparison map `relativeConeHomologyZeroSheafToOrientationSheaf k hN` from the cohomology
sheaf of the relative cone to the orientation sheaf is an isomorphism on the stalks at the points
of the interior of `M` and of the interior of `N` in the boundary. -/
theorem isIso_stalkFunctor_map_relativeConeHomologyZeroSheafToOrientationSheaf
    (hN : IsTameBoundarySubset n N) {x : M}
    (hx : x ∈ (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x).map
      (relativeConeHomologyZeroSheafToOrientationSheaf k hN).hom) :=
  Opens.isIso_stalkFunctor_map_of_isIso_sheafRestrict_map
    ((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)) _ hx

/-- **The cohomology sheaf of the relative cone is the orientation sheaf over `M° ∪ int N`.** For a
Hausdorff `(n + 1)`-manifold with boundary `M`, a tame boundary subset `N` and a ring `k`, the
restrictions of `relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` and of
`orientationSheaf k M (𝓡∂ (n + 1))` to the open set `W = M° ∪ int N` of the points of the interior
of `M` and of the interior of `N` in the boundary are isomorphic, by the restriction to `W` of the
comparison map `relativeConeHomologyZeroSheafToOrientationSheaf k hN`. -/
def relativeConeHomologyZeroSheafInteriorUnionRestrictIso (hN : IsTameBoundarySubset n N) :
    ((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)).sheafRestrict.obj
        (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN) ≅
      ((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)).sheafRestrict.obj
        (orientationSheaf k M (𝓡∂ (n + 1))) :=
  asIso (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)).sheafRestrict.map
    (relativeConeHomologyZeroSheafToOrientationSheaf k hN))

/-- The morphism of `relativeConeHomologyZeroSheafInteriorUnionRestrictIso` is the restriction to
`M° ∪ int N` of the comparison map `relativeConeHomologyZeroSheafToOrientationSheaf`. -/
@[simp]
lemma relativeConeHomologyZeroSheafInteriorUnionRestrictIso_hom (hN : IsTameBoundarySubset n N) :
    (relativeConeHomologyZeroSheafInteriorUnionRestrictIso k hN).hom =
      ((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)).sheafRestrict.map
        (relativeConeHomologyZeroSheafToOrientationSheaf k hN) :=
  (rfl)

/-- **The isomorphism over `M° ∪ int N` restricts to the isomorphism on the interior.** Restricting
`relativeConeHomologyZeroSheafInteriorUnionRestrictIso k hN` from `W = M° ∪ int N` to `M°`, the
sheaves on `M°` being identified with the restrictions from `M` by Tau Ceti's
`TopologicalSpace.Opens.sheafRestrictionCompositionIso`, gives
`relativeConeHomologyZeroSheafRestrictIso`. -/
theorem restrictAlongInclusion_relativeConeHomologyZeroSheafInteriorUnionRestrictIso
    (hN : IsTameBoundarySubset n N) :
    (Opens.sheafRestrictionCompositionIso
          ((𝓡∂ (n + 1)).interiorOpens_le_interiorUnionInteriorOpens M N)).inv.app
          (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN) ≫
        (Opens.restrictAlongInclusion
          ((𝓡∂ (n + 1)).interiorOpens_le_interiorUnionInteriorOpens M N)).map
          (relativeConeHomologyZeroSheafInteriorUnionRestrictIso k hN).hom ≫
        (Opens.sheafRestrictionCompositionIso
          ((𝓡∂ (n + 1)).interiorOpens_le_interiorUnionInteriorOpens M N)).hom.app
          (orientationSheaf k M (𝓡∂ (n + 1))) =
      (relativeConeHomologyZeroSheafRestrictIso k hN).hom := by
  rw [relativeConeHomologyZeroSheafInteriorUnionRestrictIso_hom,
    ← sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf]
  exact NatIso.naturality_1 (Opens.sheafRestrictionCompositionIso _) _

/-! ### The cohomology sheaf of the relative cone as an extension by zero -/

/-- The counit `j_! j^* 𝒢 ⟶ 𝒢` of the adjunction between extension by zero and restriction along
the inclusion `j` of `W = M° ∪ int N` is an isomorphism at the cohomology sheaf `𝒢` of the
relative cone, since the stalks of `𝒢` vanish off `W`. -/
instance isIso_extendByZeroAdjunction_counit_app_relativeConeHomologyZeroSheaf
    (hN : IsTameBoundarySubset n N) :
    IsIso ((((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N :
        Opens (TopCat.of M)).extendByZeroAdjunction (ModuleCat.{0} k)).counit.app
      (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN)) :=
  Opens.isIso_extendByZeroAdjunction_counit_app _ fun _ hx ↦
    isZero_stalk_relativeConeHomologyZeroSheaf _ hN hx

/-- **The cohomology sheaf of the relative cone is `j_! j^* 𝔬`.** For a Hausdorff
`(n + 1)`-manifold with boundary `M`, a tame boundary subset `N` and a ring `k`, the sheaf
`relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` is isomorphic to the extension by zero
`j_! j^* 𝔬` of the restriction of the orientation sheaf `𝔬 = orientationSheaf k M (𝓡∂ (n + 1))`
to the open set `W = M° ∪ int N`, `j` being the inclusion of `W`. The isomorphism is the inverse
of the counit of the adjunction between extension by zero and restriction, followed by the
extension by zero of `relativeConeHomologyZeroSheafInteriorUnionRestrictIso`. -/
def relativeConeHomologyZeroSheafIso (hN : IsTameBoundarySubset n N) :
    relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN ≅
      (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N :
        Opens (TopCat.of M)).extendByZero (ModuleCat.{0} k)).obj
        (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)).sheafRestrict.obj
          (orientationSheaf k M (𝓡∂ (n + 1)))) :=
  (asIso ((Opens.extendByZeroAdjunction _ _).counit.app
      (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN))).symm ≪≫
    (Opens.extendByZero _ _).mapIso (relativeConeHomologyZeroSheafInteriorUnionRestrictIso k hN)

/-- The isomorphism `relativeConeHomologyZeroSheafIso` is the inverse of the counit of the
adjunction between extension by zero and restriction along the inclusion of `M° ∪ int N`,
followed by the extension by zero of `relativeConeHomologyZeroSheafInteriorUnionRestrictIso`. -/
theorem relativeConeHomologyZeroSheafIso_def (hN : IsTameBoundarySubset n N) :
    relativeConeHomologyZeroSheafIso k hN =
      (asIso ((Opens.extendByZeroAdjunction _ _).counit.app
          (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN))).symm ≪≫
        (Opens.extendByZero _ _).mapIso
          (relativeConeHomologyZeroSheafInteriorUnionRestrictIso k hN) :=
  (rfl)

/-- The inverse of `relativeConeHomologyZeroSheafIso` is the extension by zero of the inverse of
`relativeConeHomologyZeroSheafInteriorUnionRestrictIso`, followed by the counit of the adjunction
between extension by zero and restriction along the inclusion of `M° ∪ int N`. -/
theorem relativeConeHomologyZeroSheafIso_inv (hN : IsTameBoundarySubset n N) :
    (relativeConeHomologyZeroSheafIso k hN).inv =
      (Opens.extendByZero _ _).map
          (relativeConeHomologyZeroSheafInteriorUnionRestrictIso k hN).inv ≫
        (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N :
          Opens (TopCat.of M)).extendByZeroAdjunction (ModuleCat.{0} k)).counit.app
          (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN) :=
  (rfl)

/-- The comparison map `𝒢 ⟶ 𝔬` factors through `relativeConeHomologyZeroSheafIso`: the inverse
of `𝒢 ≅ j_! j^* 𝔬`, followed by the comparison map, is the counit `j_! j^* 𝔬 ⟶ 𝔬` of the
adjunction between extension by zero and restriction along the inclusion `j` of `M° ∪ int N`. -/
theorem relativeConeHomologyZeroSheafIso_inv_comp_relativeConeHomologyZeroSheafToOrientationSheaf
    (hN : IsTameBoundarySubset n N) :
    (relativeConeHomologyZeroSheafIso k hN).inv ≫
        relativeConeHomologyZeroSheafToOrientationSheaf k hN =
      (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N :
          Opens (TopCat.of M)).extendByZeroAdjunction (ModuleCat.{0} k)).counit.app
        (orientationSheaf k M (𝓡∂ (n + 1))) := by
  rw [relativeConeHomologyZeroSheafIso_inv, Category.assoc, ← Adjunction.counit_naturality,
    ← Category.assoc, ← Functor.map_comp,
    ← relativeConeHomologyZeroSheafInteriorUnionRestrictIso_hom,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

end SymplecticGeometry

end
