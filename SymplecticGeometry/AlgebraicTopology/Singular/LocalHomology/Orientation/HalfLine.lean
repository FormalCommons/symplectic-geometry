/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.HalfLine.Basic
public import SymplecticGeometry.Geometry.Manifold.Instances.HalfLine.Orientation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coordinate
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import SymplecticGeometry.Algebra.Group.ULift
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientedChart
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import SymplecticGeometry.Topology.ContinuousMap.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Path
import TauCeti.Topology.Path.RealCoordinate

/-!
# The local orientations of the standard orientation of an initial segment of the half-line

The initial segment `[0, 1)` of the half-line, Tau Ceti's
`TauCeti.EuclideanHalfSpace.normalIioOpens 1`, carries Tau Ceti's standard orientation
`TauCeti.normalIioOrientation`. Its interior, the points of
positive depth (`TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff`), is a
manifold without boundary modelled on `ℝ¹` (Tau Ceti's charted interior), oriented by the
orientation that this one induces there (`TauCeti.Manifold.Orientation.interior`);
so Tau Ceti's `TauCeti.Manifold.Orientation.toHomologicalOrientation` gives a generator of the
local homology of the interior at each of its points, and, through the inclusion of the interior,
an open embedding, a generator of `H₁([0, 1), [0, 1) ∖ {x}; ℤ)`.

This file identifies these generators with the topological ones of Tau Ceti.

* Read in `[0, 1)`, the generator at `x` is **minus** the class of every path `τ` of `[0, 1)`
  whose depth starts below that of `x` and ends above it; the path may start on the boundary.
  The depth `s ↦ s 0` sends `[0, 1)` injectively into `ℝ`, its restriction to the interior is an
  open embedding, and it preserves orientation, so it sends the generator to the local
  orientation of the standard orientation of `ℝ`. A class with that image is minus the class of
  every path crossing `x` upwards in depth
  (`TauCeti.eq_neg_pathPairHom_of_localHomologyMap_eq_realLocalOrientation`).
* On the interior, the generator at `x` is the local orientation selected by the depth
  coordinate, `TauCeti.localOrientationOfCoordinate`, on any open set containing `x`: the sign
  is `+1`. Both are minus the class of a path crossing `x` upwards
  (`TauCeti.coe_localOrientationOfCoordinate_eq_neg_pathPairHom`).

The sign convention is thus that of Tau Ceti's local orientations of `ℝ`, as in Tau Ceti's
`AddCircle.intFundamentalClass_toHomologicalOrientation_orientation`, whose proof reads the
smooth orientation of a circle against the class of an increasing path in the same way.

## Main results

In the namespace `SymplecticGeometry.EuclideanHalfSpace`:

* `coe_localOrientationEquiv_toHomologicalOrientation_eq_neg_pathPairHom`: read in `[0, 1)`, the
  local orientation at `x` is minus the class of a path of increasing depth through `x`.
* `toHomologicalOrientation_apply_eq_localOrientationOfCoordinate`: on the interior, it is the
  local orientation of the depth coordinate.

The facts about the depth that the proofs use, that it is an open embedding on the interior of
`[0, 1)` and preserves orientation there, are in
`SymplecticGeometry.Geometry.Manifold.Instances.HalfLine.Basic` and
`SymplecticGeometry.Geometry.Manifold.Instances.HalfLine.Orientation`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (local orientations).
* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Springer GTM 218, 2013,
  Chapter 15 (orientations).
-/

public section

noncomputable section

open CategoryTheory Manifold Module Topology unitInterval

namespace SymplecticGeometry.EuclideanHalfSpace

open TauCeti TauCeti.EuclideanHalfSpace

/-- **The local orientations of `[0, 1)`, on paths.** Orient the interior of `[0, 1)` by the
restriction of its standard orientation, and let `x` be an interior point. Read in the local
homology of `[0, 1)` through the inclusion of the interior, the local orientation at `x` of the
homological orientation of this orientation is minus the class in `H₁([0, 1), [0, 1) ∖ {x}; ℤ)`
of any path `τ` of `[0, 1)` with `τ 0 < x < τ 1` in depth. -/
theorem coe_localOrientationEquiv_toHomologicalOrientation_eq_neg_pathPairHom
    (x : (𝓡∂ 1).interior (normalIioOpens 1)) (τ : C(I, normalIioOpens 1))
    (h₀ : (τ 0 : EuclideanHalfSpace 1).val 0 <
      ((x : normalIioOpens 1) : EuclideanHalfSpace 1).val 0)
    (h₁ : ((x : normalIioOpens 1) : EuclideanHalfSpace 1).val 0 <
      (τ 1 : EuclideanHalfSpace 1).val 0) :
    (((𝓡∂ 1).isOpenEmbedding_subtypeVal_interior _).localOrientationEquiv x 1
        (normalIioOrientation.interior.toHomologicalOrientation
          (by simp) x)).val =
      -TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of (normalIioOpens 1)) (B := {(x : normalIioOpens 1)}ᶜ) τ
          (fun h ↦ h₀.ne (congrArg (fun s : normalIioOpens 1 ↦
            (s : EuclideanHalfSpace 1).val 0) h))
          (fun h ↦ h₁.ne' (congrArg (fun s : normalIioOpens 1 ↦
            (s : EuclideanHalfSpace 1).val 0) h)))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
        (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1) := by
  set R := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hι := (𝓡∂ 1).isOpenEmbedding_subtypeVal_interior (normalIioOpens 1)
  -- The depth of `[0, 1)`, an injective map.
  set d : C(normalIioOpens 1, ℝ) :=
    ⟨fun s ↦ (s : EuclideanHalfSpace 1).val 0, by fun_prop⟩
  have hd : d ⁻¹' {d x} ⊆ {(x : normalIioOpens 1)} := fun s hs ↦ by
    refine Subtype.ext <| Subtype.ext ?_
    ext i
    fin_cases i
    simpa [d] using hs
  set G := localHomologyIsoOfIsOpenEmbedding R hι x 1
  set F := localHomologyIsoOfIsOpenEmbedding R
    (isOpenEmbedding_interior_opens_val_zero _) x 1
  -- The depth after the inclusion of the interior is the depth of the interior.
  have key : G.hom ≫ localHomologyMap R d hd 1 = F.hom := by
    rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyMap_comp,
      localHomologyIsoOfIsOpenEmbedding_hom]
    exact localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ rfl) _ 1
  refine eq_neg_pathPairHom_of_localHomologyMap_eq_realLocalOrientation d hd
    (U := (𝓡∂ 1).interior (normalIioOpens 1)) (by simpa using hι.isOpen_range) x.property
    (isOpenEmbedding_interior_opens_val_zero _) τ h₀ h₁ ?_
  rw [realLocalOrientation_eq_localOrientationOfOrientedChart,
    Topology.IsOpenEmbedding.coe_localOrientationEquiv, ← ConcreteCategory.comp_apply, key,
    localHomologyIsoOfIsOpenEmbedding_hom,
    Manifold.Orientation.localHomologyMap_toHomologicalOrientation_of_isOrientationPreservingAt
      _ (by simp : finrank ℝ ℝ = 0 + 1) _ _ _ rfl _
      (isOrientationPreservingAt_interior_normalIioOpens_val_zero x),
    TauCeti.Manifold.Orientation.real_eq_model,
    TauCeti.Manifold.Orientation.toHomologicalOrientation_model_apply]

/-- **The local orientations of `[0, 1)` are those of the depth coordinate.** Orient the interior
of `[0, 1)` by the restriction of its standard orientation. At an interior point `x`, the local
orientation of the homological orientation of this orientation is the local orientation selected
by the depth `s ↦ s 0`, as a coordinate on any open set `W` of the interior containing `x`. -/
theorem toHomologicalOrientation_apply_eq_localOrientationOfCoordinate
    {W : Set ((𝓡∂ 1).interior (normalIioOpens 1))} (hW : IsOpen W)
    {x : (𝓡∂ 1).interior (normalIioOpens 1)} (hx : x ∈ W) :
    normalIioOrientation.interior.toHomologicalOrientation
        (by simp) x =
      localOrientationOfCoordinate finrank_euclideanSpace_fin hW
        (isOpenEmbedding_interior_opens_val_zero _).continuous.continuousOn
        (isOpenEmbedding_interior_opens_val_zero _).injective.injOn hx := by
  have hg : IsOpenEmbedding (W.domRestrict fun s : (𝓡∂ 1).interior (normalIioOpens 1) ↦
      ((s : normalIioOpens 1) : EuclideanHalfSpace 1).val 0) :=
    (isOpenEmbedding_interior_opens_val_zero _).comp hW.isOpenEmbedding_subtypeVal
  -- A path in `W` crossing `x` upwards in depth.
  obtain ⟨γ, hγ, hγx⟩ := hg.exists_path_forall_lt_and_lt isCompact_singleton
    isPreconnected_singleton (Set.singleton_nonempty x) (Set.singleton_subset_iff.2 hx)
  obtain ⟨h₀, h₁⟩ := hγx x rfl
  have hι := (𝓡∂ 1).isOpenEmbedding_subtypeVal_interior (normalIioOpens 1)
  apply (hι.localOrientationEquiv x 1).injective
  apply Subtype.ext
  rw [coe_localOrientationEquiv_toHomologicalOrientation_eq_neg_pathPairHom x
      ((ContinuousMap.subtypeVal _).comp γ) h₀ h₁,
    Topology.IsOpenEmbedding.coe_localOrientationEquiv,
    coe_localOrientationOfCoordinate_eq_neg_pathPairHom finrank_euclideanSpace_fin hW _ _ hx γ hγ
      h₀ h₁, map_neg, localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal,
    ConcreteCategory.comp_apply, ULift.up_one]
  conv_rhs => rw [← ConcreteCategory.comp_apply, singularHomologyMap_pathPairHom_localHomologyMap]

end SymplecticGeometry.EuclideanHalfSpace

end
