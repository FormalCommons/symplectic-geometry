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
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Path
import TauCeti.Topology.Path.RealCoordinate

/-!
# The local orientations of the standard orientation of an initial segment of the half-line

The initial segment `[0, ε)` of the half-line, Tau Ceti's
`TauCeti.EuclideanHalfSpace.normalIioOpens ε`, carries the standard orientation
`SymplecticGeometry.EuclideanHalfSpace.normalIioOpensOrientation ε`. Its interior, the points of
positive depth (`TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff`), is a
manifold without boundary modelled on `ℝ¹` (Tau Ceti's charted interior), oriented by the
restriction of this orientation carried there by `TauCeti.Manifold.Orientation.toInterior`;
so Tau Ceti's `TauCeti.Manifold.Orientation.toHomologicalOrientation` gives a generator of the
local homology of the interior at each of its points, and, through the inclusion of the interior,
an open embedding, a generator of `H₁([0, ε), [0, ε) ∖ {x}; ℤ)`.

This file identifies these generators with the topological ones of Tau Ceti.

* Read in `[0, ε)`, the generator at `x` is **minus** the class of every path `τ` of `[0, ε)`
  whose depth starts below that of `x` and ends above it; the path may start on the boundary.
  The depth `s ↦ s 0` sends `[0, ε)` injectively into `ℝ`, and its restriction to the interior is
  an open embedding, so the map it induces on local homology at `x` is injective. The depth
  preserves orientation, so it sends the generator to the local orientation of the standard
  orientation of `ℝ`, which is minus the class of the increasing path `depth ∘ τ`
  (`TauCeti.coe_localOrientationOfOrientedChart_refl_eq_neg_pathPairHom`); and it sends the
  class of `τ` to the class of `depth ∘ τ`.
* On the interior, the generator at `x` is the local orientation selected by the depth
  coordinate, `TauCeti.localOrientationOfCoordinate`, on any open set containing `x`: the sign
  is `+1`. Both are minus the class of a path crossing `x` upwards
  (`TauCeti.coe_localOrientationOfCoordinate_eq_neg_pathPairHom`).

The sign convention is thus that of Tau Ceti's local orientations of `ℝ`, as in Tau Ceti's
`AddCircle.intFundamentalClass_toHomologicalOrientation_orientation`, whose proof reads the
smooth orientation of a circle against the class of an increasing path in the same way.

## Main results

In the namespace `SymplecticGeometry.EuclideanHalfSpace`:

* `coe_localOrientationEquiv_toHomologicalOrientation_eq_neg_pathPairHom`: read in `[0, ε)`, the
  local orientation at `x` is minus the class of a path of increasing depth through `x`.
* `toHomologicalOrientation_apply_eq_localOrientationOfCoordinate`: on the interior, it is the
  local orientation of the depth coordinate.

The facts about the depth that the proofs use, that it is an open embedding on the interior of
`[0, ε)` and preserves orientation there, are in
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

/-- **The local orientations of `[0, ε)`, on paths.** Orient the interior of `[0, ε)` by the
restriction of its standard orientation, and let `x` be an interior point. Read in the local
homology of `[0, ε)` through the inclusion of the interior, the local orientation at `x` of the
homological orientation of this orientation is minus the class in `H₁([0, ε), [0, ε) ∖ {x}; ℤ)`
of any path `τ` of `[0, ε)` with `τ 0 < x < τ 1` in depth. -/
theorem coe_localOrientationEquiv_toHomologicalOrientation_eq_neg_pathPairHom {ε : ℝ}
    (x : (𝓡∂ 1).interior (normalIioOpens ε)) (τ : C(I, normalIioOpens ε))
    (h₀ : (τ 0 : EuclideanHalfSpace 1).val 0 <
      ((x : normalIioOpens ε) : EuclideanHalfSpace 1).val 0)
    (h₁ : ((x : normalIioOpens ε) : EuclideanHalfSpace 1).val 0 <
      (τ 1 : EuclideanHalfSpace 1).val 0) :
    (((𝓡∂ 1).isOpenEmbedding_subtypeVal_interior _).localOrientationEquiv x 1
        (((normalIioOpensOrientation ε).restrict
          ((𝓡∂ 1).interiorOpens (normalIioOpens ε))).toInterior.toHomologicalOrientation
          (by simp) x)).val =
      -TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of (normalIioOpens ε)) (B := {(x : normalIioOpens ε)}ᶜ) τ
          (fun h ↦ h₀.ne (congrArg (fun s : normalIioOpens ε ↦
            (s : EuclideanHalfSpace 1).val 0) h))
          (fun h ↦ h₁.ne' (congrArg (fun s : normalIioOpens ε ↦
            (s : EuclideanHalfSpace 1).val 0) h)))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
        (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1) := by
  set R := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hι := (𝓡∂ 1).isOpenEmbedding_subtypeVal_interior (normalIioOpens ε)
  -- The depth of `[0, ε)`, an injective map.
  set d : C(normalIioOpens ε, ℝ) :=
    ⟨fun s ↦ (s : EuclideanHalfSpace 1).val 0, by fun_prop⟩
  have hd : d ⁻¹' {d x} ⊆ {(x : normalIioOpens ε)} := fun s hs ↦ by
    refine Subtype.ext <| Subtype.ext ?_
    ext i
    fin_cases i
    simpa [d] using hs
  set G := localHomologyIsoOfIsOpenEmbedding R hι x 1
  set F := localHomologyIsoOfIsOpenEmbedding R
    (isOpenEmbedding_interior_opens_val_zero _) x 1
  -- After the inclusion of the interior, the depth is an open embedding, so the map it induces
  -- on local homology at `x` is injective.
  have key : G.hom ≫ localHomologyMap R d hd 1 = F.hom := by
    rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyMap_comp,
      localHomologyIsoOfIsOpenEmbedding_hom]
    exact localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ rfl) _ 1
  have hinj : Function.Injective (localHomologyMap R d hd 1) := by
    rw [(Iso.eq_inv_comp _).2 key]
    exact (ModuleCat.mono_iff_injective _).1 inferInstance
  apply hinj
  rw [Topology.IsOpenEmbedding.coe_localOrientationEquiv, ← ConcreteCategory.comp_apply, key,
    map_neg, ← ConcreteCategory.comp_apply,
    singularHomologyMap_pathPairHom_localHomologyMap, localHomologyIsoOfIsOpenEmbedding_hom,
    TauCeti.Manifold.Orientation.localHomologyMap_toHomologicalOrientation _
      (by simp : finrank ℝ ℝ = 0 + 1) _ _
      (isOrientationPreservingAt_interior_normalIioOpens_val_zero x),
    TauCeti.Manifold.Orientation.real_eq_model,
    TauCeti.Manifold.Orientation.toHomologicalOrientation_model_apply]
  -- Tau Ceti states the path class as `(cubeRelClass _ ≫ _).hom (ULift.up 1)`.
  have h := coe_localOrientationOfOrientedChart_refl_eq_neg_pathPairHom (d.comp τ) h₀ h₁
  rw [ConcreteCategory.comp_apply,
    show (ULift.up 1 : ULift.{0} ℤ) = 1 from ULift.eq_one_iff.2 (ULift.down_up _)] at h
  -- `h` and the goal differ only by the beta reduction of `(fun _ ↦ ℝ) 0`, so `exact` and not
  -- `rw`.
  exact h

/-- **The local orientations of `[0, ε)` are those of the depth coordinate.** Orient the interior
of `[0, ε)` by the restriction of its standard orientation. At an interior point `x`, the local
orientation of the homological orientation of this orientation is the local orientation selected
by the depth `s ↦ s 0`, as a coordinate on any open set `W` of the interior containing `x`. -/
theorem toHomologicalOrientation_apply_eq_localOrientationOfCoordinate {ε : ℝ}
    {W : Set ((𝓡∂ 1).interior (normalIioOpens ε))} (hW : IsOpen W)
    {x : (𝓡∂ 1).interior (normalIioOpens ε)} (hx : x ∈ W) :
    ((normalIioOpensOrientation ε).restrict
        ((𝓡∂ 1).interiorOpens (normalIioOpens ε))).toInterior.toHomologicalOrientation
        (by simp) x =
      localOrientationOfCoordinate finrank_euclideanSpace_fin hW
        (isOpenEmbedding_interior_opens_val_zero _).continuous.continuousOn
        (isOpenEmbedding_interior_opens_val_zero _).injective.injOn hx := by
  have hg : IsOpenEmbedding (W.domRestrict fun s : (𝓡∂ 1).interior (normalIioOpens ε) ↦
      ((s : normalIioOpens ε) : EuclideanHalfSpace 1).val 0) :=
    (isOpenEmbedding_interior_opens_val_zero _).comp hW.isOpenEmbedding_subtypeVal
  -- A path in `W` crossing `x` upwards in depth.
  obtain ⟨γ, hγ, hγx⟩ := hg.exists_path_forall_lt_and_lt isCompact_singleton
    isPreconnected_singleton (Set.singleton_nonempty x) (Set.singleton_subset_iff.2 hx)
  obtain ⟨h₀, h₁⟩ := hγx x rfl
  have hι := (𝓡∂ 1).isOpenEmbedding_subtypeVal_interior (normalIioOpens ε)
  apply (hι.localOrientationEquiv x 1).injective
  apply Subtype.ext
  rw [coe_localOrientationEquiv_toHomologicalOrientation_eq_neg_pathPairHom x
      (ContinuousMap.comp ⟨Subtype.val, continuous_subtypeVal⟩ γ) h₀ h₁,
    Topology.IsOpenEmbedding.coe_localOrientationEquiv,
    coe_localOrientationOfCoordinate_eq_neg_pathPairHom finrank_euclideanSpace_fin hW _ _ hx γ hγ
      h₀ h₁, map_neg, localHomologyIsoOfIsOpenEmbedding_hom, ConcreteCategory.comp_apply,
    show (ULift.up 1 : ULift.{0} ℤ) = 1 from ULift.eq_one_iff.2 (ULift.down_up _)]
  conv_rhs => rw [← ConcreteCategory.comp_apply, singularHomologyMap_pathPairHom_localHomologyMap]

end SymplecticGeometry.EuclideanHalfSpace

end
