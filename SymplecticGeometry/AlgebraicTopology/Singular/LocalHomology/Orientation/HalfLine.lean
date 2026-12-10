/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Boundary.Interior
public import SymplecticGeometry.Geometry.Manifold.Instances.HalfLine.Orientation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coordinate
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Path
import TauCeti.Topology.Path.RealCoordinate

/-!
# The local orientations of the standard orientation of an initial segment of the half-line

The initial segment `[0, ε)` of the half-line, Tau Ceti's
`TauCeti.EuclideanHalfSpace.normalIioOpens ε`, carries the standard orientation
`SymplecticGeometry.EuclideanHalfSpace.normalIioOpensOrientation ε`. Its interior, the points of
positive depth (`TauCeti.EuclideanHalfSpace.mem_interior_normalIioOpens_iff`), is a manifold
without boundary modelled on `ℝ¹` (Tau Ceti's charted interior), oriented by the restriction of
this orientation carried there by `TauCeti.Manifold.Orientation.toInterior`; so Tau Ceti's
`TauCeti.Manifold.Orientation.toHomologicalOrientation` gives a generator of the local homology of
the interior at each of its points, and, through the inclusion of the interior, an open embedding,
a generator of `H₁([0, ε), [0, ε) ∖ {x}; ℤ)`.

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

* `TauCeti.EuclideanHalfSpace.mem_interior_normalIioOpens_iff`: the interior of `[0, ε)` consists
  of its points of positive depth.
* `TauCeti.EuclideanHalfSpace.isOpenEmbedding_interior_normalIioOpens_val_zero`: the depth is an
  open embedding of the interior of `[0, ε)` into `ℝ`.
* `TauCeti.Manifold.Orientation.toHomologicalOrientation_real_apply`: the local orientations of
  the standard orientation of `ℝ` are those selected by the identity chart.

In the namespace `SymplecticGeometry.EuclideanHalfSpace`:

* `isOrientationPreservingAt_interior_normalIioOpens_val_zero`: the depth preserves orientation
  on the interior of `[0, ε)`.
* `coe_localOrientationEquiv_toHomologicalOrientation_eq_neg_pathPairHom`: read in `[0, ε)`, the
  local orientation at `x` is minus the class of a path of increasing depth through `x`.
* `toHomologicalOrientation_apply_eq_localOrientationOfCoordinate`: on the interior, it is the
  local orientation of the depth coordinate.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3 (local orientations).
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218, 2013,
  Chapter 15 (orientations).
-/

public section

noncomputable section

open CategoryTheory Manifold Module Topology unitInterval

namespace TauCeti.EuclideanHalfSpace

/-- The interior of the initial segment `[0, ε)` of the half-line consists of its points of
positive depth. -/
theorem mem_interior_normalIioOpens_iff {ε : ℝ} (x : normalIioOpens ε) :
    x ∈ (𝓡∂ 1).interior (normalIioOpens ε) ↔ 0 < (x : EuclideanHalfSpace 1).val 0 := by
  rw [ModelWithCorners.interior_open, Set.mem_preimage]
  simp [ModelWithCorners.interior, ModelWithCorners.IsInteriorPoint,
    interior_range_modelWithCornersEuclideanHalfSpace]

/-- The depth `s ↦ s 0` is an open embedding of the interior of `[0, ε)`, Tau Ceti's charted
interior, into `ℝ`. -/
theorem isOpenEmbedding_interior_normalIioOpens_val_zero (ε : ℝ) :
    IsOpenEmbedding fun s : (𝓡∂ 1).interior (normalIioOpens ε) ↦
      ((s : normalIioOpens ε) : EuclideanHalfSpace 1).val 0 := by
  -- The depth is the interval reading `homeomorphNormalIioOpens ε`, an injective map.
  have h : (fun s : (𝓡∂ 1).interior (normalIioOpens ε) ↦
      ((s : normalIioOpens ε) : EuclideanHalfSpace 1).val 0) =
      Subtype.val ∘ homeomorphNormalIioOpens ε ∘ Subtype.val := by
    funext s
    simp
  rw [h]
  exact (continuous_subtypeVal.comp ((homeomorphNormalIioOpens ε).continuous.comp
    continuous_subtypeVal)).isOpenEmbedding_of_injective (E := EuclideanSpace ℝ (Fin 1))
    (F := ℝ) (Subtype.val_injective.comp ((homeomorphNormalIioOpens ε).injective.comp
      Subtype.val_injective)) (by simp)

end TauCeti.EuclideanHalfSpace

namespace TauCeti.Manifold.Orientation

/-- The local orientation at `y` of the standard orientation of `ℝ` is the one selected by the
identity chart and the orientation of `ℝ` in which `1` is positive. -/
theorem toHomologicalOrientation_real_apply (y : ℝ) :
    real.toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1) y =
      (OpenPartialHomeomorph.refl ℝ).localOrientationOfOrientedChart
        (OpenPartialHomeomorph.mem_refl_source y) (Basis.singleton (Fin 1) ℝ).orientation
        (by simp) := by
  rw [toHomologicalOrientation_apply, localOrientationOfManifoldOrientation_eq,
    orientationAt_real]
  simp only [chartAt_self_eq]

end TauCeti.Manifold.Orientation

namespace SymplecticGeometry.EuclideanHalfSpace

open TauCeti TauCeti.EuclideanHalfSpace

/-- The depth `s ↦ s 0` of the interior of `[0, ε)` preserves orientation at every point, from the
restriction of the standard orientation of `[0, ε)`, carried to Tau Ceti's charted interior, to
the standard orientation of `ℝ`. -/
theorem isOrientationPreservingAt_interior_normalIioOpens_val_zero {ε : ℝ}
    (x : (𝓡∂ 1).interior (normalIioOpens ε)) :
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      ((normalIioOpensOrientation ε).restrict
        ((𝓡∂ 1).interiorOpens (normalIioOpens ε))).toInterior
      TauCeti.Manifold.Orientation.real
      (fun s : (𝓡∂ 1).interior (normalIioOpens ε) ↦
        ((s : normalIioOpens ε) : EuclideanHalfSpace 1).val 0) x := by
  have h := ((isOrientationPreservingAt_normalIioOpens_val_zero _).comp
    (TauCeti.Manifold.Orientation.isOrientationPreservingAt_restrict _ _ _)).comp
    (TauCeti.Manifold.Orientation.isOrientationPreservingAt_interiorOpensDiffeomorph_symm
      ((normalIioOpensOrientation ε).restrict ((𝓡∂ 1).interiorOpens (normalIioOpens ε))) 1 x)
  convert h using 1
  funext s
  simp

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
    (((𝓡∂ 1).isOpen_interior one_ne_zero).isOpenEmbedding_subtypeVal.localOrientationEquiv x 1
        (((normalIioOpensOrientation ε).restrict
          ((𝓡∂ 1).interiorOpens (normalIioOpens ε))).toInterior.toHomologicalOrientation
          (by simp) x)).val =
      -(cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of (normalIioOpens ε)) (B := {(x : normalIioOpens ε)}ᶜ) τ
          (fun h ↦ h₀.ne (congrArg (fun s : normalIioOpens ε ↦
            (s : EuclideanHalfSpace 1).val 0) h))
          (fun h ↦ h₁.ne' (congrArg (fun s : normalIioOpens ε ↦
            (s : EuclideanHalfSpace 1).val 0) h))) _ 1).hom (ULift.up 1) := by
  set R := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hι := ((𝓡∂ 1).isOpen_interior (M := normalIioOpens ε) one_ne_zero).isOpenEmbedding_subtypeVal
  -- The depth of `[0, ε)`, through the interval reading.
  set d : C(normalIioOpens ε, ℝ) :=
    ⟨fun s ↦ (s : EuclideanHalfSpace 1).val 0, by fun_prop⟩
  have hd : d ⁻¹' {d x} ⊆ {(x : normalIioOpens ε)} := fun s hs ↦
    (homeomorphNormalIioOpens ε).injective (Subtype.ext (by simpa [d] using hs))
  set G := localHomologyIsoOfIsOpenEmbedding R hι x 1
  set F := localHomologyIsoOfIsOpenEmbedding R
    (isOpenEmbedding_interior_normalIioOpens_val_zero ε) x 1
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
    map_neg, ← ConcreteCategory.comp_apply, Category.assoc,
    singularHomologyMap_pathPairHom_localHomologyMap, localHomologyIsoOfIsOpenEmbedding_hom,
    TauCeti.Manifold.Orientation.localHomologyMap_toHomologicalOrientation _
      (by simp : finrank ℝ ℝ = 0 + 1) _ _
      (isOrientationPreservingAt_interior_normalIioOpens_val_zero x),
    TauCeti.Manifold.Orientation.toHomologicalOrientation_real_apply]
  exact coe_localOrientationOfOrientedChart_refl_eq_neg_pathPairHom (d.comp τ) h₀ h₁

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
        (isOpenEmbedding_interior_normalIioOpens_val_zero ε).continuous.continuousOn
        (isOpenEmbedding_interior_normalIioOpens_val_zero ε).injective.injOn hx := by
  have hg : IsOpenEmbedding (W.domRestrict fun s : (𝓡∂ 1).interior (normalIioOpens ε) ↦
      ((s : normalIioOpens ε) : EuclideanHalfSpace 1).val 0) :=
    (isOpenEmbedding_interior_normalIioOpens_val_zero ε).comp hW.isOpenEmbedding_subtypeVal
  -- A path in `W` crossing `x` upwards in depth.
  obtain ⟨γ, hγ, hγx⟩ := hg.exists_path_forall_lt_and_lt isCompact_singleton
    isPreconnected_singleton (Set.singleton_nonempty x) (Set.singleton_subset_iff.2 hx)
  obtain ⟨h₀, h₁⟩ := hγx x rfl
  have hι := ((𝓡∂ 1).isOpen_interior (M := normalIioOpens ε) one_ne_zero).isOpenEmbedding_subtypeVal
  apply (hι.localOrientationEquiv x 1).injective
  apply Subtype.ext
  rw [coe_localOrientationEquiv_toHomologicalOrientation_eq_neg_pathPairHom x
      (ContinuousMap.comp ⟨Subtype.val, continuous_subtypeVal⟩ γ) h₀ h₁,
    Topology.IsOpenEmbedding.coe_localOrientationEquiv,
    coe_localOrientationOfCoordinate_eq_neg_pathPairHom finrank_euclideanSpace_fin hW _ _ hx γ hγ
      h₀ h₁, map_neg, localHomologyIsoOfIsOpenEmbedding_hom, ← ConcreteCategory.comp_apply,
    Category.assoc, singularHomologyMap_pathPairHom_localHomologyMap]

end SymplecticGeometry.EuclideanHalfSpace

end
