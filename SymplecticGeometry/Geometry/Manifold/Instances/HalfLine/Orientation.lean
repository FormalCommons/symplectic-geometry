/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.Boundary.Collar.Local
public import TauCeti.Geometry.Manifold.Boundary.Collar.Orientation
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
import SymplecticGeometry.Geometry.Manifold.Orientation.OpenSubset

/-!
# The orientation of the half-line and of its initial segments

Orient the half-line `EuclideanHalfSpace 1` by the standard basis of `ℝ¹`, as a constant
orientation of the model (`TauCeti.Manifold.Orientation.model`), named
`SymplecticGeometry.EuclideanHalfSpace.halfLineOrientation`, and `ℝ` by its standard
orientation `TauCeti.Manifold.Orientation.real`. This file shows that the coordinate `t ↦ t 0`
preserves orientation at every point, the boundary point `0` included: its derivative is the
projection `EuclideanSpace.proj 0`, which sends the standard basis vector of `ℝ¹` to `1`.

The open initial segment `[0, 1)` of the half-line, Tau Ceti's
`TauCeti.EuclideanHalfSpace.normalIioOpens 1`, carries Tau Ceti's standard orientation
`TauCeti.normalIioOrientation`, the restriction of this one. The file shows that the coordinate
preserves orientation there too, and on the interior of `[0, 1)`, as Tau Ceti's charted interior,
oriented by the orientation that `TauCeti.normalIioOrientation` induces there
(`TauCeti.Manifold.Orientation.interior`).

## Main definitions

* `SymplecticGeometry.EuclideanHalfSpace.halfLineOrientation`: the standard orientation of the
  one-dimensional half-space model.

## Main results

* `SymplecticGeometry.EuclideanHalfSpace.isOrientationPreservingAt_val_zero`: the coordinate of
  the half-line preserves orientation, to the standard orientation of `ℝ`.
* `SymplecticGeometry.EuclideanHalfSpace.isOrientationPreservingAt_normalIioOpens_val_zero`: the
  coordinate `t ↦ t 0` of `[0, 1)` preserves orientation, from `TauCeti.normalIioOrientation` to
  the standard orientation of `ℝ`, by restricting
  `SymplecticGeometry.EuclideanHalfSpace.isOrientationPreservingAt_val_zero`.
* `SymplecticGeometry.EuclideanHalfSpace.isOrientationPreservingAt_interior_normalIioOpens_val_zero`
  : the same on the interior of `[0, 1)`.

## References

* [John M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Springer GTM 218,
  2013, Chapter 15 (orientations, and the orientation of an open subset).
-/

public section

open Manifold

namespace SymplecticGeometry.EuclideanHalfSpace

open TauCeti TauCeti.EuclideanHalfSpace

/-- The standard orientation of the half-line `EuclideanHalfSpace 1`: the constant orientation of
the model in which the standard basis vector of `ℝ¹` is positive. -/
noncomputable def halfLineOrientation :
    Manifold.Orientation (𝓡∂ 1) (EuclideanHalfSpace 1) (Fin 1) :=
  Manifold.Orientation.model (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation (by simp)

theorem halfLineOrientation_def :
    halfLineOrientation =
      Manifold.Orientation.model (I := 𝓡∂ 1)
        (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation (by simp) :=
  (rfl)

/-- At every point, the standard orientation of the half-line is that of the standard basis. -/
@[simp]
theorem orientationAt_halfLineOrientation (t : EuclideanHalfSpace 1) :
    halfLineOrientation.orientationAt t =
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation := by
  rw [halfLineOrientation_def, Manifold.Orientation.orientationAt_model]

/-- The coordinate `s ↦ s 0` of the one-dimensional half-space model preserves orientation at
every point, from the orientation of its standard basis to the standard orientation of `ℝ`. -/
theorem isOrientationPreservingAt_val_zero (t : EuclideanHalfSpace 1) :
    Manifold.Orientation.IsOrientationPreservingAt halfLineOrientation
      Manifold.Orientation.real (fun s : EuclideanHalfSpace 1 ↦ s.val 0) t := by
  have hf : EuclideanSpace.proj (0 : Fin 1) ∘ (𝓡∂ 1) = fun s : EuclideanHalfSpace 1 ↦ s.val 0 := by
    funext s
    simp [modelWithCornersEuclideanHalfSpace_apply]
  have hp := (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).mdifferentiableAt
    (x := (𝓡∂ 1) t)
  have hm : mfderiv (𝓡∂ 1) 𝓘(ℝ) (EuclideanSpace.proj (0 : Fin 1) ∘ (𝓡∂ 1)) t =
      EuclideanSpace.proj 0 := by
    rw [mfderiv_comp _ hp (𝓡∂ 1).hasMFDerivAt.mdifferentiableAt, (𝓡∂ 1).hasMFDerivAt.mfderiv,
      ContinuousLinearMap.mfderiv_eq]
    exact ContinuousLinearMap.comp_id _
  rw [← hf]
  refine (Manifold.Orientation.isOrientationPreservingAt_iff_of_basis
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (Module.Basis.singleton (Fin 1) ℝ)
    (fun i ↦ ?_)).2 (iff_of_true ?_ ?_)
  · rw [hm]
    fin_cases i
    have h : EuclideanSpace.proj (0 : Fin 1) ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis 0) =
        Module.Basis.singleton (Fin 1) ℝ 0 := by
      simp
    -- This is `h`, with the tangent spaces read as `EuclideanSpace ℝ (Fin 1)` and `ℝ`.
    exact h
  · exact (orientationAt_halfLineOrientation _).symm
  · exact (Manifold.Orientation.orientationAt_real _).symm

/-- The coordinate `t ↦ t 0` of `[0, 1)` preserves orientation at every point, from Tau Ceti's
standard orientation `TauCeti.normalIioOrientation` of `[0, 1)` to the standard orientation of
`ℝ`. -/
theorem isOrientationPreservingAt_normalIioOpens_val_zero (t : normalIioOpens 1) :
    Manifold.Orientation.IsOrientationPreservingAt normalIioOrientation
      Manifold.Orientation.real (fun s : normalIioOpens 1 ↦ (s : EuclideanHalfSpace 1).val 0)
      t := by
  rw [normalIioOrientation_def, ← halfLineOrientation_def]
  exact (isOrientationPreservingAt_val_zero t).comp
    (Manifold.Orientation.isOrientationPreservingAt_restrict _ _ t)

/-- The coordinate `s ↦ s 0` of the interior of `[0, 1)` preserves orientation at every point, from
the orientation that Tau Ceti's standard orientation `TauCeti.normalIioOrientation` of `[0, 1)`
induces on Tau Ceti's charted interior to the standard orientation of `ℝ`. -/
theorem isOrientationPreservingAt_interior_normalIioOpens_val_zero
    (x : (𝓡∂ 1).interior (normalIioOpens 1)) :
    Manifold.Orientation.IsOrientationPreservingAt normalIioOrientation.interior
      Manifold.Orientation.real
      (fun s : (𝓡∂ 1).interior (normalIioOpens 1) ↦
        ((s : normalIioOpens 1) : EuclideanHalfSpace 1).val 0) x :=
  (isOrientationPreservingAt_normalIioOpens_val_zero _).comp
    (Manifold.Orientation.isOrientationPreservingAt_interior _ x)

end SymplecticGeometry.EuclideanHalfSpace

end
