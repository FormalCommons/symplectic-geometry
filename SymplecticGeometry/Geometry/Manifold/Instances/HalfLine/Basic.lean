/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Boundary.Collar.Local
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import SymplecticGeometry.Geometry.Manifold.Boundary.Interior
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# The coordinate of the half-line

The half-line `EuclideanHalfSpace 1` is the set of points `t` of `ℝ¹` with `0 ≤ t 0`. This file
shows that its coordinate `t ↦ t 0`, a map to `ℝ`, is an immersion at every point, the boundary
point `0` included, and a local diffeomorphism at every point where it is positive, also on each
open subset of the half-line. The first two proofs identify `ℝ¹` with `ℝ` by Mathlib's
`PiLp.equivOfUnique`; the third composes the second with the inclusion of the open subset.

The interior of an open subset of the half-line consists of its points of positive coordinate. On
the interior of the initial segment `[0, ε)`, Tau Ceti's
`TauCeti.EuclideanHalfSpace.normalIioOpens ε` with its charted interior, the coordinate is an
injective local diffeomorphism, hence an open embedding into `ℝ`.

That the coordinate preserves orientation is in
`SymplecticGeometry.Geometry.Manifold.Instances.HalfLine.Orientation`.

## Main results

* `TauCeti.EuclideanHalfSpace.isImmersionAt_val_zero`: the coordinate of the half-line is an
  immersion into `ℝ`, the boundary point included.
* `TauCeti.EuclideanHalfSpace.isLocalDiffeomorphAt_val_zero`: the coordinate of the half-line is a
  local diffeomorphism to `ℝ` where it is positive.
* `TauCeti.EuclideanHalfSpace.isLocalDiffeomorphAt_opens_val_zero`: the same on an open subset
  of the half-line.
* `TauCeti.EuclideanHalfSpace.mem_interior_opens_iff`: the interior of an open subset of the
  half-line consists of its points of positive coordinate.
* `TauCeti.EuclideanHalfSpace.isOpenEmbedding_interior_normalIioOpens_val_zero`: the coordinate
  is an open embedding of the interior of `[0, ε)` into `ℝ`.
-/

public section

open Manifold Topology

namespace TauCeti.EuclideanHalfSpace

variable {n : WithTop ℕ∞}

/-- The coordinate `t ↦ t 0` of the half-line is a `C^n` immersion into `ℝ` at every point, the
boundary point `0` included. -/
theorem isImmersionAt_val_zero (t : EuclideanHalfSpace 1) :
    IsImmersionAt (𝓡∂ 1) 𝓘(ℝ) n (fun s : EuclideanHalfSpace 1 ↦ s.val 0) t := by
  refine (IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt (F := PUnit.{1})
    (by fun_prop) ((ContinuousLinearEquiv.prodUnique ℝ _ _).trans
      (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ)) ?_).isImmersionAt
  intro u hu
  have h0 : 0 ≤ u 0 := by
    have := (extChartAt_target_subset_range (I := 𝓡∂ 1) t) hu
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  simp [modelWithCornersEuclideanHalfSpace_symm_apply_of_le h0]

/-- The coordinate `t ↦ t 0` of the half-line `EuclideanHalfSpace 1` is a `C^n` local
diffeomorphism to `ℝ` at every point where it is positive. -/
theorem isLocalDiffeomorphAt_val_zero {t : EuclideanHalfSpace 1} (ht : 0 < t.val 0) :
    IsLocalDiffeomorphAt (𝓡∂ 1) 𝓘(ℝ) n (fun s : EuclideanHalfSpace 1 ↦ s.val 0) t := by
  have h := ((𝓡∂ 1).isLocalDiffeomorphAt_coe (n := n) (x := t) (by
    rwa [interior_range_modelWithCornersEuclideanHalfSpace])).comp
    (hg := (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).isLocalDiffeomorph ((𝓡∂ 1) t))
  convert h using 1
  funext s
  simp

/-- On an open subset `U` of the half-line, the coordinate `t ↦ t 0` is a `C^n` local
diffeomorphism to `ℝ` at every point where it is positive. -/
theorem isLocalDiffeomorphAt_opens_val_zero {U : TopologicalSpace.Opens (EuclideanHalfSpace 1)}
    {t : U} (ht : 0 < (t : EuclideanHalfSpace 1).val 0) :
    IsLocalDiffeomorphAt (𝓡∂ 1) 𝓘(ℝ) n (fun s : U ↦ (s : EuclideanHalfSpace 1).val 0) t :=
  (isLocalDiffeomorph_subtype_val t).comp (hg := isLocalDiffeomorphAt_val_zero ht)

/-- A point of an open subset `U` of the half-line lies in the interior of `U` exactly when its
coordinate is positive. -/
theorem mem_interior_opens_iff {U : TopologicalSpace.Opens (EuclideanHalfSpace 1)} (x : U) :
    x ∈ (𝓡∂ 1).interior U ↔ 0 < (x : EuclideanHalfSpace 1).val 0 := by
  rw [ModelWithCorners.interior_open, Set.mem_preimage]
  simp [ModelWithCorners.interior, ModelWithCorners.IsInteriorPoint,
    interior_range_modelWithCornersEuclideanHalfSpace]

/-- The coordinate `s ↦ s 0` is an open embedding of the interior of `[0, ε)`, Tau Ceti's charted
interior, into `ℝ`. -/
theorem isOpenEmbedding_interior_normalIioOpens_val_zero (ε : ℝ) :
    IsOpenEmbedding fun s : (𝓡∂ 1).interior (normalIioOpens ε) ↦
      ((s : normalIioOpens ε) : EuclideanHalfSpace 1).val 0 := by
  refine IsLocalHomeomorph.isOpenEmbedding_of_injective
    (IsLocalDiffeomorph.isLocalHomeomorph (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) (J := 𝓘(ℝ))
      (n := 1) fun s ↦ ?_)
    ((Function.LeftInverse.injective normalRay_normalCoord).comp
      (Subtype.val_injective.comp Subtype.val_injective))
  exact (ModelWithCorners.isLocalDiffeomorph_subtypeVal_interior' s).comp
    (hg := isLocalDiffeomorphAt_opens_val_zero ((mem_interior_opens_iff _).1 s.property))

end TauCeti.EuclideanHalfSpace

end
