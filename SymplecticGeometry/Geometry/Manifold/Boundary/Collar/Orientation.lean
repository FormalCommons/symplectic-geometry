/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Orientation
public import SymplecticGeometry.Geometry.Manifold.Boundary.Charts
public import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Interior
public import SymplecticGeometry.Geometry.Manifold.Boundary.Interior
public import SymplecticGeometry.Geometry.Manifold.Instances.HalfLine.Orientation

/-!
# The orientation sign of a smooth collar

Let `M` be a manifold modelled on the half-space `𝓡∂ (n + 1)`, oriented by `o`, and let
`c : ∂M × [0, 1) → M` be a smooth collar (`TauCeti.SmoothCollar`). Orient `∂M` by Tau Ceti's
induced orientation `boundaryOrientation o`, with the outward vector first, the depth parameter
`[0, 1)` by Tau Ceti's standard orientation `TauCeti.normalIioOrientation`, and `∂M × [0, 1)` by
their product, with the boundary directions first. Tau Ceti shows that `c` preserves orientation
for `n` odd and reverses it for `n` even
(`TauCeti.SmoothCollar.isOrientationPreservingAt_boundaryOrientation_prod`,
`TauCeti.SmoothCollar.isOrientationReversingAt_boundaryOrientation_prod`). This file states this
as the orientation sign `(-1) ^ (n + 1)`, and carries it to the collar on positive depth between
the boundaryless models.

The library's orientation `SymplecticGeometry.EuclideanHalfSpace.normalIioOpensOrientation ε` of
`[0, ε)` is Tau Ceti's at `ε = 1` (`normalIioOpensOrientation_one`).

## Main results

* `SymplecticGeometry.EuclideanHalfSpace.normalIioOpensOrientation_one`: the library's standard
  orientation of `[0, 1)` is `TauCeti.normalIioOrientation`.
* `TauCeti.SmoothCollar.orientationSign_eq_neg_one_pow`: the orientation sign of a collar is
  `(-1) ^ (n + 1)`.
* `TauCeti.SmoothCollar.orientationSign_interiorMap`: the collar on positive depth, as a map
  `c.interiorMap` between the boundaryless models (`Boundary/Collar/Interior.lean`), has the
  same sign `(-1) ^ (n + 1)`, for the orientations of the charted interiors carried by
  `TauCeti.Manifold.Orientation.toInterior`. The inclusions of the charted interiors preserve
  orientation (`TauCeti.Manifold.Orientation.isOrientationPreservingAt_subtypeVal_toInterior`),
  so its sign is that of the collar.

## References

* [John M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Springer GTM 218,
  2013, Chapter 15 (the induced orientation on the boundary, and product orientations).
* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 4, §6 (collars).
-/

public section

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

/-- The library's standard orientation of `[0, ε)`, at `ε = 1`, is Tau Ceti's standard orientation
of the depth parameter of a collar. -/
theorem SymplecticGeometry.EuclideanHalfSpace.normalIioOpensOrientation_one :
    normalIioOpensOrientation 1 = TauCeti.normalIioOrientation := by
  rw [normalIioOpensOrientation_def, halfLineOrientation_def, TauCeti.normalIioOrientation_def]

namespace TauCeti

namespace SmoothCollar

open _root_.TauCeti.EuclideanHalfSpace SymplecticGeometry.EuclideanHalfSpace

variable {n : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] (c : SmoothCollar n k M)
  [IsManifold (𝓡∂ (n + 1)) 1 M] (o : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1)))

/-- **The orientation sign of a smooth collar.** Orient `∂M` by the outward-first boundary
orientation of `o`, `[0, 1)` by its standard orientation, and `∂M × [0, 1)` by their product,
with the boundary directions first. Then a `C^k` smooth collar `c`, `k ≠ 0`, has orientation sign
`(-1) ^ (n + 1)` at every point. -/
theorem orientationSign_eq_neg_one_pow (hk : k ≠ 0)
    (q : (𝓡∂ (n + 1)).boundary M × normalIioOpens 1) :
    Manifold.Orientation.orientationSign
      ((boundaryOrientation o).prod normalIioOrientation) o c q = (-1) ^ (n + 1) := by
  have hk1 := ENat.one_le_iff_ne_zero_withTop.2 hk
  rcases Nat.even_or_odd n with hn | hn
  · rw [Manifold.Orientation.orientationSign_of_isOrientationReversingAt
      (c.isOrientationReversingAt_boundaryOrientation_prod hk1 o hn q), hn.add_one.neg_one_pow]
  · rw [Manifold.Orientation.orientationSign_of_isOrientationPreservingAt
      (c.isOrientationPreservingAt_boundaryOrientation_prod hk1 o hn q), hn.add_one.neg_one_pow]

open Manifold.Orientation in
/-- **The orientation sign of a collar between the boundaryless models.** Orient the charted
interior of `M` by the restriction of `o`, and the charted interior of `[0, 1)` by the
restriction of its standard orientation, each carried by `toInterior`. Then the collar on
positive depth `c.interiorMap`, `k ≠ 0`, has orientation sign `(-1) ^ (n + 1)` at every point,
from the product of the boundary orientation and the orientation of the interior of `[0, 1)`. -/
theorem orientationSign_interiorMap (hk : k ≠ 0)
    (p : (𝓡∂ (n + 1)).boundary M × (𝓡∂ 1).interior (normalIioOpens 1)) :
    orientationSign ((boundaryOrientation o).prod (normalIioOrientation.restrict
        ((𝓡∂ 1).interiorOpens (normalIioOpens 1))).toInterior)
      (o.restrict ((𝓡∂ (n + 1)).interiorOpens M)).toInterior c.interiorMap p =
      (-1) ^ (n + 1) := by
  -- The inclusions of the interiors preserve orientation, so the sign is that of
  -- `Subtype.val ∘ c.interiorMap = c ∘ Prod.map id Subtype.val`, which is the sign of `c`.
  have h := orientationSign_comp (o := (boundaryOrientation o).prod
      (normalIioOrientation.restrict ((𝓡∂ 1).interiorOpens (normalIioOpens 1))).toInterior)
    (o' := (o.restrict ((𝓡∂ (n + 1)).interiorOpens M)).toInterior) (o'' := o)
    ((ModelWithCorners.contMDiff_subtypeVal_interior (𝓡∂ (n + 1)) (n := 1) _).mdifferentiableAt
      one_ne_zero)
    ((c.contMDiff_interiorMap p).mdifferentiableAt hk)
  rw [orientationSign_of_isOrientationPreservingAt
    (isOrientationPreservingAt_subtypeVal_toInterior _ _), one_mul,
    subtypeVal_comp_interiorMap] at h
  rw [← h, orientationSign_comp (o' := (boundaryOrientation o).prod normalIioOrientation)
    ((c.contMDiff _).mdifferentiableAt hk)
    (mdifferentiableAt_id.prodMap
      ((ModelWithCorners.contMDiff_subtypeVal_interior (𝓡∂ 1) (n := 1) _).mdifferentiableAt
        one_ne_zero)),
    orientationSign_of_isOrientationPreservingAt
      ((isOrientationPreservingAt_id _ _).prodMap
        (isOrientationPreservingAt_subtypeVal_toInterior _ _)),
    mul_one, c.orientationSign_eq_neg_one_pow o hk]

end SmoothCollar

end TauCeti
