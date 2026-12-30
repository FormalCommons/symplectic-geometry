/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.GluingChart
import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.Remarking
import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.Regluing
import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.GluingCoordinates

/-!
# The gluing condition for the genus-zero chart

For `1 ≤ r`, the genus-zero chart `SymplecticGeometry.StableCurve.genusZeroChart r`, the universal
curve over `Moduli (Fin 2 ⊕ Fin r)`, satisfies the gluing condition
`SymplecticGeometry.CurveChart.IsGluingChart`: it has a remarking at every point of its base
(`StableCurve.nonempty_remarking_genusZeroChart`, from `GenusZeroChart/Remarking.lean`), a
regluing at every point of its base in all Möbius coordinates
(`StableCurve.nonempty_regluing_genusZeroChart`, from `GenusZeroChart/Regluing.lean`), and gluing
coordinates near every fibre (`StableCurve.exists_gluingCoordinates_genusZeroChart`, from
`GenusZeroChart/GluingCoordinates.lean`). Hence it has unfoldings
(`CurveChart.IsGluingChart.hasUnfoldings`).

## Main results

* `SymplecticGeometry.StableCurve.isGluingChart_genusZeroChart`: the genus-zero chart satisfies
  the gluing condition.
* `SymplecticGeometry.StableCurve.hasUnfoldings_genusZeroChart`: the genus-zero chart has
  unfoldings.

## References

* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], Sections 4 and 5.
* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  AMS (2012)][McDuffSalamon2012], Appendix D.
-/

public section

namespace SymplecticGeometry

namespace StableCurve

variable (r : ℕ) [Fact (1 ≤ r)]

/-- **The genus-zero chart satisfies the gluing condition**: for `1 ≤ r`, the universal curve over
`Moduli (Fin 2 ⊕ Fin r)` has a remarking at every point of its base, a regluing at every point of
its base in all Möbius coordinates, and near every fibre the gluing parameters of node charts at
its nodes, with coordinates along the stratum, have a bijective differential. -/
theorem isGluingChart_genusZeroChart : (genusZeroChart r).IsGluingChart where
  nonempty_remarking := nonempty_remarking_genusZeroChart
  nonempty_regluing := nonempty_regluing_genusZeroChart
  exists_gluingCoordinates := exists_gluingCoordinates_genusZeroChart r

/-- **The genus-zero chart has unfoldings**, since it satisfies the gluing condition. -/
theorem hasUnfoldings_genusZeroChart : (genusZeroChart r).HasUnfoldings :=
  (isGluingChart_genusZeroChart r).hasUnfoldings

end StableCurve

end SymplecticGeometry

end
