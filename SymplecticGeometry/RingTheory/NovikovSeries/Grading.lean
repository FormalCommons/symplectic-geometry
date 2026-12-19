/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.Grading

/-!
# The sum of the homogeneous pieces of Novikov series is direct

For any grading `f : H → ι` of the exponents, Tau Ceti's homogeneous pieces
`TauCeti.NovikovSeries.gradeBy R N f i` have a direct sum inside the Novikov series, over any
semiring `R`: a family of homogeneous series, one of each degree, is recovered from its sum by Tau
Ceti's projections `TauCeti.NovikovSeries.gradeProj`. Over a ring this also follows from the
independence of the pieces (`TauCeti.NovikovSeries.iSupIndep_gradeBy`), but over a semiring
independence does not give it.

## Main results

* `TauCeti.NovikovSeries.coeAddMonoidHom_gradeBy_injective`: a sum of homogeneous Novikov series,
  one of each degree, determines its summands.
-/

public section

namespace TauCeti.NovikovSeries

variable {R H ι : Type*} [Semiring R] [AddZeroClass H] {N : H →+ ℝ} [DecidableEq ι]

/-- A sum of homogeneous Novikov series, one of each degree, determines its summands: the sum of
the homogeneous pieces is direct. -/
theorem coeAddMonoidHom_gradeBy_injective (f : H → ι) :
    Function.Injective (DirectSum.coeAddMonoidHom (gradeBy R N f)) := fun x y hxy =>
  DirectSum.ext fun i => Subtype.ext <| by
    rw [← gradeProj_coeAddMonoidHom, ← gradeProj_coeAddMonoidHom, hxy]

end TauCeti.NovikovSeries
