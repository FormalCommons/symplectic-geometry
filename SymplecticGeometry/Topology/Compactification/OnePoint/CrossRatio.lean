/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Basic
import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Scalar

/-!
# Double transpositions and the cross ratio

The three double transpositions of four points, which with the identity form the Klein four-group,
leave the cross ratio `OnePoint.crossRatio` of four pairwise distinct points unchanged:
`crossRatio b a d c = crossRatio a b c d` (`OnePoint.crossRatio_swap_within_pairs_of_ne`) and
`crossRatio c d a b = crossRatio a b c d` (`OnePoint.crossRatio_swap_pairs_of_ne`). Tau Ceti's
scalar cross ratio `OnePoint.crossRatioSphere` obeys the corresponding laws on all quadruples
(`OnePoint.crossRatioSphere_reverse`, `OnePoint.crossRatioSphere_swap_within_pairs`), and agrees
with `OnePoint.crossRatio`, after a reordering of the points, on pairwise distinct points
(`OnePoint.coe_crossRatioSphere_eq_crossRatio`). Each law follows by rewriting both of its sides
with that comparison. The hypothesis of distinctness cannot be dropped: `crossRatio a b c a = 0`,
while `crossRatio b a a c = ∞` by convention.

## References

* Lars Ahlfors, *Complex Analysis*, 3rd ed., McGraw–Hill, 1979, Chapter 3, §3.2 (the cross
  ratio).
-/

public section

namespace OnePoint

variable {K : Type*} [Field K] [DecidableEq K]

/-- **Exchanging the first two points and the last two points leaves the cross ratio of four
pairwise distinct points unchanged.** -/
theorem crossRatio_swap_within_pairs_of_ne {a b c d : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    crossRatio b a d c = crossRatio a b c d := by
  rw [← coe_crossRatioSphere_eq_crossRatio hbd.symm had.symm hab.symm hcd.symm
      (fun h ↦ hac (h.1.trans h.2.symm)),
    ← coe_crossRatioSphere_eq_crossRatio hac.symm hbc.symm hab hcd
      (fun h ↦ hbd (h.1.trans h.2.symm)),
    crossRatioSphere_reverse]

/-- **Exchanging the first pair of points with the second pair leaves the cross ratio of four
pairwise distinct points unchanged.** -/
theorem crossRatio_swap_pairs_of_ne {a b c d : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    crossRatio c d a b = crossRatio a b c d := by
  rw [← coe_crossRatioSphere_eq_crossRatio hac had hcd hab
      (fun h ↦ hbd (h.2.trans h.1.symm)),
    ← coe_crossRatioSphere_eq_crossRatio hac.symm hbc.symm hab hcd
      (fun h ↦ hbd (h.1.trans h.2.symm)),
    crossRatioSphere_swap_within_pairs]

end OnePoint

end
