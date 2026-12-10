/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.Transitive

/-!
# The orbit map of a transitive action of a σ-compact group

Tau Ceti's `TauCeti.quotientStabilizerHomeomorphOfSigmaCompact` identifies, for a σ-compact group
acting continuously and transitively on a Hausdorff Baire space `X`, the quotient of the group by
the stabilizer of `b` with `X`. This file records that its underlying map is Mathlib's
`MulAction.ofQuotientStabilizer`.

## Main result

* `TauCeti.coe_quotientStabilizerHomeomorphOfSigmaCompact`: the underlying map of
  `quotientStabilizerHomeomorphOfSigmaCompact G b` is `MulAction.ofQuotientStabilizer G b`.
-/

public section

open MulAction

namespace TauCeti

variable (G : Type*) {X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [IsPretransitive G X] [IsTopologicalGroup G] [SigmaCompactSpace G]
  [BaireSpace X] [T2Space X] [ContinuousSMul G X]

/-- The underlying map of `TauCeti.quotientStabilizerHomeomorphOfSigmaCompact G b` is the orbit
map of `b` on the quotient, `MulAction.ofQuotientStabilizer G b`. -/
theorem coe_quotientStabilizerHomeomorphOfSigmaCompact (b : X) :
    ⇑(quotientStabilizerHomeomorphOfSigmaCompact G b) = ofQuotientStabilizer G b :=
  funext fun q ↦ QuotientGroup.induction_on q fun g ↦
    (quotientStabilizerHomeomorphOfSigmaCompact_mk G b g).trans (ofQuotientStabilizer_mk G b g).symm

end TauCeti

end
