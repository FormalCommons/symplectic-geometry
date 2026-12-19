/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.MulAction
public import SymplecticGeometry.Algebra.Group.Action.Opposite

/-!
# Continuity of the left action given by a right action

For a commutative monoid `G`, an action of `Gᵐᵒᵖ` on `X` gives an action of `G` on `X`,
`MulAction.ofMulOpposite`. This file shows that it is jointly continuous when the action of
`Gᵐᵒᵖ` is (`MulAction.continuousSMul_ofMulOpposite`), by Mathlib's
`MulAction.continuousSMul_compHom` applied to the continuous map `MulOpposite.op`.
-/

public section

namespace MulAction

variable {G X : Type*}

/-- For a commutative monoid `G`, the action `MulAction.ofMulOpposite` of `G` on `X` is jointly
continuous if the action of `Gᵐᵒᵖ` is. -/
theorem continuousSMul_ofMulOpposite [CommMonoid G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction Gᵐᵒᵖ X] [ContinuousSMul Gᵐᵒᵖ X] :
    letI := ofMulOpposite G X
    ContinuousSMul G X :=
  continuousSMul_compHom MulOpposite.continuous_op

end MulAction

end
