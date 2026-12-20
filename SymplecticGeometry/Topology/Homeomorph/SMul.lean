/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# A group acting by homeomorphisms as a homomorphism to the homeomorphism group

When a group `G` acts on a topological space `X` so that each `g : G` acts continuously
(`ContinuousConstSMul G X`), each `g` acts by Mathlib's homeomorphism `Homeomorph.smul g`, and
`g ↦ Homeomorph.smul g` is a monoid homomorphism `Homeomorph.smulHom : G →* (X ≃ₜ X)`: the
topological counterpart of `MulAction.toPermHom`.
-/

public section

namespace Homeomorph

variable (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- A group acting on a topological space by continuous maps, as a homomorphism to the group of
homeomorphisms of the space: `g` goes to `x ↦ g • x`. -/
def smulHom : G →* (X ≃ₜ X) where
  toFun := Homeomorph.smul
  map_one' := Homeomorph.ext (one_smul G)
  map_mul' g h := Homeomorph.ext (mul_smul g h)

variable {G X}

@[simp]
theorem smulHom_apply (g : G) : smulHom G X g = Homeomorph.smul g :=
  (rfl)

end Homeomorph

end
