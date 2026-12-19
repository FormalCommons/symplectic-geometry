/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator

/-!
# The fibres of a pulled-back almost complex structure, read in the model space

For a continuous map `f : X → M` into a manifold with a smooth almost complex structure `J`,
Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.pullbackComplexStructure` is the complex
structure `x ↦ J (f x)` on the pullback `f *ᵖ TM`, whose fibres form the complex bundle
`f^*(TM, J)`. Each fibre is, as a real vector space, the tangent space of `M` at `f x`, and so
the model space `E'` of `M`. This file gives that identification as
`TauCeti.SmoothAlmostComplexStructure.pullbackFiberEquivModel`, with its value
`pullbackFiberEquivModel_apply`.

## Implementation notes

`pullbackFiberEquivModel` is Tau Ceti's `Bundle.ContinuousComplexStructure.fiberEquiv` with its
codomain, the fibre of the pullback of `TM`, written as `E'`. The two are the same type only
after unfolding `Bundle.Pullback`, and a composition whose stated codomain differs from the
inferred one in this way cannot be rewritten with `ContinuousLinearMap.comp_apply`. So a map
into `E'` built from a fibre of `f^*(TM, J)` is best composed with this equivalence.
-/

public section

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti.SmoothAlmostComplexStructure

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  {X K : Type*} [TopologicalSpace X] [FunLike K X M] [ContinuousMapClass K X M]

/-- The fibre at `x` of the complex bundle `f^*(TM, J)`, as a real vector space, is the model
space `E'` of `M`: both are the tangent space of `M` at `f x`. -/
def pullbackFiberEquivModel (J : SmoothAlmostComplexStructure I M) (f : K) (x : X) :
    (J.pullbackComplexStructure f).Fiber x ≃L[ℝ] E' :=
  (J.pullbackComplexStructure f).fiberEquiv x

/-- `pullbackFiberEquivModel` is `fiberEquiv`, with its codomain written as `E'`. -/
theorem pullbackFiberEquivModel_apply (J : SmoothAlmostComplexStructure I M) (f : K) (x : X)
    (v : (J.pullbackComplexStructure f).Fiber x) :
    J.pullbackFiberEquivModel f x v = (J.pullbackComplexStructure f).fiberEquiv x v :=
  (rfl)

end TauCeti.SmoothAlmostComplexStructure

end
