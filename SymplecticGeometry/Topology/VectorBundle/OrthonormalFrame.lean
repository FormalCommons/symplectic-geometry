/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Principal
import SymplecticGeometry.Topology.FiberBundle.Basic

/-!
# Orthonormal frames of a vector bundle

Let `E → B` be a vector bundle over an `RCLike` field `𝕜` with finite-dimensional model fibre `F`
and fibre inner products with continuous norm, and let `V` be a finite-dimensional inner product
space of the dimension of `F`. Every fibre `E b` then has an orthonormal frame `V ≃ₗᵢ[𝕜] E b`:
the fibres of Tau Ceti's orthonormal frame bundle `TauCeti.OrthonormalFrameBundle.Fiber 𝕜 F E V`
are nonempty (`TauCeti.OrthonormalFrameBundle.Fiber.instNonempty`).

## Main results

* `TauCeti.OrthonormalFrameBundle.Fiber.instNonempty`: each fibre `Fiber 𝕜 F E V b` is
  nonempty.

## References

* D. Husemoller, *Fibre Bundles*, third edition, Graduate Texts in Mathematics 20, Springer
  (1994), Chapter 5, §§4–5 (the principal bundle of orthonormal frames).
-/

public section

open Bundle

namespace TauCeti.OrthonormalFrameBundle.Fiber

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} {F : Type*} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [TopologicalSpace B] [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 V] [Fact (Module.finrank 𝕜 V = Module.finrank 𝕜 F)]

/-- If `V` is finite-dimensional of the dimension of the model fibre `F`, then each fibre `E b`
of a vector bundle with fibre inner products of continuous norm has an orthonormal frame
`V ≃ₗᵢ[𝕜] E b`. -/
instance instNonempty (b : B) : Nonempty (Fiber 𝕜 F E V b) :=
  FiberBundle.nonempty_fiber (unitary (V →L[𝕜] V)) _ b

end TauCeti.OrthonormalFrameBundle.Fiber

end
