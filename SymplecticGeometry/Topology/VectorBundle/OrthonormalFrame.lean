/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Principal

/-!
# Orthonormal frames of a vector bundle

Let `E → B` be a vector bundle over an `RCLike` field `𝕜` with finite-dimensional model fibre `F`
and an inner product on each fibre, and let `V` be a finite-dimensional inner product space of the
dimension of `F`. Every fibre `E b` then has an orthonormal frame `V ≃ₗᵢ[𝕜] E b`: the fibres of
Tau Ceti's orthonormal frame bundle `TauCeti.OrthonormalFrameBundle.Fiber 𝕜 F E V` are nonempty
(`TauCeti.OrthonormalFrameBundle.Fiber.instNonempty`). Neither continuity of the fibre norms nor
completeness of `V` is needed: the trivialization at `b` makes `E b` finite-dimensional of the
dimension of `V`, and `OrthonormalBasis.equiv` turns orthonormal bases of `V` and of `E b` into
a frame.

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
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [TopologicalSpace B] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 V] [Fact (Module.finrank 𝕜 V = Module.finrank 𝕜 F)]

/-- If `V` is finite-dimensional of the dimension of the model fibre `F`, then each fibre `E b`
of a vector bundle with an inner product on each fibre has an orthonormal frame
`V ≃ₗᵢ[𝕜] E b`. -/
instance instNonempty (b : B) : Nonempty (Fiber 𝕜 F E V b) := by
  let L := (trivializationAt F E b).continuousLinearEquivAt 𝕜 b
    (mem_baseSet_trivializationAt F E b)
  have : FiniteDimensional 𝕜 (E b) := L.symm.toLinearEquiv.finiteDimensional
  have h : Module.finrank 𝕜 V = Module.finrank 𝕜 (E b) :=
    (Fact.out : Module.finrank 𝕜 V = _).trans L.toLinearEquiv.finrank_eq.symm
  exact ⟨⟨(stdOrthonormalBasis 𝕜 V).equiv (stdOrthonormalBasis 𝕜 (E b)) (finCongr h)⟩⟩

end TauCeti.OrthonormalFrameBundle.Fiber

end
