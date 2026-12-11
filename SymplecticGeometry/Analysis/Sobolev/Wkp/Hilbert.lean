/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Sobolev.GraphStep.Hilbert
import TauCeti.Analysis.Sobolev.Wkp.IteratedGraph

/-!
# `W^{k,2}(Ω)` is isomorphic to a Hilbert space

The norm of Tau Ceti's Sobolev space `TauCeti.Wkp μ Ω p k` is not given by an inner product,
even at `p = 2`, since the iterated weak derivatives take values in spaces of multilinear maps
with their operator norms. This file records that at `p = 2` the space is nevertheless
continuously linearly equivalent to a real Hilbert space, in the form that the Fredholm theory of
Sobolev sections uses: an existential statement over a Hilbert space in the universe of `E`.

Both ingredients are Tau Ceti's: `TauCeti.sobolevGraphEquivWkp` identifies `W^{k,2}(Ω)` with the
real-valued iterated weak-derivative graph, and `TauCeti.sobolevGraphL2CoordinatesEquiv`, for a
basis of `E`, identifies that graph with a closed subspace of an `ℓ²` product of copies of
`L²(Ω)`, which is a Hilbert space.

## Main results

* `TauCeti.Wkp.exists_continuousLinearEquiv_innerProductSpace`: `W^{k,2}(Ω)` is continuously
  linearly equivalent to a real Hilbert space.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix B.
-/

public section

noncomputable section

open MeasureTheory

universe u

namespace TauCeti.Wkp

variable {E : Type u} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : TopologicalSpace.Opens E}

variable (μ Ω) in
/-- **`W^{k,2}` is a Hilbert space up to isomorphism.** For every order `k`, the Sobolev space
`W^{k,2}(Ω)` is continuously linearly equivalent to a real Hilbert space. -/
theorem exists_continuousLinearEquiv_innerProductSpace (k : ℕ) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℝ K) (_ : CompleteSpace K),
      Nonempty (Wkp μ Ω 2 k ≃L[ℝ] K) :=
  ⟨_, _, _, inferInstance, ⟨(sobolevGraphEquivWkp μ Ω 2 k).symm.trans
    (sobolevGraphL2CoordinatesEquiv (X := ℝ) (Module.finBasis ℝ E) k)⟩⟩

end TauCeti.Wkp

end
