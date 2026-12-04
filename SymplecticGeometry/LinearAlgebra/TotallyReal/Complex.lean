/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.LinearAlgebra.TotallyReal.Complex

/-!
# The dimension of a totally real subspace of a complex space

A real subspace `L` of a complex vector space `E` that is totally real for multiplication by `i`
has a complex span of complex dimension `dim_ℝ L` (Tau Ceti's
`TauCeti.IsTotallyReal.finrank_span_complex`). As that span lies in `E`, this file deduces the
bound `dim_ℝ L ≤ dim_ℂ E` for finite-dimensional `E`.

## Main results

* `TauCeti.IsTotallyReal.finrank_le_finrank_complex`: a totally real subspace of a
  finite-dimensional complex space `E` has real dimension at most `dim_ℂ E`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 2.
-/

public section

namespace TauCeti.IsTotallyReal

open Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
  [Module.Finite ℂ E] {L : Submodule ℝ E}

/-- A real subspace `L` of a finite-dimensional complex space `E` that is totally real for
multiplication by `i` has `dim_ℝ L ≤ dim_ℂ E`. -/
theorem finrank_le_finrank_complex
    (hL : IsTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L) :
    finrank ℝ L ≤ finrank ℂ E :=
  hL.finrank_span_complex ▸ Submodule.finrank_le _

end TauCeti.IsTotallyReal

end
