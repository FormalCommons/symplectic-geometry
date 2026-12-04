/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.LinearAlgebra.TotallyReal.Complex
import SymplecticGeometry.LinearAlgebra.TotallyReal.Basic

/-!
# Totally real subspaces of a complex space

A real subspace `L` of a complex vector space `E` that is totally real for multiplication by `i`
has a complex span of complex dimension `dim_ℝ L` (Tau Ceti's
`TauCeti.IsTotallyReal.finrank_span_complex`). As that span lies in `E`, this file deduces the
bound `dim_ℝ L ≤ dim_ℂ E` for finite-dimensional `E`.

## Main results

* `TauCeti.IsTotallyReal.eq_zero_of_mem_of_I_smul_mem`: a vector `v` of a subspace `L` that is
  totally real for multiplication by `i`, with `i • v ∈ L`, is zero.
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

omit [Module.Finite ℂ E] in
/-- A vector `v` of a real subspace `L` that is totally real for multiplication by `i`, with
`i • v ∈ L`, is zero. -/
theorem eq_zero_of_mem_of_I_smul_mem
    (hL : IsTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L) {v : E}
    (hv : v ∈ L) (hIv : Complex.I • v ∈ L) : v = 0 :=
  (smul_eq_zero.1 (hL.apply_eq_zero_of_mem_of_apply_mem hv hIv)).resolve_left Complex.I_ne_zero

/-- A real subspace `L` of a finite-dimensional complex space `E` that is totally real for
multiplication by `i` has `dim_ℝ L ≤ dim_ℂ E`. -/
theorem finrank_le_finrank_complex
    (hL : IsTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L) :
    finrank ℝ L ≤ finrank ℂ E :=
  hL.finrank_span_complex ▸ Submodule.finrank_le _

end TauCeti.IsTotallyReal

end
