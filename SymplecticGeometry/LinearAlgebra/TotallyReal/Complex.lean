/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.Pi
public import TauCeti.LinearAlgebra.TotallyReal.Complex
import SymplecticGeometry.LinearAlgebra.TotallyReal.Basic
import TauCeti.LinearAlgebra.TotallyReal.Frame

/-!
# Totally real subspaces of a complex space

A real subspace `L` of a complex vector space `E` that is totally real for multiplication by `i`
has a complex span of complex dimension `dim_ℝ L` (Tau Ceti's
`TauCeti.IsTotallyReal.finrank_span_complex`). As that span lies in `E`, this file deduces the
bound `dim_ℝ L ≤ dim_ℂ E` for finite-dimensional `E`. It also shows that a real-linear bijection
from `ℂ^ι` that carries multiplication by `i` to `J` maps the real points onto a maximal totally
real subspace for `J`, by Tau Ceti's `TauCeti.isMaximalTotallyReal_range_of_bijective_coprod`.

## Main results

* `TauCeti.IsTotallyReal.eq_zero_of_mem_of_I_smul_mem`: a vector `v` of a subspace `L` that is
  totally real for multiplication by `i`, with `i • v ∈ L`, is zero.
* `TauCeti.IsTotallyReal.finrank_le_finrank_complex`: a totally real subspace of a
  finite-dimensional complex space `E` has real dimension at most `dim_ℂ E`.
* `TauCeti.isMaximalTotallyReal_range_comp_piOfRealCLM`: a real-linear bijection `ℂ^ι → W`
  carrying multiplication by `i` to `J` maps the real points onto a maximal totally real
  subspace for `J`.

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

namespace TauCeti

/-- Let `D : ℂ^ι → W` be a real-linear bijection that carries multiplication by `i` to a linear
map `J` of `W`. Then `D` carries the real points `ℝ^ι` onto a maximal totally real subspace for
`J`. -/
theorem isMaximalTotallyReal_range_comp_piOfRealCLM {ι W : Type*} [AddCommGroup W] [Module ℝ W]
    {D : (ι → ℂ) →ₗ[ℝ] W} (hD : Function.Bijective D) {J : W →ₗ[ℝ] W}
    (hDJ : ∀ v, D (Complex.I • v) = J (D v)) :
    IsMaximalTotallyReal J (LinearMap.range (D ∘ₗ (Complex.piOfRealCLM ι).toLinearMap)) := by
  refine isMaximalTotallyReal_range_of_bijective_coprod ?_
  -- The doubled frame is `D` after the bijection `(x, y) ↦ x + i y` of `ℝ^ι × ℝ^ι` with `ℂ^ι`.
  have hg : Function.Bijective fun p : (ι → ℝ) × (ι → ℝ) ↦
      Complex.piOfRealCLM ι p.1 + Complex.I • Complex.piOfRealCLM ι p.2 := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun z ↦ (Complex.piReCLM ι z,
      Complex.piImCLM ι z), fun p ↦ ?_, fun z ↦ ?_⟩
    · simp
    · simpa using congrArg (· z) (Complex.piOfRealCLM_comp_piReCLM_add_I_smul (ι := ι))
  have h : ⇑((D ∘ₗ (Complex.piOfRealCLM ι).toLinearMap).coprod
      (J ∘ₗ D ∘ₗ (Complex.piOfRealCLM ι).toLinearMap)) =
      D ∘ fun p : (ι → ℝ) × (ι → ℝ) ↦
        Complex.piOfRealCLM ι p.1 + Complex.I • Complex.piOfRealCLM ι p.2 := by
    ext p
    simp [hDJ]
  rw [h]
  exact hD.comp hg

end TauCeti

end
