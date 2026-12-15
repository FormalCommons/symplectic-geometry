/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution

/-!
# Derivatives of the convolution of a scalar kernel with a compactly supported map

For a locally integrable scalar kernel `φ : E → ℝ` and a compactly supported `C^N` map
`f : E → F`, each derivative of order `k ≤ N` of the convolution `φ ⋆ f`, taken with the scalar
multiplication `lsmul ℝ ℝ`, is the convolution of `φ` with the `k`-th derivative of `f`, again
with `lsmul ℝ ℝ`. This is Tau Ceti's `HasCompactSupport.iteratedFDeriv_convolution_right`, once
the bilinear map it gives is identified with `lsmul ℝ ℝ`.

The identification of the bilinear map with `lsmul ℝ ℝ` follows Tau Ceti's
`ContDiffBump.iteratedFDeriv_normed_convolution`, which puts the compact support on the
normalized bump kernel instead of on `f`.

## Main results

* `HasCompactSupport.iteratedFDeriv_lsmul_convolution_right`: `Dᵏ (φ ⋆ f) = φ ⋆ Dᵏ f`.
-/

public section

open ContinuousLinearMap MeasureTheory
open scoped Convolution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [SFinite μ]
  [μ.IsAddLeftInvariant] {φ : E → ℝ} {f : E → F} {N : ℕ∞} {k : ℕ}

/-- For a locally integrable scalar kernel `φ`, a compactly supported `C^N` map `f` and `k ≤ N`,
the `k`-th derivative of `φ ⋆ f` is `φ ⋆ Dᵏ f`, both convolutions being taken with the scalar
multiplication `lsmul ℝ ℝ`. -/
theorem HasCompactSupport.iteratedFDeriv_lsmul_convolution_right (hfc : HasCompactSupport f)
    (hφ : LocallyIntegrable φ μ) (hf : ContDiff ℝ N f) (hk : k ≤ N) :
    iteratedFDeriv ℝ k (φ ⋆[lsmul ℝ ℝ, μ] f) = φ ⋆[lsmul ℝ ℝ, μ] iteratedFDeriv ℝ k f := by
  have hL : (compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ E) F F).comp
      (lsmul ℝ ℝ) = lsmul ℝ ℝ := by
    ext a m
    simp
  rw [← hL]
  exact hfc.iteratedFDeriv_convolution_right (lsmul ℝ ℝ) hφ hf hk

end
