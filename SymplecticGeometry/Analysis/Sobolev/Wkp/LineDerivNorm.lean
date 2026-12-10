/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly

/-!
# Directional weak derivatives and the norm of `W^{k+1,p}(Ω)`

For an orthonormal basis `(eᵢ)` of `E`, the norm of `u ∈ W^{k+1,p}(Ω)` is bounded by the `Lᵖ`
norm of `u` and the `W^{k,p}` norms of its directional weak derivatives `TauCeti.Wkp.lineDerivL`
along the basis, with a constant that depends only on `k`
(`TauCeti.Wkp.norm_le_norm_value_add_mul_sum_norm_lineDerivL`):
`‖u‖ ≤ ‖u‖_{Lᵖ} + (k + 1) ∑ᵢ ‖∂ᵢu‖`.

This is a converse of Tau Ceti's `TauCeti.Wkp.norm_lineDerivL_apply_le`, which bounds each
`‖∂ᵥu‖` by `√2 ‖v‖ ‖u‖`. Tau Ceti's `TauCeti.Wkp.norm_le_norm_value_add_sum_norm_lineDerivL`
proves the same bound with the constant `∑_{j ≤ k} nʲ`, for `n` the size of the basis, which
grows with the dimension when `k > 0`; the constant here does not. At order zero the result is
Tau Ceti's. Above it, the highest weak derivative is bounded by Tau Ceti's
`TauCeti.Wkp.seminorm_succ_self_le_sum_seminorm_lineDerivL`, `|u|_{k+1,p} ≤ ∑ᵢ |∂ᵢu|_{k,p}`,
and the lower orders by induction on `k`, through Tau Ceti's `TauCeti.Wkp.lowerOrder_lineDerivL`,
by which directional derivatives commute with forgetting the highest weak derivative.
-/

public section

open MeasureTheory TopologicalSpace

namespace TauCeti

namespace Wkp

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

variable {ι : Type*} [Fintype ι]

/-- **The norm of `W^{k+1,p}(Ω)` from directional derivatives.** For an orthonormal basis
`(eᵢ)` of `E`, the norm of `u ∈ W^{k+1,p}(Ω)` is at most the `Lᵖ` norm of `u` plus `k + 1` times
the sum of the `W^{k,p}` norms of its weak derivatives `∂ᵢu` along the basis. -/
theorem norm_le_norm_value_add_mul_sum_norm_lineDerivL (b : OrthonormalBasis ι ℝ E) :
    ∀ (k : ℕ) (u : Wkp mu Omega p (k + 1)),
      ‖u‖ ≤ ‖value (k + 1) u‖ + (k + 1) * ∑ i, ‖lineDerivL (b i) k u‖
  | 0, u => by
    -- the order-zero case of Tau Ceti's bound, whose sum of powers is `1`
    simpa using norm_le_norm_value_add_sum_norm_lineDerivL b 0 u
  | k + 1, u => by
    have hlow : ‖lowerOrder (k + 1) u‖ ≤
        ‖value (k + 2) u‖ + (k + 1) * ∑ i, ‖lineDerivL (b i) (k + 1) u‖ := by
      refine (norm_le_norm_value_add_mul_sum_norm_lineDerivL b k _).trans ?_
      rw [← value_succ]
      gcongr with i
      rw [← lowerOrder_lineDerivL]
      exact norm_lowerOrder_le _ _
    have htop : ‖iteratedGradient (k + 1) u‖ ≤ ∑ i, ‖lineDerivL (b i) (k + 1) u‖ := by
      rw [← seminorm_succ_self_apply (k + 1) le_rfl u]
      exact (seminorm_succ_self_le_sum_seminorm_lineDerivL b (k + 1) u).trans
        (Finset.sum_le_sum fun i _ ↦ seminorm_le_norm _ _)
    calc ‖u‖ ≤ ‖lowerOrder (k + 1) u‖ + ‖iteratedGradient (k + 1) u‖ :=
          norm_le_norm_lowerOrder_add_norm_iteratedGradient (k + 1) u
      _ ≤ ‖value (k + 2) u‖ + (k + 1) * ∑ i, ‖lineDerivL (b i) (k + 1) u‖ +
            ∑ i, ‖lineDerivL (b i) (k + 1) u‖ := add_le_add hlow htop
      _ = ‖value (k + 1 + 1) u‖ + ((k + 1 : ℕ) + 1) * ∑ i, ‖lineDerivL (b i) (k + 1) u‖ := by
        push_cast
        ring

end Wkp

end TauCeti

end
