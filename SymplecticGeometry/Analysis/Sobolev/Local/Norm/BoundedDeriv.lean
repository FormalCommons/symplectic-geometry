/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Norm
import TauCeti.Analysis.Calculus.ContDiff.Integrable
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.Sobolev.Local.Norm.ContDiff

/-!
# The local `W^{k,p}` norm from bounds on derivatives

If `f : ℂ → G` is `Cᵏ` on an open set `U` and its derivatives of order at most `k` are bounded
by `K` on `U`, then `‖f‖_{W^{k,p}(U)} ≤ (k + 1) μ(U)^{1/p} K`
(`TauCeti.eLpNormWkp_le_of_norm_iteratedFDeriv_le`), from Tau Ceti's expression of the norm of a
`Cᵏ` map as the sum of the `Lᵖ` norms of its derivatives,
`TauCeti.eLpNormWkp_eq_sum_eLpNorm_iteratedFDeriv`. On any set `U`, the `W^{m,p}` norm of a
constant is its `Lᵖ` norm on `U` (`TauCeti.eLpNormWkp_const`), as `0` is a weak derivative of a
constant (`TauCeti.hasWeakFDerivOn_const`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- **The `W^{k,p}` norm from pointwise bounds on the derivatives.** If `f` is `Cᵏ` on an open set
`U ⊆ ℂ` and its derivatives of order at most `k` are bounded by `K` on `U`, then the `W^{k,p}`
norm of `f` on `U` is at most `(k + 1) μ(U)^{1/p} K`. -/
theorem eLpNormWkp_le_of_norm_iteratedFDeriv_le {p : ℝ≥0∞} {U : Set ℂ} (hU : IsOpen U) {k : ℕ}
    {f : ℂ → G} (hf : ContDiffOn ℝ k f U) {K : ℝ}
    (hK : ∀ z ∈ U, ∀ l ≤ k, ‖iteratedFDeriv ℝ l f z‖ ≤ K) :
    eLpNormWkp p U k f ≤ (k + 1) * (volume U ^ p.toReal⁻¹ * ENNReal.ofReal K) := by
  rw [eLpNormWkp_eq_sum_eLpNorm_iteratedFDeriv hU k hf]
  calc ∑ l ∈ Finset.range (k + 1), eLpNorm (iteratedFDeriv ℝ l f) p (volume.restrict U)
      ≤ ∑ _l ∈ Finset.range (k + 1), volume U ^ p.toReal⁻¹ * ENNReal.ofReal K := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hl : l ≤ k := Finset.mem_range_succ_iff.1 hl
        refine (eLpNorm_le_of_ae_bound (hf.aestronglyMeasurable_iteratedFDeriv hU hl)
          ((ae_restrict_mem hU.measurableSet).mono fun z hz ↦ hK z hz l hl)).trans_eq ?_
        rw [Measure.restrict_apply_univ]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]

/-- The `W^{m,p}` norm of a constant `c` on a set `U ⊆ ℂ` is the `Lᵖ` norm of `c` on `U`: the zero
function is a weak derivative of `c` on the interior of `U`, and has zero `W^{m-1,p}` norm. The
completeness of `G` cannot be dropped: for `m ≥ 1` and `G` not complete, no function has a weak
derivative, so every function has `W^{m,p}` norm `∞`. -/
theorem eLpNormWkp_const {p : ℝ≥0∞} {U : Set ℂ} (m : ℕ) (c : G) :
    eLpNormWkp p U m (fun _ ↦ c) = eLpNorm (fun _ : ℂ ↦ c) p (volume.restrict U) := by
  cases m with
  | zero => exact eLpNormWkp_zero
  | succ m =>
    refine le_antisymm ((eLpNormWkp_succ_le (hasWeakFDerivOn_const c)).trans_eq ?_)
      eLpNorm_le_eLpNormWkp
    rw [← Pi.zero_def, eLpNormWkp_zero_fun, add_zero]

end TauCeti

end
