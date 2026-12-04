/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# `Lᵖ` sections with values in closed subsets of the fibres

Let `E → B` be a vector bundle with continuously varying fibre norms and `C x` a closed subset of
each fibre `E x`. The classes in `TauCeti.LpSection 𝕜 F E p μ` whose values lie in `C x` for
almost every `x` form a closed set (`TauCeti.LpSection.isClosed_setOf_ae_mem`): a sequence that
converges in `Lᵖ` has a subsequence that converges at almost every point, and each `C x` contains
the limits of its sequences. For closed subspaces `C x` of the fibres, this gives closed subspaces
of `Lᵖ` sections, such as the forms of a given type.

The proof follows Tau Ceti's `MeasureTheory.Lp.isClosed_setOf_ae_mem`, which does the same for
`Lᵖ` functions and a single closed set.
-/

public section

open Bundle MeasureTheory Filter
open scoped Topology ENNReal

namespace TauCeti.LpSection

variable {𝕜 B F : Type*} [RCLike 𝕜] [TopologicalSpace B] [MeasurableSpace B]
  [OpensMeasurableSpace B] [SecondCountableTopology B] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)] {p : ℝ≥0∞}
  {μ : Measure B} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] [hp : Fact (1 ≤ p)]

/-- The `Lᵖ` sections whose values lie, almost everywhere, in given closed subsets of the fibres
form a closed set. -/
theorem isClosed_setOf_ae_mem {C : ∀ x, Set (E x)} (hC : ∀ x, IsClosed (C x)) :
    IsClosed {f : LpSection 𝕜 F E p μ | ∀ᵐ x ∂μ, f x ∈ C x} := by
  refine IsSeqClosed.isClosed fun f g hf hfg ↦ ?_
  have hn : Tendsto (fun n ↦ eLpNorm (fun x ↦ ‖(f n - g) x‖) p μ) atTop (𝓝 0) := by
    have h := tendsto_iff_norm_sub_tendsto_zero.1 hfg
    simp_rw [norm_def] at h
    exact (ENNReal.tendsto_toReal_iff (fun n ↦ (memLp_norm _).eLpNorm_ne_top)
      ENNReal.zero_ne_top).1 (by simpa using h)
  have hm : TendstoInMeasure μ (fun n x ↦ ‖(f n - g) x‖) atTop 0 :=
    tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le hp.out).ne' (by simpa using hn)
  obtain ⟨ns, -, hns⟩ := hm.exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.2 fun i ↦ hf (ns i),
    ae_all_iff.2 fun i ↦ coeFn_sub (f (ns i)) g] with x hx hmem hsub
  refine (hC x).mem_of_tendsto (b := atTop) (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
    (Eventually.of_forall hmem)
  simpa [hsub] using hx

end TauCeti.LpSection
