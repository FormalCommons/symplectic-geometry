/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import SymplecticGeometry.MeasureTheory.Function.LpSection.Basic

/-!
# Almost everywhere convergence of `Lᵖ` sections, and values in closed subsets of the fibres

Let `E → B` be a vector bundle with continuously varying fibre norms.

* `TauCeti.LpSection.exists_seq_strictMono_ae_tendsto`: a sequence of classes in
  `TauCeti.LpSection 𝕜 F E p μ` that converges in `Lᵖ` has a subsequence that converges at almost
  every point, as for functions (Mathlib's `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`,
  through `MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm`).
* `TauCeti.LpSection.isClosed_setOfPred_ae_mem`: given a closed subset `C x` of each fibre `E x`,
  the classes whose values lie in `C x` for almost every `x` form a closed set, since along such a
  subsequence each `C x` contains the limit of the values. For closed subspaces `C x` of the
  fibres, this gives closed subspaces of `Lᵖ` sections, such as the forms of a given type.

The proof of `isClosed_setOfPred_ae_mem` follows Tau Ceti's
`MeasureTheory.Lp.isClosed_setOf_ae_mem`, which does the same for `Lᵖ` functions and a single
closed set.
-/

public section

open Bundle MeasureTheory Filter
open scoped Topology ENNReal

namespace TauCeti.LpSection

variable {𝕜 B F : Type*} [RCLike 𝕜] [TopologicalSpace B] [MeasurableSpace B]
  [OpensMeasurableSpace B] [SecondCountableTopology B] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)] {p : ℝ≥0∞}
  {μ : Measure B} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] [Fact (1 ≤ p)]

/-- A sequence of `Lᵖ` sections that converges in `Lᵖ` has a subsequence that converges at almost
every point. -/
theorem exists_seq_strictMono_ae_tendsto {f : ℕ → LpSection 𝕜 F E p μ} {g : LpSection 𝕜 F E p μ}
    (hf : Tendsto f atTop (𝓝 g)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun i ↦ f (ns i) x) atTop (𝓝 (g x)) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have h : Tendsto (fun n ↦ eLpNorm (fun x ↦ ‖f n x - g x‖) p μ) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun n ↦ ‖f n - g‖ₑ) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hf).eNorm
    refine h₀.congr fun n ↦ ?_
    rw [eNorm_def]
    exact eLpNorm_congr_ae (coeFn_sub (f n) g |>.mono fun x hx ↦ by simp only [hx])
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (f := fun n x ↦ ‖f n x - g x‖) (g := 0) hp0
    (by simpa only [sub_zero] using h)).exists_seq_tendsto_ae
  exact ⟨ns, hns, hae.mono fun x hx ↦ tendsto_iff_norm_sub_tendsto_zero.2 hx⟩

/-- The `Lᵖ` sections whose values lie, almost everywhere, in given closed subsets of the fibres
form a closed set. -/
theorem isClosed_setOfPred_ae_mem {C : ∀ x, Set (E x)} (hC : ∀ x, IsClosed (C x)) :
    IsClosed {f : LpSection 𝕜 F E p μ | ∀ᵐ x ∂μ, f x ∈ C x} := by
  refine IsSeqClosed.isClosed fun f g hf hfg ↦ ?_
  obtain ⟨ns, -, hns⟩ := exists_seq_strictMono_ae_tendsto hfg
  filter_upwards [hns, ae_all_iff.2 fun i ↦ hf (ns i)] with x hx hmem
  exact (hC x).mem_of_tendsto hx (Eventually.of_forall hmem)

end TauCeti.LpSection

end
