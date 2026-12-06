/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Dominated convergence for `Lᵖ` sections

Let `E → B` be a vector bundle with continuously varying fibre norms and `p < ∞`. If classes
`f n` in `TauCeti.LpSection 𝕜 F E p μ` converge at almost every point to `g`, and the fibre norms
`‖f n x - g x‖` are eventually bounded by one function in `Lᵖ(μ)`, then `f n → g` in `Lᵖ`
(`TauCeti.LpSection.tendsto_of_ae_tendsto`). This is Tau Ceti's
`TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto` applied to the fibre norms.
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

/-- **Dominated convergence in `Lᵖ(E, μ)`.** For a finite exponent, if `f n x → g x` for almost
every `x` and, eventually along a countably generated filter `l`, `‖f n x - g x‖ ≤ b x` almost
everywhere for one function `b` in `Lᵖ(μ)`, then `f n → g` in `Lᵖ(E, μ)`. -/
theorem tendsto_of_ae_tendsto (hp : p ≠ ∞) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → LpSection 𝕜 F E p μ} {g : LpSection 𝕜 F E p μ} {b : B → ℝ} (hb : MemLp b p μ)
    (hbound : ∀ᶠ n in l, ∀ᵐ x ∂μ, ‖f n x - g x‖ ≤ b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) l (𝓝 (g x))) :
    Tendsto f l (𝓝 g) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsub (n : ι) : (fun x ↦ ‖(f n - g) x‖) =ᵐ[μ] fun x ↦ ‖f n x - g x‖ :=
    (coeFn_sub (f n) g).mono fun x hx ↦ congrArg norm hx
  have h := tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) (g := fun _ ↦ (0 : ℝ)) hp
    (f := fun n x ↦ ‖f n x - g x‖)
    (.of_forall fun n ↦ (f n - g).aestronglyMeasurable_norm.congr (hsub n)) hb
    (hbound.mono fun n hn ↦ hn.mono fun x hx ↦ by
      rw [sub_zero, ENNReal.coe_one, one_mul, eNorm_norm]
      exact eNorm_le_iff_norm_le.2 (hx.trans (Real.le_norm_self _)))
    (hlim.mono fun x hx ↦ by simpa using tendsto_iff_norm_sub_tendsto_zero.1 hx)
  rw [← ENNReal.toReal_zero]
  refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).congr fun n ↦ ?_
  simp only [Function.comp_apply, Pi.sub_def, sub_zero]
  rw [norm_def, eLpNorm_congr_ae (hsub n)]

end TauCeti.LpSection

end
