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

In particular, products `η n • f` with uniformly bounded scalar functions `η n` that tend to `1`
almost everywhere converge to `f` (`TauCeti.LpSection.tendsto_of_ae_eq_smul`): the bound is a
multiple of `‖f x‖`. This is the cut-off step of density arguments.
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

/-- **Cut-offs converge to the identity in `Lᵖ(E, μ)`.** For a finite exponent, let `η n` be
scalar functions with `‖η n x‖ ≤ K` almost everywhere, eventually along a countably generated
filter `l`, and `η n x → 1` for almost every `x`. If `v n` is the class of `η n • f`, then
`v n → f` in `Lᵖ(E, μ)`. -/
theorem tendsto_of_ae_eq_smul (hp : p ≠ ∞) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {η : ι → B → 𝕜} {K : ℝ} (hK : ∀ᶠ n in l, ∀ᵐ x ∂μ, ‖η n x‖ ≤ K)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ η n x) l (𝓝 1)) (f : LpSection 𝕜 F E p μ)
    {v : ι → LpSection 𝕜 F E p μ} (hv : ∀ n, ∀ᵐ x ∂μ, v n x = η n x • f x) :
    Tendsto v l (𝓝 f) := by
  -- Along a sequence `u`, the a.e. identities `hv (u n)` hold together for all `n`.
  refine tendsto_of_seq_tendsto fun u hu ↦ tendsto_of_ae_tendsto hp
    (b := fun x ↦ (K + 1) * ‖f x‖) (f.memLp_norm.const_mul _)
    ((hu.eventually hK).mono fun n hn ↦ ?_) ?_
  · filter_upwards [hn, hv (u n)] with x hx hvx
    calc ‖(v ∘ u) n x - f x‖ ≤ ‖η (u n) x‖ * ‖f x‖ + ‖f x‖ := by
          rw [Function.comp_apply, hvx, ← norm_smul]
          exact norm_sub_le _ _
      _ ≤ (K + 1) * ‖f x‖ := by
          rw [add_mul, one_mul]
          gcongr
  · filter_upwards [hlim, ae_all_iff.2 fun n ↦ hv (u n)] with x hx hvx
    simpa [hvx] using (hx.comp hu).smul_const (f x)

end TauCeti.LpSection

end
