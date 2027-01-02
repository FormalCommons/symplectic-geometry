/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.Lp.FiniteFamily
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Consequences of the triangle inequality for the `Lᵖ` seminorm

For functions `f i` in `L²(μ)`, indexed by a finite set `s`, the integral of
`(∑ i ∈ s, ‖f i x‖) ^ 2` is at most `(∑ i ∈ s, ‖f i‖_{L²(μ)}) ^ 2`
(`MeasureTheory.integral_sum_norm_sq_le`): the integral is the square of the `L²` norm of the sum
of the norms, which Tau Ceti's `TauCeti.eLpNorm_sum_norm_le` bounds.

If `‖c‖ ≤ m` almost everywhere and `‖g‖_p ≤ ‖f‖_p < ∞`, then `(1 - m) ‖f‖_p ≤ ‖f + c g‖_p`
(`MeasureTheory.one_sub_mul_eLpNorm_le_eLpNorm_add_smul`). An inequality `‖a n‖_p ≤ ‖b n‖_p`
passes to limits in `Lᵖ` (`MeasureTheory.eLpNorm_le_eLpNorm_of_tendsto`), by Tau Ceti's continuity
of the `Lᵖ` distance, `TauCeti.tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub`.
The `Lᵖ` seminorm of a map into a finite product is at most the sum of those of its components
(`MeasureTheory.eLpNorm_pi_le_sum`), so such maps converge in `Lᵖ` when each component does
(`MeasureTheory.tendsto_eLpNorm_sub_pi`).
-/

public section

open Filter Topology
open scoped ENNReal NNReal

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]

/-- For functions `f i` in `L²(μ)`, `∫ (∑ i ∈ s, ‖f i x‖) ^ 2 dμ ≤ (∑ i ∈ s, ‖f i‖_{L²(μ)}) ^ 2`. -/
theorem integral_sum_norm_sq_le {ι : Type*} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    ∫ x, (∑ i ∈ s, ‖f i x‖) ^ 2 ∂μ ≤ (∑ i ∈ s, (eLpNorm (f i) 2 μ).toReal) ^ 2 := by
  set N : α → ℝ := fun x ↦ ∑ i ∈ s, ‖f i x‖
  have hN : MemLp N 2 μ := memLp_finsetSum s fun i hi ↦ (hf i hi).norm
  have hint : ∫ x, N x ^ 2 ∂μ = (eLpNorm N 2 μ).toReal ^ 2 := by
    simpa only [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), N] using
      integral_norm_sq_eq_toReal_eLpNorm_sq hN.aestronglyMeasurable
  have hne (i : ι) (hi : i ∈ s) : eLpNorm (f i) 2 μ ≠ ∞ := (hf i hi).eLpNorm_ne_top
  have hle : eLpNorm N 2 μ ≤ ∑ i ∈ s, eLpNorm (f i) 2 μ :=
    TauCeti.eLpNorm_sum_norm_le s fun i hi ↦ (hf i hi).aestronglyMeasurable
  rw [hint, ← ENNReal.toReal_sum hne]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hne) hle) 2

/-- **Absorbing a small multiple.** If `‖c‖ ≤ m` almost everywhere and `‖g‖_p ≤ ‖f‖_p < ∞`,
then `(1 - m) ‖f‖_p ≤ ‖f + c g‖_p`. -/
theorem one_sub_mul_eLpNorm_le_eLpNorm_add_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : α → E} {c : α → 𝕜} {m : ℝ≥0}
    (hcm : ∀ᵐ x ∂μ, ‖c x‖ ≤ m) (hgf : eLpNorm g p μ ≤ eLpNorm f p μ)
    (hf_top : eLpNorm f p μ ≠ ⊤) :
    (1 - (m : ℝ≥0∞)) * eLpNorm f p μ ≤ eLpNorm (fun x ↦ f x + c x • g x) p μ := by
  by_cases hfcg : AEStronglyMeasurable (fun x ↦ f x + c x • g x) μ
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hfcg]
    exact le_top
  have hcg : AEStronglyMeasurable (fun x ↦ c x • g x) μ := by
    exact (hfcg.sub (aestronglyMeasurable_of_eLpNorm_ne_top hf_top)).congr
      (.of_forall fun x ↦ add_sub_cancel_left (f x) _)
  have h₁ : eLpNorm f p μ ≤
      eLpNorm (fun x ↦ f x + c x • g x) p μ + eLpNorm (fun x ↦ c x • g x) p μ := by
    have h := eLpNorm_sub_le (f := fun x ↦ f x + c x • g x) (g := fun x ↦ c x • g x) (μ := μ) hp
    rwa [show ((fun x ↦ f x + c x • g x) - fun x ↦ c x • g x) = f from
      funext fun x ↦ add_sub_cancel_right _ _] at h
  have h₂ : eLpNorm (fun x ↦ c x • g x) p μ ≤ m * eLpNorm f p μ :=
    (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := g) hcg (by
      filter_upwards [hcm] with x hx
      rw [nnNorm_smul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx) (by positivity)) p).trans
      (by rw [ENNReal.smul_def, smul_eq_mul]; gcongr)
  rw [ENNReal.sub_mul fun _ _ ↦ hf_top, one_mul, tsub_le_iff_right]
  exact h₁.trans (by gcongr)

/-- **Passing an `Lᵖ` norm inequality to the limit.** If `a' n → a` and `b' n → b` in `Lᵖ`
along a nontrivial filter `l`, and eventually `‖a' n‖_p ≤ ‖b' n‖_p`, then `‖a‖_p ≤ ‖b‖_p`. -/
theorem eLpNorm_le_eLpNorm_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {p : ℝ≥0∞}
    {a b : α → E} {a' b' : ι → α → E}
    (hle : ∀ᶠ n in l, eLpNorm (a' n) p μ ≤ eLpNorm (b' n) p μ)
    (hta : Tendsto (fun n ↦ eLpNorm (a' n - a) p μ) l (𝓝 0))
    (htb : Tendsto (fun n ↦ eLpNorm (b' n - b) p μ) l (𝓝 0)) :
    eLpNorm a p μ ≤ eLpNorm b p μ := by
  have hlim {c : α → E} {c' : ι → α → E} (h : Tendsto (fun n ↦ eLpNorm (c' n - c) p μ) l (𝓝 0)) :
      Tendsto (fun n ↦ eLpNorm (c' n) p μ) l (𝓝 (eLpNorm c p μ)) := by
    simpa using TauCeti.tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := 0)
      (h.congr fun n ↦ eLpNorm_sub_comm _ _ _ _)
  exact le_of_tendsto_of_tendsto (hlim hta) (hlim htb) hle

/-- **The `Lᵖ` seminorm of a map into a finite product.** For `1 ≤ p`, the `Lᵖ` seminorm of a map
into a finite product of normed groups, with the sup norm, is at most the sum of the `Lᵖ`
seminorms of its components. -/
theorem eLpNorm_pi_le_sum {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : α → ∀ i, E i}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ≤ ∑ i, eLpNorm (fun x ↦ f x i) p μ :=
  calc eLpNorm f p μ ≤ eLpNorm (∑ i, fun x ↦ ‖f x i‖) p μ := by
        refine eLpNorm_mono_real hf fun x ↦ ?_
        rw [Finset.sum_apply]
        exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).2 fun i ↦
          Finset.single_le_sum (f := fun i ↦ ‖f x i‖) (fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ i)
    _ ≤ ∑ i, eLpNorm (fun x ↦ ‖f x i‖) p μ := eLpNorm_sum_le hp
    _ = ∑ i, eLpNorm (fun x ↦ f x i) p μ :=
        Finset.sum_congr rfl fun i _ ↦ eLpNorm_norm _
          ((continuous_apply i).comp_aestronglyMeasurable hf)

/-- **Convergence in `Lᵖ` of functions into a finite product, componentwise.** For `1 ≤ p`, if
each component of `f n - g` tends to `0` in the `Lᵖ` seminorm, then so does `f n - g`. -/
theorem tendsto_eLpNorm_sub_pi {κ ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞} (hp : 1 ≤ p) {l : Filter κ}
    {f : κ → α → ∀ i, E i} {g : α → ∀ i, E i} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hg : AEStronglyMeasurable g μ)
    (h : ∀ i, Tendsto (fun n ↦ eLpNorm (fun x ↦ f n x i - g x i) p μ) l (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (f n - g) p μ) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_finsetSum Finset.univ fun i _ ↦ h i) (fun _ ↦ zero_le)
    fun n ↦ eLpNorm_pi_le_sum hp ((hf n).sub hg)

end MeasureTheory

end
