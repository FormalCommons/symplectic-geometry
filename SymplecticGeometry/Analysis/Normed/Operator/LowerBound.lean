/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Lower bounds of continuous linear maps under small perturbations

A continuous linear map `T : E →L[𝕜] F` bounded below, `‖v‖ ≤ C * ‖T v‖`, stays bounded below,
with constant `2 * C`, after a perturbation `S` with `C * ‖S - T‖ ≤ 1 / 2`. Along a filter, a
family tending to `T` in operator norm is eventually bounded below in this way. Dually, the
transposes of onto maps between Banach spaces are locally uniformly bounded below. No
finite-dimensionality is assumed.

## Main results

* `ContinuousLinearMap.norm_le_two_mul_mul_norm_apply_of_mul_norm_sub_le`: from
  `‖v‖ ≤ C * ‖T v‖` and `C * ‖S - T‖ ≤ 1 / 2`, `‖v‖ ≤ 2 * C * ‖S v‖`.
* `Filter.Tendsto.eventually_norm_le_mul_norm_apply`: if `L` tends to `T` along a filter `l`, a
  bound `‖v‖ ≤ C * ‖T v‖` gives `‖v‖ ≤ 2 * C * ‖L x v‖` eventually along `l`.
* `ContinuousWithinAt.exists_eventually_norm_le_mul_norm_comp`: if `L` is continuous at `x₀`
  and `L x₀` is onto, between Banach spaces, then for some `C > 0`,
  `‖ℓ‖ ≤ C * ‖ℓ.comp (L x)‖` for every linear form `ℓ` and every `x` near `x₀`.

## Implementation notes

`ContinuousLinearMap.norm_le_two_mul_mul_norm_apply_of_mul_norm_sub_le` states on its own the
perturbation step that Tau Ceti's `IsCompact.exists_forall_norm_le_mul_norm_apply` proves inside
its proof, and its proof follows that step.

The dual bound at `x₀` comes from the open mapping theorem
(`ContinuousLinearMap.exists_preimage_norm_le`). It passes to nearby `x` by
`Filter.Tendsto.eventually_norm_le_mul_norm_apply`, applied to the family `ℓ ↦ ℓ.comp (L x)` of
maps on the dual.
-/

public section

open scoped Topology

variable {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **A lower bound survives small perturbations.** If `‖v‖ ≤ C * ‖T v‖` for every `v` and
`C * ‖S - T‖ ≤ 1 / 2`, then `‖v‖ ≤ 2 * C * ‖S v‖` for every `v`. -/
theorem ContinuousLinearMap.norm_le_two_mul_mul_norm_apply_of_mul_norm_sub_le
    {S T : E →L[𝕜] F} {C : ℝ} (hC : ∀ v, ‖v‖ ≤ C * ‖T v‖) (hST : C * ‖S - T‖ ≤ 1 / 2) (v : E) :
    ‖v‖ ≤ 2 * C * ‖S v‖ := by
  rcases le_or_gt C 0 with hC0 | hC0
  · -- Then `E` is trivial: every `v` has `‖v‖ ≤ 0`.
    have hv : v = 0 := norm_le_zero_iff.1 <| (hC v).trans <|
      mul_nonpos_of_nonpos_of_nonneg hC0 (norm_nonneg _)
    simp [hv]
  have h₁ : ‖T v‖ ≤ ‖S v‖ + ‖S - T‖ * ‖v‖ :=
    calc ‖T v‖ = ‖S v - (S - T) v‖ := by simp
      _ ≤ ‖S v‖ + ‖(S - T) v‖ := norm_sub_le _ _
      _ ≤ ‖S v‖ + ‖S - T‖ * ‖v‖ := by gcongr; exact (S - T).le_opNorm v
  nlinarith [hC v, mul_le_mul_of_nonneg_left h₁ hC0.le, norm_nonneg v,
    mul_le_mul_of_nonneg_left hST (norm_nonneg v)]

/-- **A lower bound survives small perturbations, along a filter.** If `L : X → E →L[𝕜] F` tends
to `T` along a filter `l` in operator norm and `‖v‖ ≤ C * ‖T v‖` for every `v`, then, eventually
along `l`, `‖v‖ ≤ 2 * C * ‖L x v‖` for every `v`. -/
theorem Filter.Tendsto.eventually_norm_le_mul_norm_apply {L : X → E →L[𝕜] F} {l : Filter X}
    {T : E →L[𝕜] F} {C : ℝ} (hL : Filter.Tendsto L l (𝓝 T)) (hC : ∀ v, ‖v‖ ≤ C * ‖T v‖) :
    ∀ᶠ x in l, ∀ v, ‖v‖ ≤ 2 * C * ‖L x v‖ := by
  have hlim : Filter.Tendsto (fun x ↦ C * ‖L x - T‖) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hL).const_mul C
  filter_upwards [hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx
  exact ContinuousLinearMap.norm_le_two_mul_mul_norm_apply_of_mul_norm_sub_le hC hx

/-- **Surjective maps near a point have uniformly bounded duals.** Let `L : X → E →L[𝕜] F` be a
family of continuous linear maps between Banach spaces, continuous within `s` at `x₀` in operator
norm, with `L x₀` onto. Then there is `C > 0` such that `‖ℓ‖ ≤ C * ‖ℓ.comp (L x)‖` for every
continuous linear form `ℓ` on `F` and every `x ∈ s` near `x₀`. -/
theorem ContinuousWithinAt.exists_eventually_norm_le_mul_norm_comp [TopologicalSpace X]
    [CompleteSpace E] [CompleteSpace F] {L : X → E →L[𝕜] F} {s : Set X} {x₀ : X}
    (hL : ContinuousWithinAt L s x₀) (hsurj : Function.Surjective (L x₀)) :
    ∃ C > 0, ∀ᶠ x in 𝓝[s] x₀, ∀ ℓ : StrongDual 𝕜 F, ‖ℓ‖ ≤ C * ‖ℓ.comp (L x)‖ := by
  -- At `x₀`, the open mapping theorem gives preimages of controlled norm.
  obtain ⟨C, hC0, hC⟩ := (L x₀).exists_preimage_norm_le hsurj
  have h₀ (ℓ : StrongDual 𝕜 F) : ‖ℓ‖ ≤ C * ‖ℓ.comp (L x₀)‖ := by
    refine ℓ.opNorm_le_bound (by positivity) fun y ↦ ?_
    obtain ⟨v, rfl, hv⟩ := hC y
    calc ‖ℓ (L x₀ v)‖ = ‖ℓ.comp (L x₀) v‖ := rfl
      _ ≤ ‖ℓ.comp (L x₀)‖ * ‖v‖ := (ℓ.comp (L x₀)).le_opNorm v
      _ ≤ ‖ℓ.comp (L x₀)‖ * (C * ‖L x₀ v‖) := by gcongr
      _ = C * ‖ℓ.comp (L x₀)‖ * ‖L x₀ v‖ := by ring
  -- The maps `ℓ ↦ ℓ.comp (L x)` on the dual depend continuously on `x`.
  have hM : ContinuousWithinAt (fun x ↦ (ContinuousLinearMap.compL 𝕜 E F 𝕜).flip (L x)) s x₀ :=
    (ContinuousLinearMap.compL 𝕜 E F 𝕜).flip.continuous.continuousAt.comp_continuousWithinAt hL
  refine ⟨2 * C, by positivity, ?_⟩
  simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] using
    hM.tendsto.eventually_norm_le_mul_norm_apply (C := C) (by
      simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] using h₀)

end
