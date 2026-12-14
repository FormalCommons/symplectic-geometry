/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Bounds on iterated derivatives

This file collects bounds on iterated derivatives that Mathlib and Tau Ceti do not state.

Mathlib's `ContinuousLinearMap.norm_iteratedFDerivWithin_comp_left` and
`ContinuousLinearMap.norm_iteratedFDeriv_comp_left` bound the iterated derivatives of `L ∘ f`, for
a continuous linear map `L : F →L[𝕜] G`, by `‖L‖` times those of `f`. This file states the same
bounds with a constant `C ≥ 0` such that `‖L y‖ ≤ C * ‖y‖` for all `y` in place of `‖L‖`:
`ContinuousLinearMap.norm_iteratedFDerivWithin_comp_left_le_of_forall_norm_le` and
`ContinuousLinearMap.norm_iteratedFDeriv_comp_left_le_of_forall_norm_le`. The hypothesis never
mentions the norm of `F →L[𝕜] G`, which is useful when `F` and `G` are themselves spaces of
continuous linear maps, where Lean may fail to find the instance for that norm.

It also states `ContDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen_of_finite`: on a compact
subset of an open set, one constant bounds the iterated derivatives of bounded order of each map
of a finite family that is `C^n` on the open set. It applies Tau Ceti's
`ContDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen` to each map and sums the constants, as
Tau Ceti's `exists_forall_norm_iteratedFDeriv_le_of_isCompact` does for maps `C^n` on the whole
space.

Finally, `norm_iteratedFDeriv_le_of_forall_clm_apply_le` bounds the `n`-th iterated derivative of a
map `f : E → F →L[𝕜] G` by a bound on those of its evaluations `y ↦ f y u`, a converse of
Mathlib's `norm_iteratedFDeriv_clm_apply_const`. Its proof is the step from components to the
operator norm in Tau Ceti's
`TauCeti.Manifold.exists_norm_iteratedFDeriv_christoffelSecondKind_opNorm_le`, done for one
argument.
-/

public section

open scoped ContDiff

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

namespace ContinuousLinearMap

/-- If `‖L y‖ ≤ C * ‖y‖` for all `y`, with `0 ≤ C`, then the `n`-th iterated derivative of
`L ∘ f` within `s` at `x` has norm at most `C` times that of `f`, for `f` that is `C^N` within `s`
at `x` and `n ≤ N`. -/
theorem norm_iteratedFDerivWithin_comp_left_le_of_forall_norm_le (L : F →L[𝕜] G) {C : ℝ}
    (hC : 0 ≤ C) (hL : ∀ y, ‖L y‖ ≤ C * ‖y‖) {f : E → F} {s : Set E} {x : E} {N : ℕ∞ω} {n : ℕ}
    (hf : ContDiffWithinAt 𝕜 N f s x) (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ s) (hn : n ≤ N) :
    ‖iteratedFDerivWithin 𝕜 n (L ∘ f) s x‖ ≤ C * ‖iteratedFDerivWithin 𝕜 n f s x‖ :=
  (L.norm_iteratedFDerivWithin_comp_left hf hs hx hn).trans <| by
    gcongr
    exact L.opNorm_le_bound hC hL

/-- If `‖L y‖ ≤ C * ‖y‖` for all `y`, with `0 ≤ C`, then the `n`-th iterated derivative of
`L ∘ f` at `x` has norm at most `C` times that of `f`, for `f` that is `C^N` at `x` and
`n ≤ N`. -/
theorem norm_iteratedFDeriv_comp_left_le_of_forall_norm_le (L : F →L[𝕜] G) {C : ℝ}
    (hC : 0 ≤ C) (hL : ∀ y, ‖L y‖ ≤ C * ‖y‖) {f : E → F} {x : E} {N : ℕ∞ω} {n : ℕ}
    (hf : ContDiffAt 𝕜 N f x) (hn : n ≤ N) :
    ‖iteratedFDeriv 𝕜 n (L ∘ f) x‖ ≤ C * ‖iteratedFDeriv 𝕜 n f x‖ :=
  (L.norm_iteratedFDeriv_comp_left hf hn).trans <| by
    gcongr
    exact L.opNorm_le_bound hC hL

end ContinuousLinearMap

/-- If `f : E → F →L[𝕜] G` is `C^n` at `x` and, for every `u`, the `n`-th iterated derivative at
`x` of `y ↦ f y u` has norm at most `C * ‖u‖`, with `0 ≤ C`, then the `n`-th iterated derivative
of `f` at `x` has norm at most `C`. This is a converse of Mathlib's
`norm_iteratedFDeriv_clm_apply_const`. -/
theorem norm_iteratedFDeriv_le_of_forall_clm_apply_le {f : E → F →L[𝕜] G} {x : E} {n : ℕ}
    {C : ℝ} (hf : ContDiffAt 𝕜 n f x) (hC : 0 ≤ C)
    (h : ∀ u, ‖iteratedFDeriv 𝕜 n (fun y ↦ f y u) x‖ ≤ C * ‖u‖) :
    ‖iteratedFDeriv 𝕜 n f x‖ ≤ C := by
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun m ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hC (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) fun u ↦ ?_
  -- The `n`-th derivative of `y ↦ f y u` is that of `f` evaluated at `u`.
  have heq : iteratedFDeriv 𝕜 n (fun y ↦ f y u) x m = iteratedFDeriv 𝕜 n f x m u :=
    congrArg (fun L ↦ L m)
      ((ContinuousLinearMap.apply 𝕜 G u).iteratedFDeriv_comp_left hf le_rfl)
  rw [← heq]
  refine ((ContinuousMultilinearMap.le_opNorm _ m).trans
    (mul_le_mul_of_nonneg_right (h u) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).trans_eq ?_
  ring

/-- On a compact subset `K` of an open set `s`, one nonnegative constant bounds the norms of the
iterated derivatives of order at most `n` of every map `u a` of a finite family of maps that are
`C^n` on `s`, at every point of `K`. -/
theorem ContDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen_of_finite {α : Type*} [Finite α]
    {u : α → E → F} {s K : Set E} {n : ℕ} (hu : ∀ a, ContDiffOn 𝕜 n (u a) s) (hs : IsOpen s)
    (hK : IsCompact K) (hKs : K ⊆ s) :
    ∃ A, 0 ≤ A ∧ ∀ a, ∀ i ≤ n, ∀ z ∈ K, ‖iteratedFDeriv 𝕜 i (u a) z‖ ≤ A := by
  have := Fintype.ofFinite α
  choose A hA0 hA using fun a ↦ (hu a).exists_nonneg_bound_iteratedFDeriv_of_isOpen hs hK hKs
  exact ⟨∑ a, A a, Finset.sum_nonneg fun a _ ↦ hA0 a, fun a i hi z hz ↦
    (hA a i hi z hz).trans (Finset.single_le_sum (fun a _ ↦ hA0 a) (Finset.mem_univ a))⟩

end
