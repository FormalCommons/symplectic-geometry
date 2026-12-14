/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
import SymplecticGeometry.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.JetBounds
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Within

/-!
# Bounds on the derivatives of Christoffel symbols

Let `g : E → E →L[ℝ] E →L[ℝ] ℝ` be a field of bilinear forms on a real Banach space `E`, `C^(n+1)`
at `w` with `g w` invertible, and let `Γ = TauCeti.Manifold.christoffelSecondKind g` be its
Christoffel symbols of the second kind. Tau Ceti's
`TauCeti.Manifold.norm_iteratedFDeriv_christoffelSecondKind_apply_le` bounds the `n`-th derivative
at `w` of each component `y ↦ Γ y u v` by
`3 / 2 * ∑ i ≤ n, (n choose i) ‖Dⁱ (g⁻¹)(w)‖ ‖D^(n - i + 1) g(w)‖ * ‖u‖ * ‖v‖`. This file states
the same bound for the operator norm of the `n`-th derivative of `Γ` itself, and collapses the
sum when the derivatives of `g⁻¹` and of `g` have constant bounds.

The passage from the components to the operator norm is the argument of Tau Ceti's
`TauCeti.Manifold.exists_norm_iteratedFDeriv_christoffelSecondKind_opNorm_le`, which does it for
its existential constant. Here it is `norm_iteratedFDeriv_le_of_forall_clm_apply_le`, applied once
for each argument of `Γ`.

## Main results

* `SymplecticGeometry.norm_iteratedFDeriv_christoffelSecondKind_le`: the bound above, for the
  operator norm.
* `SymplecticGeometry.norm_iteratedFDeriv_christoffelSecondKind_le_of_forall_le`: the bound
  `3 / 2 * 2 ^ n * M₁ * M₂` when the derivatives of order at most `n` of `g⁻¹` are at most `M₁` and
  those of order `1` to `n + 1` of `g` are at most `M₂`.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 3: the Christoffel symbols of a nondegenerate metric.
-/

public section

open ContinuousLinearMap TauCeti.Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The Leibniz bound for the Christoffel symbols.** If a field of bilinear forms `g` on a real
Banach space `E` is `C^(n+1)` at `w` and `g w` is invertible, then the `n`-th derivative at `w` of
the Christoffel symbols `Γ` of `g` satisfies
`‖Dⁿ Γ(w)‖ ≤ 3 / 2 * ∑ i ≤ n, (n choose i) ‖Dⁱ (g⁻¹)(w)‖ ‖D^(n - i + 1) g(w)‖`. -/
theorem norm_iteratedFDeriv_christoffelSecondKind_le {g : E → E →L[ℝ] E →L[ℝ] ℝ} {w : E}
    (n : ℕ) (hg : ContDiffAt ℝ (n + 1) g w) (hinv : (g w).IsInvertible) :
    ‖iteratedFDeriv ℝ n (christoffelSecondKind g) w‖ ≤
      3 / 2 * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun y ↦ (g y).inverse) w‖ *
          ‖iteratedFDeriv ℝ (n - i + 1) g w‖ := by
  -- Tau Ceti's regularity of the Christoffel symbols within a set, for the whole space.
  have hΓ : ContDiffAt ℝ n (christoffelSecondKind g) w := by
    simpa [← contDiffWithinAt_univ, funext (christoffelSecondKindWithin_univ g)] using
      hg.contDiffWithinAt.christoffelSecondKindWithin uniqueDiffOn_univ (Set.mem_univ w) le_rfl
        hinv
  refine norm_iteratedFDeriv_le_of_forall_clm_apply_le hΓ (by positivity) fun u ↦ ?_
  refine norm_iteratedFDeriv_le_of_forall_clm_apply_le (hΓ.clm_apply contDiffAt_const)
    (by positivity) fun v ↦ ?_
  exact norm_iteratedFDeriv_christoffelSecondKind_apply_le n hg hinv u v

/-- **The Leibniz bound for the Christoffel symbols, with constant bounds.** If a field of
bilinear forms `g` on a real Banach space `E` is `C^(n+1)` at `w`, `g w` is invertible, and
`‖Dⁱ (g⁻¹)(w)‖ ≤ M₁` and `‖D^(i + 1) g(w)‖ ≤ M₂` for all `i ≤ n`, then the `n`-th derivative at
`w` of the Christoffel symbols `Γ` of `g` satisfies `‖Dⁿ Γ(w)‖ ≤ 3 / 2 * 2 ^ n * M₁ * M₂`. -/
theorem norm_iteratedFDeriv_christoffelSecondKind_le_of_forall_le
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {w : E} {n : ℕ} (hg : ContDiffAt ℝ (n + 1) g w)
    (hinv : (g w).IsInvertible) {M₁ M₂ : ℝ}
    (h₁ : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun y ↦ (g y).inverse) w‖ ≤ M₁)
    (h₂ : ∀ i ≤ n, ‖iteratedFDeriv ℝ (i + 1) g w‖ ≤ M₂) :
    ‖iteratedFDeriv ℝ n (christoffelSecondKind g) w‖ ≤ 3 / 2 * 2 ^ n * M₁ * M₂ := by
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (h₁ 0 (Nat.zero_le n))
  refine (norm_iteratedFDeriv_christoffelSecondKind_le n hg hinv).trans ?_
  calc
    _ ≤ 3 / 2 * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M₁ * M₂ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by norm_num)
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (h₁ i hin) (Nat.cast_nonneg _))
        (h₂ (n - i) (Nat.sub_le n i)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hM₁)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
        Nat.cast_pow, Nat.cast_ofNat]
      ring

end SymplecticGeometry

end
