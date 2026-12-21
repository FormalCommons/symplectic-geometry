/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.ODE.Linear
import TauCeti.Analysis.ODE.ExponentialDichotomy
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.Idempotent

/-!
# Exponential dichotomies split the space

If the flow of an operator `A` on a Banach space has an exponential dichotomy, given by an
idempotent `P` commuting with `A` together with forward bounds on the range of `P` and backward
bounds on its kernel, then the stable and unstable subspaces of `A` are complementary. This
follows from Tau Ceti's `ContinuousLinearMap.range_eq_stableSubspace_of_exponential_bounds` and
`ContinuousLinearMap.range_id_sub_eq_unstableSubspace_of_exponential_bounds`, since the range and
the kernel of an idempotent are complementary.

For a hyperbolic operator on a finite-dimensional space, the same splitting is Tau Ceti's
`ContinuousLinearMap.isCompl_stableSubspace_unstableSubspace_of_aeval_eq_zero`.

## Main results

* `ContinuousLinearMap.ker_eq_unstableSubspace_of_exponential_bounds`: the kernel of an idempotent
  giving an exponential dichotomy of `A` is the unstable subspace of `A`.
* `ContinuousLinearMap.isCompl_stableSubspace_unstableSubspace_of_exponential_bounds`: the stable
  and unstable subspaces of an operator whose flow has an exponential dichotomy are
  complementary.
* `ContinuousLinearMap.forward_exponential_bound_neg_one_sub` and
  `ContinuousLinearMap.backward_exponential_bound_neg_one_sub`: backward bounds of `A` on the
  kernel of `P` are forward bounds of `-A` on the range of `1 - P`, and forward bounds of `A`
  on the range of `P` are backward bounds of `-A` on the kernel of `1 - P`.
* `ContinuousLinearMap.exponential_bounds_neg_one_sub`: if an idempotent `P` commuting with `A`
  gives an exponential dichotomy of `A`, then `1 - P` is an idempotent commuting with `-A` that
  gives one of `-A`, with the same constants.
-/

public section

open NormedSpace
open scoped NNReal

namespace ContinuousLinearMap

section Complete

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- If an idempotent `P` commuting with `A` gives an exponential dichotomy of the flow of `A`
with rate `α > 0`, then the kernel of `P` is the unstable subspace of `A`. This is Tau Ceti's
`ContinuousLinearMap.range_id_sub_eq_unstableSubspace_of_exponential_bounds`, since the kernel
of `P` is the range of `1 - P`. -/
theorem ker_eq_unstableSubspace_of_exponential_bounds {A P : X →L[ℝ] X} {K α : ℝ≥0}
    (hα : 0 < α) (hP : IsIdempotentElem P) (hAP : Commute A P)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : X, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    P.ker = A.unstableSubspace := by
  rw [IsIdempotentElem.ker_eq_range_one_sub hP, one_def,
    range_id_sub_eq_unstableSubspace_of_exponential_bounds (NNReal.coe_pos.2 hα) hP hAP hs hu]

/-- If an idempotent `P` commuting with `A` gives an exponential dichotomy of the flow of `A`
with rate `α > 0`, then the stable and unstable subspaces of `A` are complementary. -/
theorem isCompl_stableSubspace_unstableSubspace_of_exponential_bounds {A P : X →L[ℝ] X}
    {K α : ℝ≥0} (hα : 0 < α) (hP : IsIdempotentElem P) (hAP : Commute A P)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : X, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    IsCompl A.stableSubspace A.unstableSubspace := by
  rw [← range_eq_stableSubspace_of_exponential_bounds (NNReal.coe_pos.2 hα) hP hAP hs hu,
    ← ker_eq_unstableSubspace_of_exponential_bounds hα hP hAP hs hu]
  exact IsIdempotentElem.isCompl hP

end Complete

section Neg

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Backward bounds of `A` give forward bounds of `-A`.** If the flow of `A` decays backward
in time on the kernel of `P`, with `‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖` for
`t ≤ 0`, then the flow of `-A` decays forward in time on the range of `1 - P`, with the same
constants. -/
theorem forward_exponential_bound_neg_one_sub {A P : X →L[ℝ] X} {K α : ℝ}
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : X, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    ∀ t : ℝ, 0 ≤ t → ∀ v : X,
      ‖exp (t • -A) ((1 - P) v)‖ ≤ K * Real.exp (-α * t) * ‖v‖ := fun t ht v ↦ by
  simpa [smul_neg, ← neg_smul] using hu (-t) (neg_nonpos.2 ht) v

/-- **Forward bounds of `A` give backward bounds of `-A`.** If the flow of `A` decays forward in
time on the range of `P`, with `‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖` for `t ≥ 0`,
then the flow of `-A` decays backward in time on the kernel of `1 - P`, with the same
constants. -/
theorem backward_exponential_bound_neg_one_sub {A P : X →L[ℝ] X} {K α : ℝ}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) :
    ∀ t : ℝ, t ≤ 0 → ∀ v : X,
      ‖exp (t • -A) (v - (1 - P) v)‖ ≤ K * Real.exp (α * t) * ‖v‖ := fun t ht v ↦ by
  simpa [smul_neg, ← neg_smul] using hs (-t) (neg_nonneg.2 ht) v

/-- **Reversing time swaps the two sides of an exponential dichotomy.** If an idempotent `P`
commuting with `A` gives an exponential dichotomy of the flow of `A`, with forward bounds on the
range of `P` and backward bounds on its kernel, then `1 - P` is an idempotent commuting with `-A`
that gives one of the flow of `-A`, with the same constants. -/
theorem exponential_bounds_neg_one_sub {A P : X →L[ℝ] X} {K α : ℝ} (hP : IsIdempotentElem P)
    (hAP : Commute A P)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : X, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    IsIdempotentElem (1 - P) ∧ Commute (-A) (1 - P) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ v : X,
      ‖exp (t • -A) ((1 - P) v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
    (∀ t : ℝ, t ≤ 0 → ∀ v : X,
      ‖exp (t • -A) (v - (1 - P) v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :=
  ⟨hP.one_sub, ((Commute.one_right _).sub_right hAP).neg_left,
    forward_exponential_bound_neg_one_sub hu, backward_exponential_bound_neg_one_sub hs⟩

end Neg

end ContinuousLinearMap

end
