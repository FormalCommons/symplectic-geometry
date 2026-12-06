/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic

/-!
# Pullback within a set: values on one and two vectors

The pullback within a set `s` of a one-form `α` by `f`, at `x` on a single vector `v`, is
`α_{f x}` on the derivative of `f` within `s` at `x` applied to `v`
(`TauCeti.mpullbackWithin_apply_one`). For a two-form on a pair of vectors `a, b`, it is
`α_{f x}` on the two derivatives within `s` (`TauCeti.mpullbackWithin_apply_pair`). These are
Tau Ceti's `TauCeti.mpullback_apply_one` and `TauCeti.mpullback_apply_pair`, with the same proofs,
for the derivative within a set. They read Tau Ceti's `TauCeti.mpullbackWithin_apply` on vectors
written as `![v]` and `![a, b]`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 11.
-/

public section

namespace TauCeti

variable {E H M E' H' M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The pullback within `s` of a one-form `α` by `f`, evaluated at `x` on a tangent vector `v`,
is `α` at `f x` evaluated on the derivative of `f` within `s` at `x` applied to `v`. -/
theorem mpullbackWithin_apply_one (f : M → M') (s : Set M) (α : RoughForm I' M' F 1) (x : M)
    (v : TangentSpace I x) :
    mpullbackWithin I I' f s α x ![v] = α (f x) ![mfderivWithin I I' f s x v] := by
  rw [mpullbackWithin_apply]
  congr 1
  funext i
  fin_cases i
  rfl

/-- The pullback within `s` of a two-form `α` by `f`, evaluated at `x` on a pair of tangent
vectors `a, b`, is `α` at `f x` evaluated on the derivatives of `f` within `s` at `x`
applied to `a` and `b`. -/
theorem mpullbackWithin_apply_pair (f : M → M') (s : Set M) (α : RoughForm I' M' F 2) (x : M)
    (a b : TangentSpace I x) :
    mpullbackWithin I I' f s α x ![a, b] =
      α (f x) ![mfderivWithin I I' f s x a, mfderivWithin I I' f s x b] := by
  rw [mpullbackWithin_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

end TauCeti

end
