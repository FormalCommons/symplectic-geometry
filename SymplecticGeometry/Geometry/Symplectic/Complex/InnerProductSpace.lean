/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Real covectors and orthogonal complex structures
On a real inner product space `V`, take a norm-preserving `J : AlmostComplexStructure V`.
Let `J` be an almost complex structure on a real inner product space `V` that preserves norms.
For a continuous real covector `a` on `V`, the pair `(a v, a (J v))` has Euclidean length at most
`‖a‖ ‖v‖` (`TauCeti.AlmostComplexStructure.sq_add_sq_apply_le`). In other words, the
complex-valued covector `v ↦ a v - i a (J v)` has the same operator norm as `a`.

The proof needs neither completeness nor the Riesz representation of `a`. Since `v` and `J v` are
orthogonal of equal norm (Tau Ceti's `TauCeti.AlmostComplexStructure.inner_self_apply`), the
vector `u = a v • v + a (J v) • J v` has `‖u‖ = s ‖v‖` and `a u = s ^ 2`, with
`s ^ 2 = a v ^ 2 + a (J v) ^ 2`, and `a u ≤ ‖a‖ ‖u‖` gives the bound. With the Riesz vector of
`a`, this is Tau Ceti's `TauCeti.AlmostComplexStructure.inner_sq_add_inner_sq_le`.

The bound is a step in the proof of Lemma 12 of [Giroux2017], where it computes the norms of the
`(1,0)`- and `(0,1)`-parts of a rank-one one-form.

## Main results

* `TauCeti.AlmostComplexStructure.sq_add_sq_apply_le`: `a v ^ 2 + a (J v) ^ 2 ≤ ‖a‖² ‖v‖²`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B.
-/

public section

namespace TauCeti.AlmostComplexStructure

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For an almost complex structure `J` that preserves norms and a continuous real covector `a`,
`a v ^ 2 + a (J v) ^ 2 ≤ ‖a‖ ^ 2 * ‖v‖ ^ 2`. -/
theorem sq_add_sq_apply_le {J : AlmostComplexStructure V} (hJ : ∀ v, ‖J v‖ = ‖v‖)
    (a : V →L[ℝ] ℝ) (v : V) : a v ^ 2 + a (J v) ^ 2 ≤ ‖a‖ ^ 2 * ‖v‖ ^ 2 := by
  have hinner (v w : V) : ⟪J v, J w⟫ = ⟪v, w⟫ :=
    ({ J.toLinearMap with norm_map' := hJ } : V →ₗᵢ[ℝ] V).inner_map_map v w
  set s := a v ^ 2 + a (J v) ^ 2
  have hs0 : 0 ≤ s := by positivity
  set u := a v • v + a (J v) • J v
  have hau : a u = s := by simp [u, s, smul_eq_mul, sq]
  have hu : ‖u‖ ^ 2 = s * ‖v‖ ^ 2 := by
    simp only [u, norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
      J.inner_self_apply hinner, hJ, Real.norm_eq_abs, mul_pow, sq_abs, s]
    ring
  have hle : s ≤ ‖a‖ * ‖u‖ := hau ▸ (le_abs_self _).trans (a.le_opNorm u)
  have hsq : s ^ 2 ≤ ‖a‖ ^ 2 * (s * ‖v‖ ^ 2) := by
    rw [← hu, ← mul_pow]
    exact pow_le_pow_left₀ hs0 hle 2
  rcases hs0.eq_or_lt with h | h
  · rw [← h]; positivity
  · nlinarith

end TauCeti.AlmostComplexStructure

end
