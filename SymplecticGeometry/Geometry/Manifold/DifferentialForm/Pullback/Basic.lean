/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic

/-!
# Pullback of rough forms: values at a point and on a few vectors

The pullback within a set `s` of a one-form `α` by `f`, at `x` on a single vector `v`, is
`α_{f x}` on the derivative of `f` within `s` at `x` applied to `v`
(`TauCeti.mpullbackWithin_apply_one`). For a two-form on a pair of vectors `a, b`, it is
`α_{f x}` on the two derivatives within `s` (`TauCeti.mpullbackWithin_apply_pair`). These are
Tau Ceti's `TauCeti.mpullback_apply_one` and `TauCeti.mpullback_apply_pair`, with the same proofs,
for the derivative within a set. They read Tau Ceti's `TauCeti.mpullbackWithin_apply` on vectors
written as `![v]` and `![a, b]`.

On three vectors `![u, v, w]`, the pullback of a three-form by `f` is the form at `f x` on their
images under the differential of `f` at `x` (`TauCeti.mpullback_apply_triple`), as Tau Ceti's
`TauCeti.mpullback_apply_pair` says for two-forms.

At a point `x`, the pullback of a form `φ` by `f` is `φ (f x)` composed with the differential of
`f` at `x` (`TauCeti.mpullback_apply_eq_compContinuousLinearMap`). The statement is on the tangent
spaces, so that Mathlib's bound `ContinuousAlternatingMap.norm_compContinuousLinearMap_le` applies
with their norms, such as Riemannian ones; Tau Ceti's
`TauCeti.mpullback_apply_eq_compContinuousLinearMapCLM` states the same equality on the model
spaces. So two maps with the same value and the same differential at `x` pull every form back to
the same value at `x` (`TauCeti.mpullback_apply_eq_of_mfderiv_eq`).

On a basis `c` of the tangent space at `x`, the pullback takes the value of `φ (f x)` on the
image of `c` under the differential, when that is given as a linear equivalence
(`TauCeti.mpullback_apply_basis_map`). A map that is the identity near `x` leaves the value of
every form at `x` unchanged (`Filter.EventuallyEq.mpullback_apply_eq_self`). Pullback commutes
with negation (`TauCeti.mpullback_neg`), as Tau Ceti's `TauCeti.mpullback_sub` says for subtraction.

All of these are statements about rough forms: they need only Tau Ceti's evaluation lemmas
`TauCeti.mpullback_apply` and `TauCeti.mpullbackWithin_apply`, and no smoothness.

## Main results

* `Filter.EventuallyEq.mpullback_apply_eq_self`: pulling back along a map that is the identity
  near `x` does not change the value of a form at `x`.
* `TauCeti.mpullback_apply_basis_map`: the pullback at `x` on a basis `c` is `φ (f x)` on the
  image of `c` under the differential, when that is a linear equivalence.
* `TauCeti.mpullback_neg`: the pullback of `-φ` is minus the pullback of `φ`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 11.
-/

public section

open scoped Manifold Topology

namespace TauCeti

variable {E H M E' H' M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {k : ℕ}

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

/-- At a point `x`, the pullback of `φ` along `f` is `φ (f x)` composed with the differential of
`f` at `x`, as an alternating map on the tangent space at `x`. -/
theorem mpullback_apply_eq_compContinuousLinearMap (f : M → M') (φ : RoughForm I' M' F k)
    (x : M) :
    mpullback I I' f φ x = (φ (f x)).compContinuousLinearMap (mfderiv I I' f x) :=
  ContinuousAlternatingMap.ext fun v ↦ mpullback_apply f φ x v

/-- The pullback of a three-form at `x`, evaluated on three tangent vectors, is the form at `f x`
evaluated on their images under the differential of `f` at `x`; Tau Ceti's
`TauCeti.mpullback_apply_pair` is the same statement for two-forms. -/
theorem mpullback_apply_triple (f : M → M') (φ : RoughForm I' M' F 3) (x : M)
    (u v w : TangentSpace I x) :
    mpullback I I' f φ x ![u, v, w] =
      φ (f x) ![mfderiv I I' f x u, mfderiv I I' f x v, mfderiv I I' f x w] := by
  rw [mpullback_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Two maps with the same value and the same differential at `x` pull a form back to the same
value at `x`. -/
theorem mpullback_apply_eq_of_mfderiv_eq {f g : M → M'} {x : M} (h : f x = g x)
    (hd : mfderiv I I' f x = mfderiv I I' g x) (φ : RoughForm I' M' F k) :
    mpullback I I' f φ x = mpullback I I' g φ x := by
  rw [mpullback_apply_eq_compContinuousLinearMap, mpullback_apply_eq_compContinuousLinearMap, hd,
    h]

/-- A map that is the identity near `x` pulls every form back to a form with the same value at
`x`. -/
theorem _root_.Filter.EventuallyEq.mpullback_apply_eq_self {f : M → M} {x : M}
    (h : f =ᶠ[𝓝 x] id) (φ : RoughForm I M F k) : mpullback I I f φ x = φ x := by
  rw [h.mpullback_eq, mpullback_id]

/-- The pullback `f^* φ` at `x`, evaluated on a basis `c` of the tangent space at `x`, is `φ` at
`f x` evaluated on the image of `c` under a linear equivalence `e` whose underlying map is the
differential of `f` at `x`. -/
theorem mpullback_apply_basis_map {f : M → M'} {x : M}
    {e : TangentSpace I x ≃L[ℝ] TangentSpace I' (f x)}
    (he : (e : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = mfderiv I I' f x)
    (φ : RoughForm I' M' F k) (c : Module.Basis (Fin k) ℝ (TangentSpace I x)) :
    mpullback I I' f φ x c = φ (f x) (c.map e.toLinearEquiv) := by
  rw [mpullback_apply]
  congr 1
  funext i
  simp [← he]

/-- Pullback commutes with negation. -/
@[simp]
theorem mpullback_neg [IsTopologicalAddGroup F] (f : M → M') (φ : RoughForm I' M' F k) :
    mpullback I I' f (-φ) = -mpullback I I' f φ := by
  funext x
  ext v
  simp [mpullback_apply]

end TauCeti

end
