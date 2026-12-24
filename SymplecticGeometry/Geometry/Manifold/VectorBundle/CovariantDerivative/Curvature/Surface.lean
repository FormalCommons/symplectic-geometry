/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Covariant derivatives along the parameter curves of a parametrized surface (from Tau Ceti)

This file is a part of Tau Ceti's file
`TauCeti/Geometry/Manifold/VectorBundle/CovariantDerivative/Curvature/Surface.lean`, copied from
Tau Ceti at commit `9417c6f053b8881b189573ee368b2d9a9610d05a`, the commit that the library pins.
Tau Ceti keeps these declarations `private`, at that commit and on its main branch, so no other
file can use them.

For a parametrized surface `f : ℝ → ℝ → M` and a tangent field `V` along it, they identify the
covariant derivative of `V` along a curve in the parameter plane, and in particular along the two
families of parameter curves, with Tau Ceti's covariant derivative
`CovariantDerivative.alongMap` along the uncurried surface, in the direction of the velocity of
that curve, `∂_q = (1, 0)` or `∂_r = (0, 1)`:

* `CovariantDerivative.alongCurve_comp_eq_alongMap`,
* `CovariantDerivative.alongCurve_fst_eq_alongMap`,
* `CovariantDerivative.alongCurve_snd_eq_alongMap`.

Changes from Tau Ceti's file: only these three declarations are copied, and they are public
here, where Tau Ceti has them `private`, since
`SymplecticGeometry/Geometry/Manifold/VectorBundle/CovariantDerivative/AlongCurve/Continuous.lean`
uses them; the imports are those that they need, and the sections are closed at the end of the
file. Their statements, proofs, docstrings, names and the variables that they use are Tau
Ceti's. A move of Tau Ceti keeps this file until Tau Ceti makes these declarations public.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Proposition 7.5.
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 4, Lemma 4.1.
-/

public section

open Bundle Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]
  {f : ℝ → ℝ → M} {W : ∀ q r, TangentSpace I (f q r)} {u v : ℝ}

omit [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- Along a curve `γ` in the parameter plane with velocity `d` at `t`, covariant differentiation of
a field on a parametrized surface is covariant differentiation along the uncurried surface in the
direction `d`. -/
theorem alongCurve_comp_eq_alongMap {V : Π z : ℝ × ℝ, TangentSpace I (f z.1 z.2)}
    {γ : ℝ → ℝ × ℝ} {d : ℝ × ℝ} {t : ℝ} (hγ : HasDerivAt γ d t)
    (hV : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (f z.1 z.2) (V z)) (γ t)) :
    alongCurve cov ((fun z : ℝ × ℝ ↦ f z.1 z.2) ∘ γ) (fun s ↦ V (γ s)) t =
      cov.alongMap 𝓘(ℝ, ℝ × ℝ) (fun z : ℝ × ℝ ↦ f z.1 z.2) V (γ t) d := by
  have h := alongMap_curveVelocity (f := fun z : ℝ × ℝ ↦ f z.1 z.2) cov V
    hγ.differentiableAt.mdifferentiableAt hV
  rw [curveVelocity_eq_deriv, hγ.deriv] at h
  exact h.symm

omit [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- Along the second-parameter curve through `(q, r)`, covariant differentiation of a field on a
parametrized surface is covariant differentiation along the uncurried surface in the direction
`∂_r = (0, 1)`. -/
theorem alongCurve_snd_eq_alongMap {V : Π z : ℝ × ℝ, TangentSpace I (f z.1 z.2)}
    {q r : ℝ} (hV : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (f z.1 z.2) (V z)) (q, r)) :
    alongCurve cov (f q) (fun r ↦ V (q, r)) r =
      cov.alongMap 𝓘(ℝ, ℝ × ℝ) (fun z : ℝ × ℝ ↦ f z.1 z.2) V (q, r) ((0 : ℝ), (1 : ℝ)) :=
  alongCurve_comp_eq_alongMap cov (γ := fun t ↦ (q, t)) (d := ((0 : ℝ), (1 : ℝ)))
    ((hasDerivAt_const r q).prodMk (hasDerivAt_id r)) hV

omit [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- Along the first-parameter curve through `(q, r)`, covariant differentiation of a field on a
parametrized surface is covariant differentiation along the uncurried surface in the direction
`∂_q = (1, 0)`. -/
theorem alongCurve_fst_eq_alongMap {V : Π z : ℝ × ℝ, TangentSpace I (f z.1 z.2)}
    {q r : ℝ} (hV : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (f z.1 z.2) (V z)) (q, r)) :
    alongCurve cov (fun q ↦ f q r) (fun q ↦ V (q, r)) q =
      cov.alongMap 𝓘(ℝ, ℝ × ℝ) (fun z : ℝ × ℝ ↦ f z.1 z.2) V (q, r) ((1 : ℝ), (0 : ℝ)) :=
  alongCurve_comp_eq_alongMap cov (γ := fun t ↦ (t, r)) (d := ((1 : ℝ), (0 : ℝ)))
    ((hasDerivAt_id q).prodMk (hasDerivAt_const q r)) hV

end CovariantDerivative

end

end
