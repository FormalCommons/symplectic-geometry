/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Normed.Operator.ComplexBilinearPart
public import TauCeti.Analysis.Complex.LeviForm.Basic
import TauCeti.Analysis.Calculus.SecondOrderExpansion

/-!
# Holomorphic charts for quantitative transversality

This file collects the local coordinates that Giroux–Pardon use at the points of a compact set of
a Stein manifold. It starts with the one-chart form of their Lemma 2.6: the second-order Taylor
polynomial of a real function on a complex normed space splits into the real part of a
holomorphic polynomial and the Levi form.

For `f : V → ℝ` and a point `x`, `SymplecticGeometry.holomorphicTwoJet f x` is the holomorphic
polynomial `z ↦ f x + ∂f(x)(z - x) + Q(z - x)`, where the complex-linear term is the
complex-linear extension `StrongDual.extendRCLike` of the real differential of `f` at `x`, and `Q`
is the complex quadratic form of the complex-bilinear part
`ContinuousLinearMap.complexBilinearPart` of the second derivative of `f` at `x` (in coordinates,
the constant, `z_i` and `z_i z_j` terms of the Taylor polynomial). It is complex differentiable
(`SymplecticGeometry.differentiable_holomorphicTwoJet`). By Tau Ceti's second-order Taylor
expansion `ContDiffAt.isLittleO_sub_taylor_two` and the splitting
`ContinuousLinearMap.re_complexBilinearPart_apply_self_add_re_leviForm_apply_self`, for `f` of
class `C²` at `x` the function `f` minus the Levi form of `f` at `x` on `z - x` differs from the
real part of `holomorphicTwoJet f x` by `o(‖z - x‖²)`
(`SymplecticGeometry.isLittleO_re_holomorphicTwoJet_sub`).

## Main results

* `SymplecticGeometry.exists_holomorphic_re_sub_le`: if the Levi form of a function `φ` of class
  `C²` at `0` is the identity at `0`, then for every `ε > 0` there is a ball about `0` on which
  `|Re u z - (φ z - ‖z‖²)| ≤ ε ‖z‖²`, for the holomorphic polynomial `u = holomorphicTwoJet φ 0`.

Giroux and Pardon state their lemma for a smooth strictly plurisubharmonic germ `φ` on `ℂⁿ`,
with `½ d_φ(z, 0)²` in the place of `‖z‖²`, where `d_φ` is the distance of the Kähler metric of
`φ`, and find `u` by the same reduction to the degree-two Taylor polynomial. Here the
coordinates are normalized instead, so that the Levi form of `φ` at `0` is the identity on the
diagonal, and the Euclidean norm replaces `d_φ`; the space is any complex normed space, and
only the `C²` regularity of `φ` at `0` is used.

## References

* [E. Giroux and J. Pardon, *Existence of Lefschetz fibrations on Stein and Weinstein
  domains*][GirouxPardon2017], Lemma 2.6 and the start of §3.
-/

public section

open Asymptotics Complex Filter Metric TauCeti
open scoped Topology

namespace SymplecticGeometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The **holomorphic part of the 2-jet** of a real function `f` at `x`: the holomorphic
polynomial `z ↦ f x + ∂f(x)(z - x) + Q(z - x)`, whose linear term is the complex-linear extension
of the real differential of `f` at `x` and whose quadratic term `Q` is the complex-bilinear part
of the second derivative of `f` at `x` on the diagonal. -/
noncomputable def holomorphicTwoJet (f : V → ℝ) (x z : V) : ℂ :=
  f x + StrongDual.extendRCLike (fderiv ℝ f x) (z - x) +
    ContinuousLinearMap.complexBilinearPart (fderiv ℝ (fderiv ℝ f) x) (z - x) (z - x)

theorem holomorphicTwoJet_def (f : V → ℝ) (x z : V) :
    holomorphicTwoJet f x z = f x + StrongDual.extendRCLike (fderiv ℝ f x) (z - x) +
      ContinuousLinearMap.complexBilinearPart (fderiv ℝ (fderiv ℝ f) x) (z - x) (z - x) :=
  (rfl)

/-- The holomorphic part of the 2-jet of `f` at `x` takes the value `f x` at `x`. -/
@[simp]
theorem holomorphicTwoJet_self (f : V → ℝ) (x : V) : holomorphicTwoJet f x x = f x := by
  simp [holomorphicTwoJet_def]

/-- The holomorphic part of the 2-jet is complex differentiable. -/
theorem differentiable_holomorphicTwoJet (f : V → ℝ) (x : V) :
    Differentiable ℂ (holomorphicTwoJet f x) := by
  have hsub : Differentiable ℂ fun z : V ↦ z - x := differentiable_id.sub_const x
  rw [show holomorphicTwoJet f x = _ from funext (holomorphicTwoJet_def f x)]
  exact ((differentiable_const _).add ((StrongDual.extendRCLike (fderiv ℝ f x)).differentiable.comp
    hsub)).add ((ContinuousLinearMap.complexBilinearPart
      (fderiv ℝ (fderiv ℝ f) x)).isBoundedBilinearMap.differentiable.comp (hsub.prodMk hsub))

/-- The real part of the holomorphic part of the 2-jet of `f` at `x`: the value and the
differential of `f` at `x`, and the part of its second-order term that changes sign under
`v ↦ I • v`. -/
theorem re_holomorphicTwoJet (f : V → ℝ) (x z : V) :
    (holomorphicTwoJet f x z).re = f x + fderiv ℝ f x (z - x) +
      (fderiv ℝ (fderiv ℝ f) x (z - x) (z - x) -
        fderiv ℝ (fderiv ℝ f) x (I • (z - x)) (I • (z - x))) / 4 := by
  have h : (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f x) (z - x)).re = fderiv ℝ f x (z - x) :=
    StrongDual.re_extendRCLike_apply (𝕜 := ℂ) _ _
  rw [holomorphicTwoJet_def, add_re, add_re, ofReal_re, h,
    ContinuousLinearMap.re_complexBilinearPart_apply]

/-- For `f` of class `C²` at `x`, the real part of the holomorphic part of the 2-jet of `f` at
`x` agrees with `f` minus the Levi form of `f` at `x` on `z - x` up to `o(‖z - x‖²)`. -/
theorem isLittleO_re_holomorphicTwoJet_sub {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x) :
    (fun z ↦ (holomorphicTwoJet f x z).re - (f z - (leviForm f x (z - x) (z - x)).re))
      =o[𝓝 x] fun z ↦ ‖z - x‖ ^ 2 := by
  refine (hf.isLittleO_sub_taylor_two.neg_left).congr_left fun z ↦ ?_
  have h := ContinuousLinearMap.re_complexBilinearPart_apply_self_add_re_leviForm_apply_self
    (fderiv ℝ (fderiv ℝ f) x) (z - x)
  rw [← leviForm_def] at h
  rw [re_holomorphicTwoJet, smul_eq_mul]
  rw [ContinuousLinearMap.re_complexBilinearPart_apply] at h
  linarith

/-- **The one-chart form of Giroux–Pardon's Lemma 2.6.** Let `φ` be a real function of class
`C²` at `0` of a complex normed space whose Levi form at `0` is the identity on the diagonal.
Then for every `ε > 0` there is `r > 0` such that the real part of the holomorphic part
`holomorphicTwoJet φ 0` of the 2-jet of `φ` at `0` satisfies
`|Re u z - (φ z - ‖z‖²)| ≤ ε ‖z‖²` on the ball of radius `r` about `0`.

Giroux and Pardon take a smooth strictly plurisubharmonic germ on `ℂⁿ` and bound the error by
the distance `d_φ` of its Kähler metric, with `½ d_φ(z, 0)²` in the place of `‖z‖²`; here the
Levi form at `0` is normalized to the identity, the Euclidean norm replaces `d_φ`, and only the
`C²` regularity of `φ` at `0` is assumed. -/
theorem exists_holomorphic_re_sub_le {φ : V → ℝ} (hφ : ContDiffAt ℝ 2 φ 0)
    (hL : ∀ v, (leviForm φ 0 v v).re = ‖v‖ ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ z ∈ ball (0 : V) r,
      |(holomorphicTwoJet φ 0 z).re - (φ z - ‖z‖ ^ 2)| ≤ ε * ‖z‖ ^ 2 := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1
    ((isLittleO_re_holomorphicTwoJet_sub hφ).def hε)
  refine ⟨r, hr, fun z hz ↦ ?_⟩
  have hz' := h z hz
  simp only [sub_zero, hL, Real.norm_eq_abs, abs_pow, abs_norm] at hz'
  exact hz'

end SymplecticGeometry

end
