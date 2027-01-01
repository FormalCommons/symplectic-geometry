/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.HolomorphicTwoJet

/-!
# Holomorphic charts for quantitative transversality

This file collects the local coordinates that Giroux–Pardon use at the points of a compact set of
a Stein manifold. It starts with the one-chart form of their Lemma 2.6: near a point where the
Levi form of a real function is the identity, the function minus the squared norm is, to second
order, the real part of the holomorphic polynomial `SymplecticGeometry.holomorphicTwoJet`, whose
real part is the constant, linear and `(2,0) + (0,2)` part of the second-order Taylor polynomial.
The estimate comes from `SymplecticGeometry.isLittleO_re_holomorphicTwoJet_sub`; its form with
one radius for all points of a compact set is
`SymplecticGeometry.exists_pos_forall_abs_re_holomorphicTwoJet_sub_le`.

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

open Metric TauCeti

namespace SymplecticGeometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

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
