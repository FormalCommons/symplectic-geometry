/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# The velocity field of a family of charts, and the chain rule

Let `κ : ℝ × F → M` be a family of maps `κ t = κ (t, ·)` from a real normed space `F` to a
manifold `M`, such as the periodic family of Darboux charts along a loop of
`TauCeti.SmoothForm.IsClosed.exists_periodic_isSymplecticMapOn_mfderiv_eq`
(`Darboux/Loop.lean`). Where the differential `d κ_t (y)` of `κ t` is invertible, the
derivative `∂ₜ κ (t, y)` of the family in the parameter, the velocity
`TauCeti.Manifold.curveVelocity` of the curve `s ↦ κ (s, y)`, is the image under `d κ_t (y)` of a
unique vector `Y_t (y)` of `F`: the velocity field of the family read in the charts. A curve
`t ↦ κ (t, v t)` then has velocity `d κ_t (v t) (v' t + Y_t (v t))`. These are the first steps
in reading Floer's equation on `M` in such a family of charts, towards the exponential decay of
Floer cylinders at their ends (see [Salamon1999], Lecture 2).

## Main definitions

* `SymplecticGeometry.Floer.loopChartField I κ t y`: the vector `(d κ_t (y))⁻¹ (∂ₜ κ (t, y))`
  of `F`, with `Y_t (y) = 0` where `d κ_t (y)` is not invertible (`ContinuousLinearMap.inverse`).

## Main results

* `SymplecticGeometry.Floer.loopChartField_eq_iff`: where `d κ_t (y)` is invertible, `Y_t (y)` is
  the unique vector that `d κ_t (y)` sends to `∂ₜ κ (t, y)`; and
  `SymplecticGeometry.Floer.mfderiv_apply_loopChartField`: `d κ_t (y) (Y_t (y)) = ∂ₜ κ (t, y)`.
  For the family above, `d κ_t (y)` is invertible on the ball by
  `TauCeti.SmoothTwoForm.IsSymplecticMapOn.isInvertible_mfderiv`
  (`Manifold/SymplecticMap.lean`): each `κ t` is symplectic there from `ω₀.constSmooth`, and the
  models `F` and `E` have the same finite dimension since each `κ t` is bijective.
* `SymplecticGeometry.Floer.periodic_loopChartField`: `Y` has period `c` in `t` when `κ` has.
* `SymplecticGeometry.Floer.curveVelocity_comp_eq_mfderiv_apply_add_loopChartField`: the chain
  rule `∂ₜ (κ (t, v t)) = d κ_t (v t) (v' t + Y_t (v t))`, a case of Tau Ceti's
  `TauCeti.Manifold.curveVelocity_apply_curve`.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999]
-/

public section

open Function TauCeti.Manifold
open scoped Manifold


namespace SymplecticGeometry.Floer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **velocity field** of a family of maps `κ t = κ (t, ·) : F → M`, read in the maps: at
`(t, y)`, the vector `Y_t (y) = (d κ_t (y))⁻¹ (∂ₜ κ (t, y))` of `F`, where `d κ_t (y)` is the
differential of `κ t` at `y` and `∂ₜ κ (t, y)` the velocity of `s ↦ κ (s, y)` at `t`. Where
`d κ_t (y)` is not invertible, `ContinuousLinearMap.inverse` gives `0`. -/
noncomputable def loopChartField (κ : ℝ × F → M) (t : ℝ) (y : F) : F :=
  (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y : F →L[ℝ] E).inverse
    (curveVelocity I (fun s ↦ κ (s, y)) t)

theorem loopChartField_def (κ : ℝ × F → M) (t : ℝ) (y : F) :
    loopChartField I κ t y = (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y : F →L[ℝ] E).inverse
      (curveVelocity I (fun s ↦ κ (s, y)) t) :=
  (rfl)

variable {I}

/-- Where the differential `d κ_t (y)` is invertible, it carries the velocity field `Y_t (y)` to
the velocity `∂ₜ κ (t, y)` of the family in the parameter. -/
theorem mfderiv_apply_loopChartField {κ : ℝ × F → M} {t : ℝ} {y : F}
    (h : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible) :
    mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y (loopChartField (F := F) I κ t y) =
      curveVelocity I (fun s ↦ κ (s, y)) t :=
  h.self_apply_inverse _

/-- Where the differential `d κ_t (y)` is invertible, the velocity field `Y_t (y)` is the only
vector that `d κ_t (y)` sends to the velocity `∂ₜ κ (t, y)` of the family in the parameter. -/
theorem loopChartField_eq_iff {κ : ℝ × F → M} {t : ℝ} {y w : F}
    (h : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible) :
    loopChartField (F := F) I κ t y = w ↔
      mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y w = curveVelocity I (fun s ↦ κ (s, y)) t := by
  refine ⟨fun hw ↦ hw ▸ mfderiv_apply_loopChartField h, fun hw ↦ ?_⟩
  rw [loopChartField_def, ← hw]
  exact h.inverse_apply_self w

/-- The velocity field of a family of period `c` in the parameter has period `c`. -/
theorem periodic_loopChartField {κ : ℝ × F → M} {c : ℝ} (hκ : ∀ t y, κ (t + c, y) = κ (t, y)) :
    Periodic (loopChartField I κ) c := fun t ↦ by
  ext y
  have hp : Periodic (fun s ↦ κ (s, y)) c := fun s ↦ hκ s y
  rw [loopChartField_def, loopChartField_def, funext fun z ↦ hκ t z, hp.curveVelocity_add]
  -- The two sides differ only in the base points of the tangent spaces in the types,
  -- `κ (t + c, y)` against `κ (t, y)`, which are equal by `hκ`.
  rfl

/-- **The chain rule in a family of maps.** If `κ` is differentiable at `(t, v t)`, the curve `v`
is differentiable at `t` and `d κ_t (v t)` is invertible, then the velocity of
`s ↦ κ (s, v s)` at `t` is `d κ_t (v t) (v' t + Y_t (v t))`. -/
theorem curveVelocity_comp_eq_mfderiv_apply_add_loopChartField {κ : ℝ × F → M} {v : ℝ → F}
    {t : ℝ} (hκ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, F)) I κ (t, v t))
    (hv : DifferentiableAt ℝ v t)
    (h : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) (v t)).IsInvertible) :
    curveVelocity I (fun s ↦ κ (s, v s)) t =
      mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) (v t)
        (deriv v t + loopChartField (F := F) I κ t (v t)) := by
  refine (curveVelocity_apply_curve (f := Function.curry κ) hκ hv.mdifferentiableAt).trans ?_
  -- Tau Ceti's lemma is stated for `Function.curry κ`; restate it with `κ`, as this goal is.
  change curveVelocity I (fun s ↦ κ (s, v t)) t +
      mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) (v t) (curveVelocity 𝓘(ℝ, F) v t) = _
  rw [curveVelocity_eq_deriv, ← mfderiv_apply_loopChartField h, add_comm]
  -- `map_add` does not rewrite here: the argument of `d κ_t (v t)` lives in
  -- `TangentSpace 𝓘(ℝ, F) (v t)`, which is `F` only up to unfolding.
  exact (map_add _ _ _).symm

end SymplecticGeometry.Floer

end
