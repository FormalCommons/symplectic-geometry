/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Periodic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod

/-!
# The velocity field of a family of charts, and the chain rule

Let `κ : ℝ × F → M` be a family of maps `κ t = κ (t, ·)` from a real normed space `F` to a
manifold `M`, such as the periodic family of Darboux charts along a loop of
`TauCeti.SmoothForm.IsClosed.exists_periodic_isSymplecticMapOn_mfderiv_eq`
(`Darboux/Loop.lean`). Where the differential `d κ_t (y)` of `κ t` is invertible, the
derivative `∂ₜ κ (t, y)` of the family in the parameter is the image under `d κ_t (y)` of a
unique vector `Y_t (y)` of `F`: the velocity field of the family read in the charts. A curve
`t ↦ κ (t, v t)` then has velocity `d κ_t (v t) (v' t + Y_t (v t))`. These are the first steps
in reading Floer's equation on `M` in such a family of charts, towards the exponential decay of
Floer cylinders at their ends (see [Salamon1999], Lecture 2).

## Main definitions

* `SymplecticGeometry.Floer.loopChartField I κ t y`: the vector `(d κ_t (y))⁻¹ (∂ₜ κ (t, y))`
  of `F`, with `Y_t (y) = 0` where `d κ_t (y)` is not invertible (`ContinuousLinearMap.inverse`).

## Main results

* `SymplecticGeometry.Floer.mfderiv_loopChartField`: `d κ_t (y) (Y_t (y)) = ∂ₜ κ (t, y)` where
  `d κ_t (y)` is invertible. For the family above it is invertible on the ball, by
  `TauCeti.SmoothTwoForm.IsSymplecticMapOn.isInvertible_mfderiv`
  (`Manifold/SymplecticMap.lean`), since each `κ t` is symplectic there from `ω₀.constSmooth`.
* `SymplecticGeometry.Floer.periodic_loopChartField`: `Y` has period one in `t` when `κ` has.
* `SymplecticGeometry.Floer.mfderiv_loopChart_comp`: the chain rule
  `∂ₜ (κ (t, v t)) = d κ_t (v t) (v' t + Y_t (v t))`.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999]
-/

public section

open Function
open scoped Manifold


namespace SymplecticGeometry.Floer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **velocity field** of a family of maps `κ t = κ (t, ·) : F → M`, read in the maps: at
`(t, y)`, the vector `Y_t (y) = (d κ_t (y))⁻¹ (∂ₜ κ (t, y))` of `F`, where `d κ_t (y)` is the
differential of `κ t` at `y` and `∂ₜ κ (t, y)` the derivative of `s ↦ κ (s, y)` at `t`. Where
`d κ_t (y)` is not invertible, `ContinuousLinearMap.inverse` gives `0`. -/
noncomputable def loopChartField (κ : ℝ × F → M) (t : ℝ) (y : F) : F :=
  (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y : F →L[ℝ] E).inverse
    (mfderiv 𝓘(ℝ) I (fun s ↦ κ (s, y)) t (1 : ℝ))

theorem loopChartField_def (κ : ℝ × F → M) (t : ℝ) (y : F) :
    loopChartField I κ t y = (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y : F →L[ℝ] E).inverse
      (mfderiv 𝓘(ℝ) I (fun s ↦ κ (s, y)) t (1 : ℝ)) :=
  (rfl)

variable {I}

/-- Where the differential `d κ_t (y)` is invertible, it carries the velocity field `Y_t (y)` to
the derivative `∂ₜ κ (t, y)` of the family in the parameter. -/
theorem mfderiv_loopChartField {κ : ℝ × F → M} {t : ℝ} {y : F}
    (h : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible) :
    mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y (loopChartField (F := F) I κ t y) =
      mfderiv 𝓘(ℝ) I (fun s ↦ κ (s, y)) t (1 : ℝ) :=
  h.self_apply_inverse _

/-- The velocity field of a family of period one in the parameter has period one. -/
theorem periodic_loopChartField {κ : ℝ × F → M} (hκ : ∀ t y, κ (t + 1, y) = κ (t, y)) :
    Periodic (loopChartField I κ) 1 := fun t ↦ by
  ext y
  have hp : Periodic (fun s ↦ κ (s, y)) 1 := fun s ↦ hκ s y
  rw [loopChartField_def, loopChartField_def, funext fun z ↦ hκ t z, hp.mfderiv t]
  -- The two sides differ only in the base points of the tangent spaces in the types,
  -- `κ (t + 1, y)` against `κ (t, y)`, which are equal by `hκ`.
  rfl

/-- **The chain rule in a family of maps.** If `κ` is differentiable at `(t, v t)`, the curve `v`
is differentiable at `t` and `d κ_t (v t)` is invertible, then the velocity of
`s ↦ κ (s, v s)` at `t` is `d κ_t (v t) (v' t + Y_t (v t))`. -/
theorem mfderiv_loopChart_comp {κ : ℝ × F → M} {v : ℝ → F} {t : ℝ}
    (hκ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, F)) I κ (t, v t)) (hv : DifferentiableAt ℝ v t)
    (h : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) (v t)).IsInvertible) :
    mfderiv 𝓘(ℝ) I (fun s ↦ κ (s, v s)) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) (v t)
        (deriv v t + loopChartField (F := F) I κ t (v t)) := by
  -- The derivatives of curves are stated as `smulRight` for the lemma on maps on a product;
  -- `HasDerivAt` gives them as `toSpanSingleton`, which is the same map
  -- (`ContinuousLinearMap.smulRight_one_eq_toSpanSingleton`, proved by `rfl`). The rewrite does
  -- not apply here, since the source of a curve is `ℝ` only up to `TangentSpace 𝓘(ℝ) t`.
  have hid : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) t ((1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℝ)) :=
    (hasDerivAt_id t).hasFDerivAt.hasMFDerivAt
  have hv' : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, F) v t ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv v t)) :=
    hv.hasDerivAt.hasFDerivAt.hasMFDerivAt
  have hd : HasMFDerivAt 𝓘(ℝ) I (fun s ↦ κ (s, v s)) t _ :=
    (hκ.hasMFDerivWithinAt_comp_prodMk_smulRight (f := id) hid.hasMFDerivWithinAt
      hv'.hasMFDerivWithinAt).hasMFDerivAt Filter.univ_mem
  rw [hd.mfderiv]
  -- The value at `1` of `(1 : ℝ →L[ℝ] ℝ).smulRight w` is `(1 : ℝ) • w`; the lemmas that evaluate
  -- `smulRight` and `map_add` do not rewrite here, for the same reason as above.
  refine (one_smul ℝ _).trans ((add_comm _ _).trans ?_)
  exact (congrArg₂ (· + ·) rfl (mfderiv_loopChartField h).symm).trans (map_add _ _ _).symm

end SymplecticGeometry.Floer

end
