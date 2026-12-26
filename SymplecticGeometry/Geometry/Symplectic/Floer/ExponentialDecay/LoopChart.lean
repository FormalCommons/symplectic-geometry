/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.Analysis.PDE.SeibergWitten.RadialGauge
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Contraction
public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Manifold.Flow.TimeDependent
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
import SymplecticGeometry.Analysis.Calculus.DifferentialForm.Poincare
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.TimeDependent
import SymplecticGeometry.Geometry.Manifold.Flow.VariationalEquation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Derivative
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ModelSpace
import TauCeti.LinearAlgebra.Eigenspace.Transport
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Transport
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import SymplecticGeometry.Geometry.Symplectic.Manifold.SymplecticMap
import SymplecticGeometry.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# Floer's equation read in a family of charts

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

If moreover each `κ t` pulls a closed two-form `θ` on `M` back to a constant two-form `σ` on an
open set `U` of `F`, as each Darboux chart above pulls `θ` back to `ω₀` on its ball
(`TauCeti.SmoothTwoForm.isSymplecticMapOn_iff_mpullback_apply`), then the one-form
`ι_{Y_t} σ = σ (Y_t, ·)` is closed on `U`. The derivative in `t` of `(κ t)^* θ = σ` vanishes,
and Tau Ceti's Cartan formula for a moving map, `TauCeti.hasDerivAt_mpullback_family`, writes it
as `d` of the contraction of `θ` along `κ t` and `∂ₜ κ`, which is `ι_{Y_t} σ` on `U`. The form
is smooth in `(t, y)`, being read off the pull-back of `θ` along `κ` on `ℝ × F`, evaluated on
`(1, 0)` and `(0, v)`.

Its primitive vanishing at `0` is the correcting Hamiltonian `K_t`, Tau Ceti's radial phase
`TauCeti.SeibergWitten.radialPhase` of `ι_{Y_t} σ` with centre `0`: the Poincaré homotopy operator
of the one-form, a zero-form, read as a function on `F`. Where `U` is star-convex about `0`, it is
a primitive of `ι_{Y_t} σ` by `StarConvex.hasFDerivAt_radialPhase`
(`Analysis/Calculus/DifferentialForm/Poincare.lean`), and it is smooth in `(t, y)` by
`Convex.contDiffOn_uncurry_radialPhase`. It is the term
that corrects the Hamiltonian `H_t ∘ κ t` when Floer's equation on `M` is read in the charts
`κ t`.

Indeed, let each `κ t` be symplectic from `ω₀` to `θ` on `U`, and `u (s, t) = κ (t, v (s, t))`.
The chain rule gives `du = d κ_t (dv + dt ⊗ Y_t)`, and since `κ t` is symplectic,
`d κ_t (X_{H_t ∘ κ t}) = X_{H_t}` (with Tau Ceti's sign `ι_X ω = dH`), while `X_{K_t} = Y_t`
because `d K_t = ι_{Y_t} ω₀`. So the perturbed derivative `du - dt ⊗ X_{H_t}` of `u` is
`d κ_t` composed with the perturbed derivative `dv - dt ⊗ X_{H'_t}` of `v`, for the
Hamiltonian `H'_t = H_t ∘ κ t - K_t` on `F`, or any Hamiltonian that agrees with it near
`v (s, t)`. Hence `u` solves Floer's equation for `(J, H)` exactly when `v` solves it in `F`
for `ω₀`, the structure `J` pulled back along `κ t` and `H'`, and the Floer energy densities of
`u` and `v` agree. The argument is that of Tau Ceti's
`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_timeDependentFlowOf_iff` and
`TauCeti.SmoothTwoForm.IsSymplectic.floerEnergyDensity_timeDependentFlowOf`
(`Floer/Untwisting/Basic.lean`), for the charts `κ t` in place of a Hamiltonian flow, and the
proof follows that of Tau Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.perturbedFDeriv_comp`
(`Floer/Chart.lean`), for a single symplectic chart, with the extra term `Y_t` of a moving one.

## Main definitions

* `SymplecticGeometry.Floer.loopChartField I κ t y`: the vector `(d κ_t (y))⁻¹ (∂ₜ κ (t, y))`
  of `F`, with `Y_t (y) = 0` where `d κ_t (y)` is not invertible (`ContinuousLinearMap.inverse`).
* `SymplecticGeometry.Floer.loopChartForm I σ κ t y`: the one-form `ι_{Y_t (y)} σ` on `F`.
* `SymplecticGeometry.Floer.loopChartHamiltonian I σ κ t y`: the correcting Hamiltonian
  `K_t (y) = ∫₀¹ σ (Y_t (r y), y) dr`, the radial primitive of `ι_{Y_t} σ`
  (`SymplecticGeometry.Floer.loopChartHamiltonian_apply`).

## Main results

* `SymplecticGeometry.Floer.loopChartField_eq_iff`: where `d κ_t (y)` is invertible, `Y_t (y)` is
  the unique vector that `d κ_t (y)` sends to `∂ₜ κ (t, y)`; and
  `SymplecticGeometry.Floer.mfderiv_apply_loopChartField`: `d κ_t (y) (Y_t (y)) = ∂ₜ κ (t, y)`.
  For the family above, `d κ_t (y)` is invertible on the ball by
  `TauCeti.SmoothTwoForm.IsSymplecticMapOn.isInvertible_mfderiv`
  (`Manifold/SymplecticMap.lean`): each `κ t` is symplectic there from `ω₀.constSmooth`, and the
  models `F` and `E` have the same finite dimension since each `Φ t = d κ_t (0) : F →L[ℝ] E` is
  bijective.
* `SymplecticGeometry.Floer.periodic_loopChartField`: `Y` has period `c` in `t` when `κ` has.
* `SymplecticGeometry.Floer.curveVelocity_comp_eq_mfderiv_apply_add_loopChartField`: the chain
  rule `∂ₜ (κ (t, v t)) = d κ_t (v t) (v' t + Y_t (v t))`, a case of Tau Ceti's
  `TauCeti.Manifold.curveVelocity_apply_curve`.
* `SymplecticGeometry.Floer.loopChartForm_eq_contractionAlongMap`: `ι_{Y_t} σ` is the contraction
  `TauCeti.contractionAlongMap` of `θ` along `κ t` and `∂ₜ κ`.
* `SymplecticGeometry.Floer.extDeriv_loopChartForm_eq_zero`: `ι_{Y_t} σ` is closed on `U`.
* `SymplecticGeometry.Floer.contDiffOn_loopChartForm`: it is smooth in `(t, y)` on `ℝ × U`, and
  `SymplecticGeometry.Floer.periodic_loopChartForm`: it has period `c` in `t` when `κ` has.
* `SymplecticGeometry.Floer.loopChartHamiltonian_apply_zero`: `K_t (0) = 0`.
* `SymplecticGeometry.Floer.hasFDerivAt_loopChartHamiltonian`: `d K_t = ι_{Y_t} σ` on `U`; with
  `_of_isSymplecticMapOn`, the same when each `κ t` is symplectic from `ω₀` to `θ` on `U`.
* `SymplecticGeometry.Floer.contDiffOn_loopChartHamiltonian`: `K_t (y)` is smooth in `(t, y)`
  on `ℝ × U` for `U` convex, and `SymplecticGeometry.Floer.periodic_loopChartHamiltonian`: it
  has period `c` in `t` when `κ` has.
* `SymplecticGeometry.Floer.mfderiv_comp_loopChart_apply`: the differential of
  `u (s, t) = κ (t, v (s, t))` is `a ↦ d κ_t (v) (dv a + a.2 Y_t (v))`.
* `SymplecticGeometry.Floer.mfderiv_apply_hamiltonianVectorField_add_loopChartField`:
  `d κ_t (y) (X_{H'} (y) + Y_t (y)) = X_H (κ (t, y))` for `H'` equal to `H ∘ κ t - K` near `y`.
* `SymplecticGeometry.Floer.perturbedMFDeriv_comp_loopChart`: the perturbed derivative of `u`
  for `(θ, H)` is `d κ_t` composed with that of `v` for `(ω₀, H')`.
* `SymplecticGeometry.Floer.isComplexLinearMap_perturbedFDeriv_loopChart_iff`: `u` solves Floer's
  equation for `(J, H)` exactly when `v` solves it for the pulled-back structure and
  `H'_t = H_t ∘ κ t - K_t` near `v`; with `_of_hasFDerivAt`, the same for any `K` with
  `d K = ι_{Y_t} ω₀` at the point.
* `SymplecticGeometry.Floer.floerEnergyDensity_loopChart` (and `_of_hasFDerivAt`): the Floer
  energy densities of `u` and `v` agree.
* `SymplecticGeometry.Floer.hasMFDerivAt_loopChart_hamiltonianVectorField`: a curve `y` in `U`
  with `y' t = X_{H'_t} (y t)` is carried to the curve `t ↦ κ (t, y t)`, with velocity
  `X_{H_t} (κ (t, y t))`; and `SymplecticGeometry.Floer.mem_periodicSolutions_loopChart`: if `κ`
  and `y` have period `1`, that curve is in Tau Ceti's `TauCeti.periodicSolutions` of the
  Hamiltonian field of `H` for `θ`.
* `SymplecticGeometry.Floer.loopChart_timeDependentFlowOf_hamiltonianVectorField`: the family
  conjugates the time-dependent flows, `κ (t, φ'_{s,t} z) = φ_{s,t} (κ (s, z))`, along a
  trajectory of `X_{H'}` that stays in `U`, by uniqueness of solutions
  (`TauCeti.timeDependentFlowOf_eq_of_hasMFDerivAt`). The argument is that of Tau Ceti's
  `MDifferentiable.apply_timeDependentFlowOf`, for a family of maps defined on `U` in place of
  one map that relates the two fields everywhere; and
  `SymplecticGeometry.Floer.eventually_loopChart_timeDependentFlowOf_hamiltonianVectorField`:
  near a solution `y` of `X_{H'}` that stays in `U` on `[a, b]`, the same holds for all `z` near
  `y s` and all times in `[a, b]`. The versions `_of_eqOn`,
  `SymplecticGeometry.Floer.loopChart_timeDependentFlowOf_of_eqOn` and
  `SymplecticGeometry.Floer.eventually_loopChart_timeDependentFlowOf_of_eqOn`, hold for any field
  `X'`, `C¹` on `ℝ × F`, that equals `X_{H'}` on an open set `V ⊆ U` in which the trajectories
  stay.
* `SymplecticGeometry.Floer.mfderiv_loopChart_comp_dysonSeriesLeft`: for `κ (1, ·) = κ (0, ·)` and
  an orbit `y` of `X_{H'}` in `U` with `y 1 = y 0`, `d κ_0 (y 0) ∘ P' = P ∘ d κ_0 (y 0)`, where
  `P'` is the linearized return map of `y`, the left Dyson series of `t ↦ D X_{H'_t} (y t)` over
  `[0, 1]`, and `P` the differential at `κ (0, y 0)` of the time-one map of `X_H`. It is the
  conjugacy above at `t = 1`, differentiated at `y 0` with the chain rule, with
  the library's `TauCeti.mfderiv_timeDependentFlowOf_eq_dysonSeriesLeft`
  (`Geometry/Manifold/Flow/VariationalEquation.lean`) on the side of `F`; and
  `SymplecticGeometry.Floer.mfderiv_loopChart_comp_dysonSeriesLeft_of_eqOn`: the same for a field
  `X'` that equals `X_{H'}` on an open `V ⊆ U` containing the orbit.
* `SymplecticGeometry.Floer.hamiltonianVectorField_eq_zero_of_hasMFDerivAt_loopChart`: if the
  curve `s ↦ κ (s, z)` follows `X_H` at `t`, then `X_{H'_t} (z) = 0`, since `d κ_t (z)` already
  sends `Y_t (z)` to `X_{H_t} (κ (t, z))`; and
  `SymplecticGeometry.Floer.const_mem_periodicSolutions_loopChart`: if `κ (t, z) = γ t` for an
  orbit `γ` of `X_H`, as `z = 0` for the family along `γ`, the constant curve `z` is a
  `1`-periodic solution of `X_{H'}`.
* `SymplecticGeometry.Floer.isNondegenerateFixedPt_timeDependentFlowOf_iff_loopChart`: for such
  `z`, and `κ (1, ·) = κ (0, ·)`, `γ 0` is a nondegenerate fixed point of the time-one map of
  `X_H` exactly when the left Dyson series of `t ↦ D X_{H'_t} (z)` over `[0, 1]` fixes no
  nonzero vector, the form of nondegeneracy in Tau Ceti's vector-space decay theorem. It asks
  `X_{H'}` to be `C¹` only on `ℝ × U`: the proof cuts the field off by a bump about `z` inside
  `U` and applies the conjugacy above, for the cut-off field, to the constant orbit `z`.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999]
-/

public section

open Function Set TauCeti TauCeti.Manifold
open scoped Manifold ContDiff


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
      mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y w = curveVelocity I (fun s ↦ κ (s, y)) t :=
  h.inverse_apply_eq.trans eq_comm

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
  rw [curveVelocity_apply_curve (f := fun s y ↦ κ (s, y)) hκ hv.mdifferentiableAt,
    curveVelocity_eq_deriv, ← mfderiv_apply_loopChartField h, add_comm]
  -- `map_add` does not rewrite here: the argument of `d κ_t (v t)` lives in
  -- `TangentSpace 𝓘(ℝ, F) (v t)`, which is `F` only up to unfolding.
  exact (map_add _ _ _).symm

/-! ### The one-form `ι_{Y_t} σ` -/

variable (I) in
/-- The one-form `ι_{Y_t} σ = σ (Y_t (y), ·)` on `F`, for a constant two-form `σ` on `F` and
the velocity field `Y_t = loopChartField I κ t` of the family `κ`. Where each `κ t` pulls a
closed two-form `θ` on `M` back to `σ` and has invertible differential, this form is closed
(`SymplecticGeometry.Floer.extDeriv_loopChartForm_eq_zero`). -/
noncomputable def loopChartForm (σ : F [⋀^Fin 2]→L[ℝ] ℝ) (κ : ℝ × F → M) (t : ℝ) (y : F) :
    F [⋀^Fin 1]→L[ℝ] ℝ :=
  σ.curryLeft (loopChartField I κ t y)

variable (I) in
theorem loopChartForm_def (σ : F [⋀^Fin 2]→L[ℝ] ℝ) (κ : ℝ × F → M) (t : ℝ) (y : F) :
    loopChartForm I σ κ t y = σ.curryLeft (loopChartField I κ t y) :=
  (rfl)

/-- The one-form `ι_{Y_t} σ` of a family of period `c` in the parameter has period `c`. -/
theorem periodic_loopChartForm (σ : F [⋀^Fin 2]→L[ℝ] ℝ) {κ : ℝ × F → M} {c : ℝ}
    (hκ : ∀ t y, κ (t + c, y) = κ (t, y)) : Periodic (loopChartForm I σ κ) c := fun t ↦ by
  ext y
  rw [loopChartForm_def, loopChartForm_def, periodic_loopChartField hκ t]

/-- Where `d κ_t (y)` is invertible and `κ t` pulls the two-form `θ` back to `σ` at `y`, the
one-form `ι_{Y_t} σ` at `y` is the contraction of `θ` along `κ t` and the velocity
`∂ₜ κ (t, ·)`: its value on `v` is `θ (∂ₜ κ (t, y), d κ_t (y) v)`. -/
theorem loopChartForm_eq_contractionAlongMap {θ : RoughForm I M ℝ 2}
    {σ : F [⋀^Fin 2]→L[ℝ] ℝ} {κ : ℝ × F → M} {t : ℝ} {y : F}
    (hinv : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    (hσ : mpullback 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) θ y = σ) :
    loopChartForm I σ κ t y = contractionAlongMap 𝓘(ℝ, F) I (fun y ↦ κ (t, y))
      (fun y ↦ curveVelocity I (fun u ↦ κ (u, y)) t) θ y := by
  rw [contractionAlongMap_apply_eq_curryLeft, loopChartForm_def, ← hσ,
    mpullback_apply_eq_compContinuousLinearMapCLM,
    ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
  refine (ContinuousAlternatingMap.curryLeft_compContinuousLinearMap (E := F) (F := E) _ _ _).trans
    ?_
  congr 2
  exact mfderiv_apply_loopChartField hinv

/-! ### The correcting Hamiltonian `K_t` -/

variable (I) in
/-- The **correcting Hamiltonian** `K_t` of the family `κ`, for a constant two-form `σ` on `F`:
the radial primitive of the one-form `ι_{Y_t} σ = loopChartForm I σ κ t`, that is, its Poincaré
homotopy operator with centre `0`, a zero-form, read as a function on `F` by evaluation on the
empty family of vectors (Tau Ceti's `TauCeti.SeibergWitten.radialPhase`). So
`K_t (y) = ∫₀¹ σ (Y_t (r y), y) dr`
(`SymplecticGeometry.Floer.loopChartHamiltonian_apply`). Where `ι_{Y_t} σ` is closed and smooth
on an open set star-convex about `0`, `K_t` is a primitive of it there
(`SymplecticGeometry.Floer.hasFDerivAt_loopChartHamiltonian`), and `K_t (0) = 0`. -/
noncomputable def loopChartHamiltonian (σ : F [⋀^Fin 2]→L[ℝ] ℝ) (κ : ℝ × F → M) (t : ℝ)
    (y : F) : ℝ :=
  SeibergWitten.radialPhase 0 (loopChartForm I σ κ t) y

variable (I) in
theorem loopChartHamiltonian_def (σ : F [⋀^Fin 2]→L[ℝ] ℝ) (κ : ℝ × F → M) (t : ℝ) (y : F) :
    loopChartHamiltonian I σ κ t y = SeibergWitten.radialPhase 0 (loopChartForm I σ κ t) y :=
  (rfl)

variable (I) in
/-- The correcting Hamiltonian as an integral along the segment from `0` to `y`:
`K_t (y) = ∫₀¹ σ (Y_t (r y), y) dr`. -/
theorem loopChartHamiltonian_apply (σ : F [⋀^Fin 2]→L[ℝ] ℝ) (κ : ℝ × F → M) (t : ℝ) (y : F) :
    loopChartHamiltonian I σ κ t y = ∫ r in (0 : ℝ)..1, σ ![loopChartField I κ t (r • y), y] := by
  rw [loopChartHamiltonian_def, SeibergWitten.radialPhase_apply]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
    loopChartForm_def, ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  ext i
  fin_cases i <;> simp

variable (I) in
/-- The correcting Hamiltonian vanishes at the origin. -/
@[simp]
theorem loopChartHamiltonian_apply_zero (σ : F [⋀^Fin 2]→L[ℝ] ℝ) (κ : ℝ × F → M) (t : ℝ) :
    loopChartHamiltonian I σ κ t 0 = 0 := by
  rw [loopChartHamiltonian_def, SeibergWitten.radialPhase_self]

/-- The correcting Hamiltonian of a family of period `c` in the parameter has period `c`. -/
theorem periodic_loopChartHamiltonian (σ : F [⋀^Fin 2]→L[ℝ] ℝ) {κ : ℝ × F → M} {c : ℝ}
    (hκ : ∀ t y, κ (t + c, y) = κ (t, y)) : Periodic (loopChartHamiltonian I σ κ) c := fun t ↦ by
  ext y
  rw [loopChartHamiltonian_def, loopChartHamiltonian_def, periodic_loopChartForm σ hκ t]

variable [IsManifold I ∞ M]

/-- **The one-form `ι_{Y_t} σ` is closed.** Let `θ` be a closed two-form on `M`, `U` an open
subset of `F` containing `y`, and `κ` a family that is `C²` at `(t, y)`, with `d κ_t` invertible
on `U` and each `κ u` pulling `θ` back to the constant form `σ` on `U`. Then
`d (ι_{Y_t} σ) = 0` at `y`: the derivative in `t` of `(κ t)^* θ = σ` vanishes, and by Cartan's
formula for a moving map it is `d (ι_{Y_t} σ)` near `y`. -/
theorem extDeriv_loopChartForm_eq_zero {θ : SmoothForm I M ℝ 2} (hθ : θ.IsClosed)
    {σ : F [⋀^Fin 2]→L[ℝ] ℝ} {κ : ℝ × F → M} {U : Set F} (hU : IsOpen U)
    (hσ : ∀ t, ∀ y ∈ U, mpullback 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) θ.val y = σ)
    {t : ℝ} {y : F} (hy : y ∈ U) (hκ : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, F)) I 2 κ (t, y))
    (hinv : ∀ z ∈ U, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) z).IsInvertible) :
    extDeriv (loopChartForm I σ κ t) y = 0 := by
  have hd := hasDerivAt_mpullback_family (p := fun u y ↦ κ (u, y)) hκ
    ((θ.contMDiff (κ (t, y))).of_le (by simp))
  have h0 := (hasDerivAt_const t σ).unique <| hd.congr_of_eventuallyEq (f₁ := fun _ : ℝ ↦ σ)
    (Filter.Eventually.of_forall fun u ↦ (hσ u y hy).symm)
  rw [(SmoothForm.isClosed_def θ).1 hθ, map_zero, Pi.zero_apply, add_zero,
    mextDeriv_eq_extDeriv] at h0
  refine (Filter.EventuallyEq.extDeriv_eq ?_).trans h0.symm
  filter_upwards [hU.mem_nhds hy] with z hz
  exact loopChartForm_eq_contractionAlongMap (θ := θ.val) (hinv z hz) (hσ t z hz)

/-- **The one-form `ι_{Y_t} σ` is jointly smooth.** Let `U` be an open subset of `F` and `κ` a
family that is smooth on `ℝ × U`, with `d κ_t` invertible on `U` and each `κ t` pulling the
two-form `θ` back to the constant form `σ` on `U`. Then `(t, y) ↦ ι_{Y_t (y)} σ` is smooth on
`ℝ × U`: its value on `v` is that of the pull-back of `θ` along `κ` on `(1, 0)` and `(0, v)`. -/
theorem contDiffOn_loopChartForm {θ : SmoothForm I M ℝ 2} {σ : F [⋀^Fin 2]→L[ℝ] ℝ}
    {κ : ℝ × F → M} {U : Set F} (hU : IsOpen U)
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    (hσ : ∀ t, ∀ y ∈ U, mpullback 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) θ.val y = σ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × F ↦ loopChartForm I σ κ q.1 q.2) (univ ×ˢ U) := by
  have hUo : IsOpen (univ ×ˢ U : Set (ℝ × F)) := isOpen_univ.prod hU
  have hκ' := contMDiffOn_prod_modelWithCornersSelf_iff.1 hκ
  -- `A ↦ A ((1, 0), (0, ·))`, a continuous linear map
  let L : ((ℝ × F) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] F [⋀^Fin 1]→L[ℝ] ℝ :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ F)).comp
      ((ContinuousLinearMap.apply ℝ _ ((1 : ℝ), (0 : F))).comp
        ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap)
  refine (L.contDiff.comp_contDiffOn (SmoothForm.contDiffOn_mpullback θ hUo hκ')).congr
    fun ⟨t, y⟩ ⟨_, hy⟩ ↦ ?_
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × F) I κ (t, y) :=
    ((hκ' _ ⟨mem_univ t, hy⟩).contMDiffAt
      (hUo.mem_nhds ⟨mem_univ t, hy⟩)).mdifferentiableAt (by simp)
  set A : (ℝ × F) [⋀^Fin 2]→L[ℝ] ℝ := mpullback 𝓘(ℝ, ℝ × F) I κ θ.val (t, y)
  -- the value of the pull-back, typed on `TangentSpace`, read as a flat alternating map
  change _ = L A
  ext v
  rw [loopChartForm_eq_contractionAlongMap (θ := θ.val) (hinv t y hy) (hσ t y hy)]
  refine (contractionAlongMap_apply _ _ θ.val y v).trans ?_
  simp only [L, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, ContinuousLinearMap.apply_apply,
    LinearIsometry.coe_toContinuousLinearMap, ContinuousAlternatingMap.curryLeftLI_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  refine Eq.trans ?_ (mpullback_apply (I := 𝓘(ℝ, ℝ × F)) (I' := I) κ θ.val (t, y) _).symm
  congr 1
  funext i
  cases i using Fin.cases with
  | zero =>
    have h := (hd.hasMFDerivAt.comp t
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t y).hasMFDerivAt).mfderiv
    simp only [Matrix.cons_val_zero]
    rw [curveVelocity_apply]
    exact congrArg (fun L ↦ L (1 : ℝ)) h
  | succ i =>
    have h := (hd.hasMFDerivAt.comp y
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y).hasMFDerivAt).mfderiv
    simp only [Matrix.cons_val_succ, Function.comp_apply]
    exact congrArg (fun L ↦ L (v i)) h

/-- **The correcting Hamiltonian is a primitive of `ι_{Y_t} σ`.** Let `θ` be a closed two-form
on `M`, `U` an open subset of `F` star-convex about `0`, and `κ` a family that is smooth on
`ℝ × U`, with `d κ_t` invertible on `U` and each `κ t` pulling `θ` back to the constant form `σ`
on `U`. Then at each `y ∈ U` the derivative of `K_t` is the one-form `ι_{Y_t (y)} σ`, read as a
continuous linear map on `F`: `d K_t = ι_{Y_t} σ` on `U`. -/
theorem hasFDerivAt_loopChartHamiltonian {θ : SmoothForm I M ℝ 2} (hθ : θ.IsClosed)
    {σ : F [⋀^Fin 2]→L[ℝ] ℝ} {κ : ℝ × F → M} {U : Set F} (hU : IsOpen U)
    (hU₀ : StarConvex ℝ 0 U) (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    (hσ : ∀ t, ∀ y ∈ U, mpullback 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) θ.val y = σ)
    (t : ℝ) {y : F} (hy : y ∈ U) :
    HasFDerivAt (loopChartHamiltonian I σ κ t)
      ((ContinuousAlternatingMap.ofSubsingleton ℝ F ℝ (0 : Fin 1)).symm
        (loopChartForm I σ κ t y)) y := by
  have hα : ContDiffOn ℝ ∞ (loopChartForm I σ κ t) U := by
    have h := (contDiffOn_loopChartForm hU hκ hinv hσ).comp
      ((contDiffOn_const (c := t)).prodMk (contDiffOn_id (s := U))) fun z hz ↦ ⟨mem_univ _, hz⟩
    -- `h` is about `(fun q ↦ loopChartForm I σ κ q.1 q.2) ∘ (t, ·)`, which is
    -- `loopChartForm I σ κ t` by unfolding `Function.comp`.
    exact h
  have hdα (z : F) (hz : z ∈ U) : extDeriv (loopChartForm I σ κ t) z = 0 :=
    extDeriv_loopChartForm_eq_zero hθ hU hσ hz
      (((hκ _ ⟨mem_univ t, hz⟩).contMDiffAt
        ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ t, hz⟩)).of_le (by simp)) (hinv t)
  rw [show loopChartHamiltonian I σ κ t = SeibergWitten.radialPhase 0 (loopChartForm I σ κ t) from
    funext (loopChartHamiltonian_def I σ κ t)]
  exact hU₀.hasFDerivAt_radialPhase hU (hα.of_le (by simp)) hdα hy

/-- **The correcting Hamiltonian is jointly smooth.** Let `U` be an open convex subset of `F`
containing `0`, and `κ` a family that is smooth on `ℝ × U`, with `d κ_t` invertible on `U` and
each `κ t` pulling the two-form `θ` back to the constant form `σ` on `U`. Then
`(t, y) ↦ K_t (y)` is smooth on `ℝ × U`. -/
theorem contDiffOn_loopChartHamiltonian {θ : SmoothForm I M ℝ 2} {σ : F [⋀^Fin 2]→L[ℝ] ℝ}
    {κ : ℝ × F → M} {U : Set F} (hU : IsOpen U) (hUc : Convex ℝ U) (hU₀ : (0 : F) ∈ U)
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    (hσ : ∀ t, ∀ y ∈ U, mpullback 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) θ.val y = σ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × F ↦ loopChartHamiltonian I σ κ q.1 q.2) (univ ×ˢ U) := by
  have hα : ContDiffOn ℝ ∞ (uncurry (loopChartForm I σ κ)) (univ ×ˢ U) := by
    rw [uncurry_def]
    exact contDiffOn_loopChartForm hU hκ hinv hσ
  exact (convex_univ.contDiffOn_uncurry_radialPhase uniqueDiffOn_univ hUc hU.uniqueDiffOn hU₀
    hα).congr fun q _ ↦ loopChartHamiltonian_def I σ κ q.1 q.2

/-! ### Floer's equation read in the family -/

section Floer

open scoped Topology

omit [IsManifold I ∞ M] in
/-- **The differential of a map read in the family.** Let `κ` be differentiable at
`(z.2, v z)`, with `d κ_t (v z)` invertible for `t = z.2`, and `v : ℝ × ℝ → F` differentiable at
`z`. Then the map `u (s, t) = κ (t, v (s, t))` has at `z` the differential
`a ↦ d κ_t (v z) (d v_z a + a.2 Y_t (v z))`. -/
theorem mfderiv_comp_loopChart_apply {κ : ℝ × F → M} {v : ℝ × ℝ → F} {z : ℝ × ℝ}
    (hκ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, F)) I κ (z.2, v z)) (hv : DifferentiableAt ℝ v z)
    (hinv : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (z.2, y)) (v z)).IsInvertible) (a : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ κ (w.2, v w)) z a =
      mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (z.2, y)) (v z)
        (fderiv ℝ v z a + a.2 • loopChartField I κ z.2 (v z)) := by
  have hτ : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.snd z (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hasFDerivAt_snd
  have h := hκ.hasMFDerivAt.comp z (hτ.prodMk (hasMFDerivAt_iff_hasFDerivAt.2 hv.hasFDerivAt))
  have h' : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ κ (w.2, v w)) z a =
      mfderiv (𝓘(ℝ).prod 𝓘(ℝ, F)) I κ (z.2, v z) (a.2, fderiv ℝ v z a) := by
    rw [show (fun w ↦ κ (w.2, v w)) = κ ∘ fun w ↦ (w.2, v w) from rfl, h.mfderiv]
    -- the composite applied to `a`, with `(snd, dv) a = (a.2, dv a)`
    rfl
  rw [h']
  refine (mfderiv_prod_eq_add_apply (v := ((a.2, fderiv ℝ v z a) : ℝ × F)) hκ).trans ?_
  -- `mfderiv_prod_eq_add_apply` states the two partial differentials through the projections
  -- of `(z.2, v z)` and of the tangent vector, typed in the tangent spaces of the product.
  change mfderiv 𝓘(ℝ) I (fun s ↦ κ (s, v z)) z.2 a.2 +
      (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (z.2, y)) (v z) : F →L[ℝ] E) (fderiv ℝ v z a) = _
  rw [mfderiv_apply_eq_smul_curveVelocity]
  have e := (map_add (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (z.2, y)) (v z)) (fderiv ℝ v z a)
    (a.2 • loopChartField I κ z.2 (v z))).trans (congrArg (_ + ·)
      ((map_smul (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (z.2, y)) (v z)) a.2
        (loopChartField I κ z.2 (v z))).trans (congrArg (a.2 • ·)
          (mfderiv_apply_loopChartField hinv))))
  exact (add_comm _ _).trans e.symm

variable [FiniteDimensional ℝ F] {θ : SmoothTwoForm I M} {ω₀ : SymplecticForm F}

/-- **The Hamiltonian field read in the family.** Let `κ t` be symplectic from `ω₀` to `θ` on a
set `U` containing `y`, differentiable at `y` with invertible differential, let `h` be
differentiable at `κ (t, y)`, and `K` differentiable at `y` with derivative `ι_{Y_t (y)} σ`, for
a constant two-form `σ` that agrees with `ω₀` on pairs. If
`h'` agrees near `y` with `h ∘ κ t - K`, then `d κ_t (y) (X_{h'} (y) + Y_t (y)) = X_h (κ (t, y))`,
the Hamiltonian fields being those of `ω₀` and of `θ`. -/
theorem mfderiv_apply_hamiltonianVectorField_add_loopChartField {κ : ℝ × F → M} {t : ℝ}
    {y : F} {U : Set F}
    (hsymp : SmoothTwoForm.IsSymplecticMapOn ω₀.constSmooth θ (fun y ↦ κ (t, y)) U)
    (hy : y ∈ U) (hκ : MDifferentiableAt 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y)
    (hinv : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible) {h : M → ℝ}
    (hh : MDifferentiableAt I 𝓘(ℝ) h (κ (t, y))) {K : F → ℝ}
    {σ : F [⋀^Fin 2]→L[ℝ] ℝ} (hσ : ∀ a b, σ ![a, b] = ω₀ a b)
    (hK : HasFDerivAt K ((ContinuousAlternatingMap.ofSubsingleton ℝ F ℝ (0 : Fin 1)).symm
      (loopChartForm I σ κ t y)) y)
    {h' : F → ℝ} (hh' : h' =ᶠ[𝓝 y] fun x ↦ h (κ (t, x)) - K x) :
    mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y
        (ω₀.hamiltonianVectorField h' y + loopChartField I κ t y) =
      θ.hamiltonianVectorField h (κ (t, y)) := by
  have hhκ : DifferentiableAt ℝ (h ∘ fun y ↦ κ (t, y)) y :=
    mdifferentiableAt_iff_differentiableAt.1 (hh.comp y hκ)
  -- `Y_t (y)` is the Hamiltonian field of `K` at `y`
  have hY : loopChartField I κ t y = ω₀.hamiltonianVectorField K y := by
    refine (ω₀.eq_hamiltonianVectorField_iff K y _).2 fun w ↦ ?_
    rw [hK.fderiv, ← hσ, ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply,
      loopChartForm_def, ContinuousAlternatingMap.curryLeft_apply_apply]
    congr 1
    ext i
    fin_cases i <;> rfl
  have hsub : ω₀.hamiltonianVectorField h' y =
      ω₀.hamiltonianVectorField (h ∘ fun y ↦ κ (t, y)) y - ω₀.hamiltonianVectorField K y := by
    rw [ω₀.hamiltonianVectorField_congr_of_eventuallyEq hh', ← ω₀.hamiltonianVectorField_sub hhκ
      hK.differentiableAt]
    -- `h ∘ κ t - K` is the pointwise difference `fun x ↦ h (κ (t, x)) - K x`
    rfl
  rw [hsub, hY, sub_add_cancel, ← SymplecticForm.hamiltonianVectorField_constSmooth]
  exact hsymp.mfderiv_hamiltonianVectorField_comp hy hκ hinv hh

/-- **The perturbed derivative read in the family.** Let `t = z.2`, `κ` be differentiable at
`(t, v z)`, with `d κ_t (v z)` invertible and `κ t` symplectic from `ω₀` to `θ` on a set `U`
containing `v z`, let `v` be differentiable at `z` and `H t` differentiable at `κ (t, v z)`.
Let `K` have derivative `ι_{Y_t (v z)} σ` at `v z`, for a constant two-form `σ` that agrees with
`ω₀` on pairs, and let `H' t` agree near `v z` with
`H t ∘ κ t - K`. Then the perturbed derivative `du - X_{H_t} dt` of `u (s, t) = κ (t, v (s, t))`
at `z` is `d κ_t (v z)` composed with the perturbed derivative `dv - X_{H'_t} dt` of `v` for
`ω₀`. -/
theorem perturbedMFDeriv_comp_loopChart {κ : ℝ × F → M} {v : ℝ × ℝ → F} {z : ℝ × ℝ}
    {U : Set F} (hsymp : SmoothTwoForm.IsSymplecticMapOn ω₀.constSmooth θ (fun y ↦ κ (z.2, y)) U)
    (hvU : v z ∈ U) (hκ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, F)) I κ (z.2, v z))
    (hv : DifferentiableAt ℝ v z)
    (hinv : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (z.2, y)) (v z)).IsInvertible) {H : ℝ → M → ℝ}
    (hH : MDifferentiableAt I 𝓘(ℝ) (H z.2) (κ (z.2, v z))) {σ : F [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ∀ a b, σ ![a, b] = ω₀ a b) {K : F → ℝ}
    (hK : HasFDerivAt K ((ContinuousAlternatingMap.ofSubsingleton ℝ F ℝ (0 : Fin 1)).symm
      (loopChartForm I σ κ z.2 (v z))) (v z))
    {H' : ℝ → F → ℝ} (hH' : H' z.2 =ᶠ[𝓝 (v z)] fun x ↦ H z.2 (κ (z.2, x)) - K x) :
    θ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ κ (w.2, v w)) z =
      (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (z.2, y)) (v z)).comp
        (ω₀.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H' w.2) v z) := by
  have hκt : MDifferentiableAt 𝓘(ℝ, F) I (fun y ↦ κ (z.2, y)) (v z) :=
    hκ.comp (v z) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hX := mfderiv_apply_hamiltonianVectorField_add_loopChartField hsymp hvU hκt hinv hH hσ hK hH'
  refine ContinuousLinearMap.ext fun a ↦ ?_
  have hL : θ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ κ (w.2, v w)) z a =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ κ (w.2, v w)) z a -
        a.2 • θ.hamiltonianVectorField (H z.2) (κ (z.2, v z)) := by
    simp [SmoothTwoForm.perturbedMFDeriv_apply]
  have hP : ω₀.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H' w.2) v z a =
      fderiv ℝ v z a - a.2 • ω₀.hamiltonianVectorField (H' z.2) (v z) := by
    simp [SymplecticForm.perturbedFDeriv_apply]
  -- The algebra, for `d κ_t (v z)` read as a continuous linear map from `F` to `E`.
  have key (L : F →L[ℝ] E) (p Y X : F) (c : ℝ) :
      L (p + c • Y) - c • L (X + Y) = L (p - c • X) := by
    simp only [map_add, map_sub, map_smul, smul_add]
    abel
  exact hL.trans ((congrArg₂ (fun p q : E ↦ p - a.2 • q) (mfderiv_comp_loopChart_apply hκ hv hinv a)
    hX.symm).trans ((key _ _ _ _ _).trans (congrArg _ hP.symm)))

/-- **Floer's equation read in a family of charts.** Under the hypotheses of
`SymplecticGeometry.Floer.perturbedMFDeriv_comp_loopChart`, the map `u (s, t) = κ (t, v (s, t))`
solves Floer's equation `∂ₛu + J (∂ₜu - X_{H_t}(u)) = 0` at `z` exactly when `v` solves
`∂ₛv + J' (∂ₜv - X_{H'_t}(v)) = 0` there for `ω₀`, where `J' = (d κ_t)⁻¹ J d κ_t` is the
structure `J` pulled back along `κ t`. -/
theorem isComplexLinearMap_perturbedFDeriv_loopChart_iff_of_hasFDerivAt {κ : ℝ × F → M}
    {v : ℝ × ℝ → F} {z : ℝ × ℝ} {U : Set F}
    (hsymp : SmoothTwoForm.IsSymplecticMapOn ω₀.constSmooth θ (fun y ↦ κ (z.2, y)) U)
    (hvU : v z ∈ U) (hκ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, F)) I κ (z.2, v z))
    (hv : DifferentiableAt ℝ v z)
    (hinv : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (z.2, y)) (v z)).IsInvertible) {H : ℝ → M → ℝ}
    (hH : MDifferentiableAt I 𝓘(ℝ) (H z.2) (κ (z.2, v z))) {σ : F [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ∀ a b, σ ![a, b] = ω₀ a b) {K : F → ℝ}
    (hK : HasFDerivAt K ((ContinuousAlternatingMap.ofSubsingleton ℝ F ℝ (0 : Fin 1)).symm
      (loopChartForm I σ κ z.2 (v z))) (v z))
    {H' : ℝ → F → ℝ} (hH' : H' z.2 =ᶠ[𝓝 (v z)] fun x ↦ H z.2 (κ (z.2, x)) - K x)
    (J : AlmostComplexStructure (TangentSpace I (κ (z.2, v z)))) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (θ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ κ (w.2, v w)) z).toLinearMap ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J.transport
          (ContinuousLinearMap.IsInvertible.toContinuousLinearEquiv hinv).toLinearEquiv.symm)
        (ω₀.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H' w.2) v z : ℝ × ℝ →ₗ[ℝ] F) := by
  rw [perturbedMFDeriv_comp_loopChart hsymp hvU hκ hv hinv hH hσ hK hH']
  refine (Iff.of_eq (congrArg (IsComplexLinearMap _ J) (LinearMap.ext fun a ↦ ?_))).trans
    (ContinuousLinearMap.IsInvertible.toContinuousLinearEquiv
      hinv).toLinearEquiv.isComplexLinearMap_transport_symm_iff.symm
  exact (ContinuousLinearMap.IsInvertible.toContinuousLinearEquiv_apply hinv _).symm

/-- **The Floer energy density read in a family of charts.** Under the hypotheses of
`SymplecticGeometry.Floer.perturbedMFDeriv_comp_loopChart`, the Floer energy density of
`u (s, t) = κ (t, v (s, t))` for `θ` and the Hamiltonian `H` at `z` is that of `v` for `ω₀` and
`H'`. -/
theorem floerEnergyDensity_loopChart_of_hasFDerivAt {κ : ℝ × F → M} {v : ℝ × ℝ → F}
    {z : ℝ × ℝ} {U : Set F}
    (hsymp : SmoothTwoForm.IsSymplecticMapOn ω₀.constSmooth θ (fun y ↦ κ (z.2, y)) U)
    (hvU : v z ∈ U) (hκ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, F)) I κ (z.2, v z))
    (hv : DifferentiableAt ℝ v z)
    (hinv : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (z.2, y)) (v z)).IsInvertible) {H : ℝ → M → ℝ}
    (hH : MDifferentiableAt I 𝓘(ℝ) (H z.2) (κ (z.2, v z))) {σ : F [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ∀ a b, σ ![a, b] = ω₀ a b) {K : F → ℝ}
    (hK : HasFDerivAt K ((ContinuousAlternatingMap.ofSubsingleton ℝ F ℝ (0 : Fin 1)).symm
      (loopChartForm I σ κ z.2 (v z))) (v z))
    {H' : ℝ → F → ℝ} (hH' : H' z.2 =ᶠ[𝓝 (v z)] fun x ↦ H z.2 (κ (z.2, x)) - K x) :
    θ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ κ (w.2, v w)) z =
      ω₀.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) v z := by
  rw [SmoothTwoForm.floerEnergyDensity_def, SymplecticForm.floerEnergyDensity_def,
    perturbedMFDeriv_comp_loopChart hsymp hvU hκ hv hinv hH hσ hK hH']
  exact (hsymp.apply hvU _ _).trans (SymplecticForm.constSmooth_apply ω₀ _ _ _)

/-- **A Hamiltonian orbit read in a family of charts.** Let `κ t` be symplectic from `ω₀` to `θ`
on a set `U` containing `y t`, `κ` differentiable at `(t, y t)` with `d κ_t (y t)` invertible,
and `H t` differentiable at `κ (t, y t)`. Let `K` have derivative `ι_{Y_t (y t)} σ` at `y t`,
for a constant two-form `σ` that agrees with `ω₀` on pairs, and let
`H' t` agree near `y t` with `H t ∘ κ t - K`. If the curve `y : ℝ → F` has derivative
`X_{H'_t} (y t)` at `t`, for `ω₀`, then the curve `s ↦ κ (s, y s)` has derivative
`X_{H_t} (κ (t, y t))` at `t`, for `θ`. -/
theorem hasMFDerivAt_loopChart_hamiltonianVectorField_of_hasFDerivAt {κ : ℝ × F → M}
    {y : ℝ → F} {t : ℝ} {U : Set F}
    (hsymp : SmoothTwoForm.IsSymplecticMapOn ω₀.constSmooth θ (fun x ↦ κ (t, x)) U)
    (hyU : y t ∈ U) (hκ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, F)) I κ (t, y t))
    (hinv : (mfderiv 𝓘(ℝ, F) I (fun x ↦ κ (t, x)) (y t)).IsInvertible)
    {H : ℝ → M → ℝ} (hH : MDifferentiableAt I 𝓘(ℝ) (H t) (κ (t, y t))) {σ : F [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ∀ a b, σ ![a, b] = ω₀ a b) {K : F → ℝ}
    (hK : HasFDerivAt K ((ContinuousAlternatingMap.ofSubsingleton ℝ F ℝ (0 : Fin 1)).symm
      (loopChartForm I σ κ t (y t))) (y t))
    {H' : ℝ → F → ℝ} (hy : HasDerivAt y (ω₀.hamiltonianVectorField (H' t) (y t)) t)
    (hH' : H' t =ᶠ[𝓝 (y t)] fun x ↦ H t (κ (t, x)) - K x) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ κ (s, y s)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (θ.hamiltonianVectorField (H t) (κ (t, y t)))) := by
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ κ (s, y s)) t :=
    hκ.comp t (mdifferentiableAt_id.prodMk hy.differentiableAt.mdifferentiableAt)
  have hX := mfderiv_apply_hamiltonianVectorField_add_loopChartField hsymp hyU
    (hκ.comp (y t) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) hinv hH hσ hK hH'
  rw [← hX, ← hy.deriv, ← curveVelocity_comp_eq_mfderiv_apply_add_loopChartField hκ
    hy.differentiableAt hinv]
  exact hasMFDerivAt_curveVelocity hγ

section Closed

variable {κ : ℝ × F → M} {U : Set F} {σ : F [⋀^Fin 2]→L[ℝ] ℝ}

omit [IsManifold I ∞ M] [FiniteDimensional ℝ F] in
/-- A family `κ` smooth on `ℝ × U`, for `U` open in `F`, is differentiable at every point
`(t, z)` with `z ∈ U`. -/
theorem mdifferentiableAt_loopChart (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ U))
    (hU : IsOpen U) (t : ℝ) {z : F} (hz : z ∈ U) :
    MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, F)) I κ (t, z) :=
  (hκ.mdifferentiableOn (by simp)).mdifferentiableAt
    ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ t, hz⟩)

/-- **The derivative of the correcting Hamiltonian for a family of Darboux charts.** Let `θ` be
a closed two-form on `M`, `U` an open subset of `F` star-convex about `0`, and `κ` a family smooth
on `ℝ × U`, with each `κ t` symplectic from `ω₀` to `θ` on `U` with invertible differential
there, and let `σ` be `ω₀` as an alternating map. Then at each `y ∈ U` the derivative of
`K_t = loopChartHamiltonian I σ κ t` is `ι_{Y_t (y)} σ`, read as a continuous linear map on `F`:
the case of `SymplecticGeometry.Floer.hasFDerivAt_loopChartHamiltonian` where `κ t` pulls `θ`
back to `σ` because it is symplectic. -/
theorem hasFDerivAt_loopChartHamiltonian_of_isSymplecticMapOn (hθc : θ.IsClosed)
    (hU : IsOpen U) (hU₀ : StarConvex ℝ 0 U)
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    (hsymp : ∀ t, SmoothTwoForm.IsSymplecticMapOn ω₀.constSmooth θ (fun y ↦ κ (t, y)) U)
    (hσ : ∀ a b, σ ![a, b] = ω₀ a b) (t : ℝ) {y : F} (hy : y ∈ U) :
    HasFDerivAt (loopChartHamiltonian I σ κ t)
      ((ContinuousAlternatingMap.ofSubsingleton ℝ F ℝ (0 : Fin 1)).symm
        (loopChartForm I σ κ t y)) y :=
  hasFDerivAt_loopChartHamiltonian hθc hU hU₀ hκ hinv
    (fun t _ hy ↦ ((hsymp t).mpullback_apply hy).trans
      (SymplecticForm.constSmooth_val_eq hσ _)) t hy

/-- **Floer's equation read in a periodic family of Darboux charts.** Let `θ` be a closed
two-form on `M`, `U` an open subset of `F` star-convex about `0`, and `κ` a family smooth on
`ℝ × U`, with each `κ t` symplectic from `ω₀` to `θ` on `U` with invertible
differential there, as the family of
`TauCeti.SmoothForm.IsClosed.exists_periodic_isSymplecticMapOn_mfderiv_eq` is on its ball. Let
`σ` be `ω₀` as an alternating map, `K_t = loopChartHamiltonian I σ κ t` the correcting
Hamiltonian, `v` differentiable at `z` with `v z ∈ U`, `H z.2` differentiable at
`κ (z.2, v z)`, and `H'` a Hamiltonian on `F` with `H' z.2 = H z.2 ∘ κ z.2 - K_{z.2}` near
`v z`. Then `u (s, t) = κ (t, v (s, t))` solves Floer's equation
`∂ₛu + J (∂ₜu - X_{H_t}(u)) = 0` for `θ` at `z` exactly when `v` solves
`∂ₛv + J' (∂ₜv - X_{H'_t}(v)) = 0` for `ω₀` there, with `J' = (d κ_t)⁻¹ J d κ_t` the structure
`J` pulled back along `κ t`. -/
theorem isComplexLinearMap_perturbedFDeriv_loopChart_iff (hθc : θ.IsClosed) (hU : IsOpen U)
    (hU₀ : StarConvex ℝ 0 U)
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    (hsymp : ∀ t, SmoothTwoForm.IsSymplecticMapOn ω₀.constSmooth θ (fun y ↦ κ (t, y)) U)
    (hσ : ∀ a b, σ ![a, b] = ω₀ a b) {v : ℝ × ℝ → F} {z : ℝ × ℝ} (hvU : v z ∈ U)
    (hv : DifferentiableAt ℝ v z) {H : ℝ → M → ℝ}
    (hH : MDifferentiableAt I 𝓘(ℝ) (H z.2) (κ (z.2, v z))) {H' : ℝ → F → ℝ}
    (hH' : H' z.2 =ᶠ[𝓝 (v z)] fun x ↦ H z.2 (κ (z.2, x)) - loopChartHamiltonian I σ κ z.2 x)
    (J : AlmostComplexStructure (TangentSpace I (κ (z.2, v z)))) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (θ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ κ (w.2, v w)) z).toLinearMap ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J.transport (ContinuousLinearMap.IsInvertible.toContinuousLinearEquiv
          (hinv z.2 (v z) hvU)).toLinearEquiv.symm)
        (ω₀.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H' w.2) v z : ℝ × ℝ →ₗ[ℝ] F) :=
  isComplexLinearMap_perturbedFDeriv_loopChart_iff_of_hasFDerivAt (hsymp z.2) hvU
    (mdifferentiableAt_loopChart hκ hU _ hvU) hv
    (hinv z.2 (v z) hvU) hH hσ
    (hasFDerivAt_loopChartHamiltonian_of_isSymplecticMapOn hθc hU hU₀ hκ hinv hsymp hσ
      z.2 hvU) hH' J

/-- **The Floer energy density read in a periodic family of Darboux charts.** Under the
hypotheses of `SymplecticGeometry.Floer.isComplexLinearMap_perturbedFDeriv_loopChart_iff`, the
Floer energy density of `u (s, t) = κ (t, v (s, t))` for `θ` and `H` at `z` equals that of `v`
for `ω₀` and `H'`. -/
theorem floerEnergyDensity_loopChart (hθc : θ.IsClosed) (hU : IsOpen U)
    (hU₀ : StarConvex ℝ 0 U)
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    (hsymp : ∀ t, SmoothTwoForm.IsSymplecticMapOn ω₀.constSmooth θ (fun y ↦ κ (t, y)) U)
    (hσ : ∀ a b, σ ![a, b] = ω₀ a b) {v : ℝ × ℝ → F} {z : ℝ × ℝ} (hvU : v z ∈ U)
    (hv : DifferentiableAt ℝ v z) {H : ℝ → M → ℝ}
    (hH : MDifferentiableAt I 𝓘(ℝ) (H z.2) (κ (z.2, v z))) {H' : ℝ → F → ℝ}
    (hH' : H' z.2 =ᶠ[𝓝 (v z)] fun x ↦ H z.2 (κ (z.2, x)) - loopChartHamiltonian I σ κ z.2 x) :
    θ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ κ (w.2, v w)) z =
      ω₀.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) v z :=
  floerEnergyDensity_loopChart_of_hasFDerivAt (hsymp z.2) hvU
    (mdifferentiableAt_loopChart hκ hU _ hvU) hv
    (hinv z.2 (v z) hvU) hH hσ
    (hasFDerivAt_loopChartHamiltonian_of_isSymplecticMapOn hθc hU hU₀ hκ hinv hsymp hσ
      z.2 hvU) hH'

/-- **Hamiltonian orbits read in a periodic family of Darboux charts.** Under the hypotheses of
`SymplecticGeometry.Floer.isComplexLinearMap_perturbedFDeriv_loopChart_iff` on `θ`, `U`, `κ` and
`σ`, let `y : ℝ → F` be a curve with `y t ∈ U` and derivative `X_{H'_t} (y t)` at `t`, for `ω₀`,
where `H' t` agrees near `y t` with `H t ∘ κ t - K_t`, `K_t = loopChartHamiltonian I σ κ t`, and
`H t` is differentiable at `κ (t, y t)`. Then the curve `s ↦ κ (s, y s)` has derivative
`X_{H_t} (κ (t, y t))` at `t`, for `θ`. -/
theorem hasMFDerivAt_loopChart_hamiltonianVectorField (hθc : θ.IsClosed) (hU : IsOpen U)
    (hU₀ : StarConvex ℝ 0 U)
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    (hsymp : ∀ t, SmoothTwoForm.IsSymplecticMapOn ω₀.constSmooth θ (fun y ↦ κ (t, y)) U)
    (hσ : ∀ a b, σ ![a, b] = ω₀ a b) {H : ℝ → M → ℝ} {H' : ℝ → F → ℝ} {y : ℝ → F} {t : ℝ}
    (hyU : y t ∈ U) (hy : HasDerivAt y (ω₀.hamiltonianVectorField (H' t) (y t)) t)
    (hH : MDifferentiableAt I 𝓘(ℝ) (H t) (κ (t, y t)))
    (hH' : H' t =ᶠ[𝓝 (y t)] fun x ↦ H t (κ (t, x)) - loopChartHamiltonian I σ κ t x) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ κ (s, y s)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (θ.hamiltonianVectorField (H t) (κ (t, y t)))) :=
  hasMFDerivAt_loopChart_hamiltonianVectorField_of_hasFDerivAt (hsymp t) hyU
    (mdifferentiableAt_loopChart hκ hU _ hyU)
    (hinv t (y t) hyU) hH hσ
    (hasFDerivAt_loopChartHamiltonian_of_isSymplecticMapOn hθc hU hU₀ hκ hinv hsymp hσ
      t hyU) hy hH'

/-- **Periodic orbits read in a periodic family of Darboux charts.** Under the hypotheses of
`SymplecticGeometry.Floer.isComplexLinearMap_perturbedFDeriv_loopChart_iff` on `θ`, `U`, `κ` and
`σ`, let `κ` have period `1` in `t`, and let `y : ℝ → F` be a curve of period `1` with values in
`U` and derivative `X_{H'_t} (y t)` at every `t`, for `ω₀`, where `H' t` agrees near `y t` with
`H t ∘ κ t - K_t`, `K_t = loopChartHamiltonian I σ κ t`, and `H t` is differentiable at
`κ (t, y t)`. Then `t ↦ κ (t, y t)` is a `1`-periodic solution of the Hamiltonian field `X_{H_t}`
of `θ`. -/
theorem mem_periodicSolutions_loopChart (hθc : θ.IsClosed) (hU : IsOpen U)
    (hU₀ : StarConvex ℝ 0 U)
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    (hsymp : ∀ t, SmoothTwoForm.IsSymplecticMapOn ω₀.constSmooth θ (fun y ↦ κ (t, y)) U)
    (hσ : ∀ a b, σ ![a, b] = ω₀ a b) (hper : ∀ t y, κ (t + 1, y) = κ (t, y)) {H : ℝ → M → ℝ}
    {H' : ℝ → F → ℝ} {y : ℝ → F} (hyU : ∀ t, y t ∈ U)
    (hy : ∀ t, HasDerivAt y (ω₀.hamiltonianVectorField (H' t) (y t)) t) (hy₁ : Periodic y 1)
    (hH : ∀ t, MDifferentiableAt I 𝓘(ℝ) (H t) (κ (t, y t)))
    (hH' : ∀ t, H' t =ᶠ[𝓝 (y t)] fun x ↦ H t (κ (t, x)) - loopChartHamiltonian I σ κ t x) :
    (fun t ↦ κ (t, y t)) ∈ periodicSolutions (fun t ↦ θ.hamiltonianVectorField (H t)) 1 :=
  mem_periodicSolutions.2 ⟨fun t ↦ hasMFDerivAt_loopChart_hamiltonianVectorField hθc hU hU₀
    hκ hinv hsymp hσ (hyU t) (hy t) (hH t) (hH' t), fun t ↦ by rw [hy₁ t, hper]⟩

/-- **The flows of `H'` and `H` are conjugate by the family, for a field equal to `X_{H'}` on
`V`.** Under the hypotheses of
`SymplecticGeometry.Floer.isComplexLinearMap_perturbedFDeriv_loopChart_iff` on `θ`, `U`, `κ` and
`σ`, let the Hamiltonian field `X_t = X_{H_t}` of `θ` on `M` and a field `X'_t` on `F` be jointly
`C¹` in `(t, x)`, each `H t` differentiable, and `H' t` equal to `H t ∘ κ t - K_t` near every
point of `U`, with `K_t = loopChartHamiltonian I σ κ t`. Let `X'_t` agree with the Hamiltonian
field `X_{H'_t}` of `ω₀` on an open set `V ⊆ U`. If the trajectory `u ↦ φ'_{s,u} z` of `X'` from
`z` at time `s` is defined at time `t` and stays in `V` for all `u` between `s` and `t`, then
`κ (t, φ'_{s,t} z) = φ_{s,t} (κ (s, z))`, where `φ` and `φ'` are the maximal time-dependent flows
`TauCeti.timeDependentFlowOf` of `X` and `X'`. -/
theorem loopChart_timeDependentFlowOf_of_eqOn [T2Space M]
    [BoundarylessManifold I M] (hθc : θ.IsClosed) (hU : IsOpen U) (hU₀ : StarConvex ℝ 0 U)
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    (hsymp : ∀ t, SmoothTwoForm.IsSymplecticMapOn ω₀.constSmooth θ (fun y ↦ κ (t, y)) U)
    (hσ : ∀ a b, σ ![a, b] = ω₀ a b) {H : ℝ → M → ℝ} {H' : ℝ → F → ℝ} {X' : ℝ → F → F}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, θ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    (hX' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F).tangent 1
      (fun p : ℝ × F ↦ (⟨p.2, X' p.1 p.2⟩ : TangentBundle 𝓘(ℝ, F) F)))
    (hH : ∀ t, MDifferentiable I 𝓘(ℝ) (H t))
    (hH' : ∀ t, ∀ x ∈ U,
      H' t =ᶠ[𝓝 x] fun x ↦ H t (κ (t, x)) - loopChartHamiltonian I σ κ t x)
    {V : Set F} (hV : IsOpen V) (hVU : V ⊆ U)
    (hX'V : ∀ t, EqOn (X' t) (ω₀.hamiltonianVectorField (H' t)) V) {s t : ℝ} {z : F}
    (hdom : ((s, t), z) ∈ timeDependentFlowDomain (I := 𝓘(ℝ, F)) X')
    (hzV : ∀ u ∈ uIcc s t, timeDependentFlowOf (I := 𝓘(ℝ, F)) X' s u z ∈ V) :
    κ (t, timeDependentFlowOf (I := 𝓘(ℝ, F)) X' s t z) =
      timeDependentFlowOf (fun u ↦ θ.hamiltonianVectorField (H u)) s t (κ (s, z)) := by
  set φ : ℝ → F := fun u ↦ timeDependentFlowOf (I := 𝓘(ℝ, F)) X' s u z
  -- The trajectory of `z` is defined and lies in `V` on an open interval around `uIcc s t`.
  obtain ⟨a, b, hab, habO⟩ :=
    exists_Ioo_forall_mem_timeDependentFlowDomain_and_mem hX' hV hdom hzV
  -- On `Ioo a b`, the curve `u ↦ κ (u, φ'_{s,u} z)` solves the equation of `X`.
  have hγ : ∀ u ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ κ (u, φ u)) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (θ.hamiltonianVectorField (H u) (κ (u, φ u)))) := fun u hu ↦ by
    have hy : HasFDerivAt φ ((1 : ℝ →L[ℝ] ℝ).smulRight (X' u (φ u)) : ℝ →L[ℝ] F) u :=
      hasMFDerivAt_iff_hasFDerivAt.1 (hasMFDerivAt_timeDependentFlowOf hX' (habO u hu).1)
    replace hy : HasDerivAt φ (X' u (φ u)) u := by simpa using hy.hasDerivAt
    rw [hX'V u (habO u hu).2] at hy
    exact hasMFDerivAt_loopChart_hamiltonianVectorField hθc hU hU₀ hκ hinv hsymp hσ
      (hVU (habO u hu).2) hy (hH u _) (hH' u _ (hVU (habO u hu).2))
  have h := timeDependentFlowOf_eq_of_hasMFDerivAt hX hγ (hab left_mem_uIcc)
    (hab right_mem_uIcc)
  rwa [show φ s = z from timeDependentFlowOf_self _ _ _, eq_comm] at h

/-- **The flows of `H'` and `H` are conjugate by the family.** Under the hypotheses of
`SymplecticGeometry.Floer.isComplexLinearMap_perturbedFDeriv_loopChart_iff` on `θ`, `U`, `κ` and
`σ`, let the Hamiltonian fields `X_t = X_{H_t}` of `θ` on `M` and `X'_t = X_{H'_t}` of `ω₀` on
`F` be jointly `C¹` in `(t, x)`, each `H t` differentiable, and `H' t` equal to
`H t ∘ κ t - K_t` near every point of `U`, with `K_t = loopChartHamiltonian I σ κ t`. If the
trajectory `u ↦ φ'_{s,u} z` of `X'` from `z` at time `s` is defined at time `t` and stays in
`U` for all `u` between `s` and `t`, then `κ (t, φ'_{s,t} z) = φ_{s,t} (κ (s, z))`, where `φ`
and `φ'` are the maximal time-dependent flows `TauCeti.timeDependentFlowOf` of `X` and `X'`. -/
theorem loopChart_timeDependentFlowOf_hamiltonianVectorField [T2Space M]
    [BoundarylessManifold I M] (hθc : θ.IsClosed) (hU : IsOpen U) (hU₀ : StarConvex ℝ 0 U)
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    (hsymp : ∀ t, SmoothTwoForm.IsSymplecticMapOn ω₀.constSmooth θ (fun y ↦ κ (t, y)) U)
    (hσ : ∀ a b, σ ![a, b] = ω₀ a b) {H : ℝ → M → ℝ} {H' : ℝ → F → ℝ}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, θ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    (hX' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F).tangent 1
      (fun p : ℝ × F ↦
        (⟨p.2, ω₀.hamiltonianVectorField (H' p.1) p.2⟩ : TangentBundle 𝓘(ℝ, F) F)))
    (hH : ∀ t, MDifferentiable I 𝓘(ℝ) (H t))
    (hH' : ∀ t, ∀ x ∈ U,
      H' t =ᶠ[𝓝 x] fun x ↦ H t (κ (t, x)) - loopChartHamiltonian I σ κ t x)
    {s t : ℝ} {z : F}
    (hdom : ((s, t), z) ∈
      timeDependentFlowDomain (I := 𝓘(ℝ, F)) (fun u ↦ ω₀.hamiltonianVectorField (H' u)))
    (hzU : ∀ u ∈ uIcc s t,
      timeDependentFlowOf (I := 𝓘(ℝ, F)) (fun u ↦ ω₀.hamiltonianVectorField (H' u)) s u z ∈ U) :
    κ (t, timeDependentFlowOf (I := 𝓘(ℝ, F))
        (fun u ↦ ω₀.hamiltonianVectorField (H' u)) s t z) =
      timeDependentFlowOf (fun u ↦ θ.hamiltonianVectorField (H u)) s t (κ (s, z)) :=
  loopChart_timeDependentFlowOf_of_eqOn (X' := fun u ↦ ω₀.hamiltonianVectorField (H' u))
    hθc hU hU₀ hκ hinv hsymp hσ hX hX' hH hH' hU subset_rfl
    (fun _ ↦ eqOn_refl _ _) hdom hzU

/-- **The flows of `H'` and `H` are conjugate by the family near an orbit, for a field equal to
`X_{H'}` on `V`.** Under the hypotheses of
`SymplecticGeometry.Floer.loopChart_timeDependentFlowOf_of_eqOn`, let `y` be a solution
`y' u = X'_u (y u)` for all `u`, with `y u ∈ V` for `u ∈ [a, b]`, and `s ∈ [a, b]`. Then for `z`
near `y s` and every `t ∈ [a, b]`, `κ (t, φ'_{s,t} z) = φ_{s,t} (κ (s, z))`. -/
theorem eventually_loopChart_timeDependentFlowOf_of_eqOn [T2Space M]
    [BoundarylessManifold I M] (hθc : θ.IsClosed) (hU : IsOpen U) (hU₀ : StarConvex ℝ 0 U)
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    (hsymp : ∀ t, SmoothTwoForm.IsSymplecticMapOn ω₀.constSmooth θ (fun y ↦ κ (t, y)) U)
    (hσ : ∀ a b, σ ![a, b] = ω₀ a b) {H : ℝ → M → ℝ} {H' : ℝ → F → ℝ} {X' : ℝ → F → F}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, θ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    (hX' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F).tangent 1
      (fun p : ℝ × F ↦ (⟨p.2, X' p.1 p.2⟩ : TangentBundle 𝓘(ℝ, F) F)))
    (hH : ∀ t, MDifferentiable I 𝓘(ℝ) (H t))
    (hH' : ∀ t, ∀ x ∈ U,
      H' t =ᶠ[𝓝 x] fun x ↦ H t (κ (t, x)) - loopChartHamiltonian I σ κ t x)
    {V : Set F} (hV : IsOpen V) (hVU : V ⊆ U)
    (hX'V : ∀ t, EqOn (X' t) (ω₀.hamiltonianVectorField (H' t)) V)
    {y : ℝ → F} (hy : ∀ u, HasDerivAt y (X' u (y u)) u)
    {a b s : ℝ} (hyV : ∀ u ∈ Icc a b, y u ∈ V) (hs : s ∈ Icc a b) :
    ∀ᶠ z in 𝓝 (y s), ∀ t ∈ Icc a b,
      κ (t, timeDependentFlowOf (I := 𝓘(ℝ, F)) X' s t z) =
        timeDependentFlowOf (fun u ↦ θ.hamiltonianVectorField (H u)) s t (κ (s, z)) := by
  have hy' : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) y u ((1 : ℝ →L[ℝ] ℝ).smulRight (X' u (y u))) :=
    fun u ↦ hasMFDerivAt_iff_hasFDerivAt.2 (hy u).hasFDerivAt
  -- The points whose trajectory from time `s` is defined and in `V` at all times of `[a, b]`
  -- form an open set, which contains `y s` since the trajectory of `y s` is `y`.
  have hW := isOpen_setOf_forall_timeDependentFlowOf_mem (X := X') hX'
    (isCompact_Icc (a := a) (b := b)) (isOpen_univ.prod hV) s
  have hys : y s ∈ {z | ∀ u ∈ Icc a b,
      ((s, u), z) ∈ timeDependentFlowDomain (I := 𝓘(ℝ, F)) X' ∧
        (u, timeDependentFlowOf (I := 𝓘(ℝ, F)) X' s u z) ∈ univ ×ˢ V} := fun u hu ↦
    ⟨mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hy' s u, mem_univ _,
      (timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX' hy' s u).symm ▸ hyV u hu⟩
  filter_upwards [hW.mem_nhds hys] with z hz t ht
  have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
  exact loopChart_timeDependentFlowOf_of_eqOn hθc hU hU₀ hκ hinv hsymp hσ hX hX' hH hH' hV hVU
    hX'V (hz t ht).1 fun u hu ↦ (hz u (hsub hu)).2.2

/-- **The flows of `H'` and `H` are conjugate by the family near an orbit.** Under the hypotheses
of `SymplecticGeometry.Floer.loopChart_timeDependentFlowOf_hamiltonianVectorField`, let `y` be a
solution `y' u = X'_u (y u)` for all `u`, with `y u ∈ U` for `u ∈ [a, b]`, and `s ∈ [a, b]`. Then
for `z` near `y s` and every `t ∈ [a, b]`, `κ (t, φ'_{s,t} z) = φ_{s,t} (κ (s, z))`. With
`a = s = 0`, `b = 1` and `κ (1, ·) = κ (0, ·)`, the case `t = 1` reads
`κ_0 ∘ φ'_{0,1} = φ_{0,1} ∘ κ_0` near `y 0`. -/
theorem eventually_loopChart_timeDependentFlowOf_hamiltonianVectorField [T2Space M]
    [BoundarylessManifold I M] (hθc : θ.IsClosed) (hU : IsOpen U) (hU₀ : StarConvex ℝ 0 U)
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    (hsymp : ∀ t, SmoothTwoForm.IsSymplecticMapOn ω₀.constSmooth θ (fun y ↦ κ (t, y)) U)
    (hσ : ∀ a b, σ ![a, b] = ω₀ a b) {H : ℝ → M → ℝ} {H' : ℝ → F → ℝ}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, θ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    (hX' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F).tangent 1
      (fun p : ℝ × F ↦
        (⟨p.2, ω₀.hamiltonianVectorField (H' p.1) p.2⟩ : TangentBundle 𝓘(ℝ, F) F)))
    (hH : ∀ t, MDifferentiable I 𝓘(ℝ) (H t))
    (hH' : ∀ t, ∀ x ∈ U,
      H' t =ᶠ[𝓝 x] fun x ↦ H t (κ (t, x)) - loopChartHamiltonian I σ κ t x)
    {y : ℝ → F} (hy : ∀ u, HasDerivAt y (ω₀.hamiltonianVectorField (H' u) (y u)) u)
    {a b s : ℝ} (hyU : ∀ u ∈ Icc a b, y u ∈ U) (hs : s ∈ Icc a b) :
    ∀ᶠ z in 𝓝 (y s), ∀ t ∈ Icc a b,
      κ (t, timeDependentFlowOf (I := 𝓘(ℝ, F))
          (fun u ↦ ω₀.hamiltonianVectorField (H' u)) s t z) =
        timeDependentFlowOf (fun u ↦ θ.hamiltonianVectorField (H u)) s t (κ (s, z)) :=
  eventually_loopChart_timeDependentFlowOf_of_eqOn
    (X' := fun u ↦ ω₀.hamiltonianVectorField (H' u)) hθc hU hU₀ hκ hinv hsymp hσ hX hX' hH hH' hU
    subset_rfl (fun _ ↦ eqOn_refl _ _) hy hyU hs

/-- **The linearized return maps of an orbit and of its image are conjugate by the family, for a
field equal to `X_{H'}` on `V`.** Under the hypotheses of
`SymplecticGeometry.Floer.eventually_loopChart_timeDependentFlowOf_of_eqOn`, let
`κ (1, ·) = κ (0, ·)`, and let `y` be a solution `y' u = X'_u (y u)` in `V` with `y 1 = y 0`.
Write `P' = dysonSeriesLeft (fun t ↦ D X'_t (y t)) 1` for the linearized return map of `y` on `F`,
and `P` for the differential at `x = κ (0, y 0)` of the time-one map `φ_{0,1}` of `X` on `M`. Then
`d κ_0 (y 0) ∘ P' = P ∘ d κ_0 (y 0)`. -/
theorem mfderiv_loopChart_comp_dysonSeriesLeft_of_eqOn [T2Space M] [BoundarylessManifold I M]
    (hθc : θ.IsClosed) (hU : IsOpen U) (hU₀ : StarConvex ℝ 0 U)
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    (hsymp : ∀ t, SmoothTwoForm.IsSymplecticMapOn ω₀.constSmooth θ (fun y ↦ κ (t, y)) U)
    (hσ : ∀ a b, σ ![a, b] = ω₀ a b) (hκ₁ : ∀ z, κ (1, z) = κ (0, z))
    {H : ℝ → M → ℝ} {H' : ℝ → F → ℝ} {X' : ℝ → F → F}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, θ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    (hX' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F).tangent 1
      (fun p : ℝ × F ↦ (⟨p.2, X' p.1 p.2⟩ : TangentBundle 𝓘(ℝ, F) F)))
    (hH : ∀ t, MDifferentiable I 𝓘(ℝ) (H t))
    (hH' : ∀ t, ∀ x ∈ U,
      H' t =ᶠ[𝓝 x] fun x ↦ H t (κ (t, x)) - loopChartHamiltonian I σ κ t x)
    {V : Set F} (hV : IsOpen V) (hVU : V ⊆ U)
    (hX'V : ∀ t, EqOn (X' t) (ω₀.hamiltonianVectorField (H' t)) V)
    {y : ℝ → F} (hy : ∀ u, HasDerivAt y (X' u (y u)) u)
    (hyV : ∀ u, y u ∈ V) (hy₁ : y 1 = y 0) :
    (mfderiv 𝓘(ℝ, F) I (fun z ↦ κ (0, z)) (y 0) : F →L[ℝ] E) ∘L
        (dysonSeriesLeft (fun t ↦ fderiv ℝ (X' t) (y t)) 1 : F →L[ℝ] F) =
      (mfderiv I I (timeDependentFlowOf (fun t ↦ θ.hamiltonianVectorField (H t)) 0 1)
          (κ (0, y 0)) : E →L[ℝ] E) ∘L
        (mfderiv 𝓘(ℝ, F) I (fun z ↦ κ (0, z)) (y 0) : F →L[ℝ] E) := by
  set X : ℝ → (x : M) → TangentSpace I x := fun u ↦ θ.hamiltonianVectorField (H u)
  set κ₀ : F → M := fun z ↦ κ (0, z)
  -- `E` is finite-dimensional, hence complete, being isomorphic to `F` by an invertible
  -- differential of `κ 0`.
  have : FiniteDimensional ℝ E :=
    (hinv 0 (y 0) (hVU (hyV 0))).toContinuousLinearEquiv.toLinearEquiv.finiteDimensional
  -- The time-one maps are differentiable along the orbits `y` and `t ↦ κ (t, y t)`.
  have hy' : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) y u ((1 : ℝ →L[ℝ] ℝ).smulRight (X' u (y u))) :=
    fun u ↦ hasMFDerivAt_iff_hasFDerivAt.2 (hy u).hasFDerivAt
  have hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ κ (u, y u)) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (κ (u, y u)))) := fun u ↦
    hasMFDerivAt_loopChart_hamiltonianVectorField hθc hU hU₀ hκ hinv hsymp hσ (hVU (hyV u))
      (by rw [← hX'V u (hyV u)]; exact hy u) (hH u _) (hH' u _ (hVU (hyV u)))
  have hφ' : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) (timeDependentFlowOf X' 0 1) (y 0) :=
    mdifferentiableAt_timeDependentFlowOf hX'
      (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hy' 0 1)
  have hφ : MDifferentiableAt I I (timeDependentFlowOf X 0 1) (κ₀ (y 0)) :=
    mdifferentiableAt_timeDependentFlowOf hX
      (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0 1)
  have hφ'y : timeDependentFlowOf (I := 𝓘(ℝ, F)) X' 0 1 (y 0) = y 0 := by
    rw [timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX' hy', hy₁]
  -- Near `y 0`, `κ 0 ∘ φ'_{0,1} = φ_{0,1} ∘ κ 0`, since `κ 1 = κ 0`.
  have hconj : κ₀ ∘ timeDependentFlowOf (I := 𝓘(ℝ, F)) X' 0 1 =ᶠ[𝓝 (y 0)]
      timeDependentFlowOf X 0 1 ∘ κ₀ := by
    filter_upwards [eventually_loopChart_timeDependentFlowOf_of_eqOn hθc hU hU₀ hκ
      hinv hsymp hσ hX hX' hH hH' hV hVU hX'V hy (a := 0) (b := 1) (fun u _ ↦ hyV u)
      ⟨le_rfl, zero_le_one⟩] with z hz
    exact (hκ₁ _).symm.trans (hz 1 ⟨zero_le_one, le_rfl⟩)
  have h := hconj.mfderiv_comp_mfderiv hφ'y hφ' hφ
  rw [mfderiv_timeDependentFlowOf_eq_dysonSeriesLeft (X := X') hX' hy] at h
  simp only [zero_add, sub_zero] at h
  exact h

/-- **The linearized return maps of an orbit and of its image are conjugate by the family.** Under
the hypotheses of
`SymplecticGeometry.Floer.eventually_loopChart_timeDependentFlowOf_hamiltonianVectorField`, let
`κ (1, ·) = κ (0, ·)`, and let `y` be a solution `y' u = X'_u (y u)` in `U` with `y 1 = y 0`.
Write `P' = dysonSeriesLeft (fun t ↦ D X'_t (y t)) 1` for the linearized return map of `y` on `F`,
and `P` for the differential at `x = κ (0, y 0)` of the time-one map `φ_{0,1}` of `X` on `M`. Then
`d κ_0 (y 0) ∘ P' = P ∘ d κ_0 (y 0)`. -/
theorem mfderiv_loopChart_comp_dysonSeriesLeft [T2Space M] [BoundarylessManifold I M]
    (hθc : θ.IsClosed) (hU : IsOpen U) (hU₀ : StarConvex ℝ 0 U)
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    (hsymp : ∀ t, SmoothTwoForm.IsSymplecticMapOn ω₀.constSmooth θ (fun y ↦ κ (t, y)) U)
    (hσ : ∀ a b, σ ![a, b] = ω₀ a b) (hκ₁ : ∀ z, κ (1, z) = κ (0, z))
    {H : ℝ → M → ℝ} {H' : ℝ → F → ℝ}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, θ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    (hX' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F).tangent 1
      (fun p : ℝ × F ↦
        (⟨p.2, ω₀.hamiltonianVectorField (H' p.1) p.2⟩ : TangentBundle 𝓘(ℝ, F) F)))
    (hH : ∀ t, MDifferentiable I 𝓘(ℝ) (H t))
    (hH' : ∀ t, ∀ x ∈ U,
      H' t =ᶠ[𝓝 x] fun x ↦ H t (κ (t, x)) - loopChartHamiltonian I σ κ t x)
    {y : ℝ → F} (hy : ∀ u, HasDerivAt y (ω₀.hamiltonianVectorField (H' u) (y u)) u)
    (hyU : ∀ u, y u ∈ U) (hy₁ : y 1 = y 0) :
    (mfderiv 𝓘(ℝ, F) I (fun z ↦ κ (0, z)) (y 0) : F →L[ℝ] E) ∘L
        (dysonSeriesLeft (fun t ↦ fderiv ℝ (ω₀.hamiltonianVectorField (H' t)) (y t)) 1 :
          F →L[ℝ] F) =
      (mfderiv I I (timeDependentFlowOf (fun t ↦ θ.hamiltonianVectorField (H t)) 0 1)
          (κ (0, y 0)) : E →L[ℝ] E) ∘L
        (mfderiv 𝓘(ℝ, F) I (fun z ↦ κ (0, z)) (y 0) : F →L[ℝ] E) :=
  mfderiv_loopChart_comp_dysonSeriesLeft_of_eqOn
    (X' := fun u ↦ ω₀.hamiltonianVectorField (H' u)) hθc hU hU₀ hκ hinv hsymp hσ hκ₁ hX hX' hH hH'
    hU subset_rfl (fun _ ↦ eqOn_refl _ _) hy hyU hy₁

/-- **A point that the family carries along an orbit is a zero of `X_{H'}`.** Under the
hypotheses of `SymplecticGeometry.Floer.hasMFDerivAt_loopChart_hamiltonianVectorField` on `θ`,
`U`, `κ` and `σ`, let `z ∈ U` be such that the curve `s ↦ κ (s, z)` has derivative
`X_{H_t} (κ (t, z))` at `t`, for `θ`, with `H t` differentiable at `κ (t, z)` and `H' t` equal
to `H t ∘ κ t - K_t` near `z`, `K_t = loopChartHamiltonian I σ κ t`. Then the Hamiltonian
field `X_{H'_t}` of `ω₀` vanishes at `z`: the velocity `Y_t (z)` of the family already carries
the whole of `X_{H_t}`. -/
theorem hamiltonianVectorField_eq_zero_of_hasMFDerivAt_loopChart (hθc : θ.IsClosed)
    (hU : IsOpen U) (hU₀ : StarConvex ℝ 0 U)
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    (hsymp : ∀ t, SmoothTwoForm.IsSymplecticMapOn ω₀.constSmooth θ (fun y ↦ κ (t, y)) U)
    (hσ : ∀ a b, σ ![a, b] = ω₀ a b) {H : ℝ → M → ℝ} {H' : ℝ → F → ℝ} {t : ℝ} {z : F}
    (hz : z ∈ U)
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ κ (s, z)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (θ.hamiltonianVectorField (H t) (κ (t, z)))))
    (hH : MDifferentiableAt I 𝓘(ℝ) (H t) (κ (t, z)))
    (hH' : H' t =ᶠ[𝓝 z] fun x ↦ H t (κ (t, x)) - loopChartHamiltonian I σ κ t x) :
    ω₀.hamiltonianVectorField (H' t) z = 0 := by
  have hκt : MDifferentiableAt 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) z :=
    (mdifferentiableAt_loopChart hκ hU t hz).comp z
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hX := mfderiv_apply_hamiltonianVectorField_add_loopChartField (hsymp t) hz hκt
    (hinv t z hz) hH hσ
    (hasFDerivAt_loopChartHamiltonian_of_isSymplecticMapOn hθc hU hU₀ hκ hinv hsymp hσ t hz) hH'
  -- `d κ_t (z)` sends `Y_t (z)` to the velocity of `s ↦ κ (s, z)`, which is `X_{H_t} (κ (t, z))`.
  have hY : mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) z (loopChartField (F := F) I κ t z) =
      θ.hamiltonianVectorField (H t) (κ (t, z)) := by
    rw [mfderiv_apply_loopChartField (hinv t z hz), ← curveVelocityWithin_univ]
    exact curveVelocityWithin_eq_of_hasMFDerivWithinAt hγ.hasMFDerivWithinAt uniqueDiffWithinAt_univ
  refine (hinv t z hz).bijective.injective (Eq.trans ?_ (map_zero _).symm)
  exact add_eq_right.1 (((map_add _ _ _).symm.trans hX).trans hY.symm)

/-- **A point that the family carries along an orbit is a constant orbit of `H'`.** Under the
hypotheses of `SymplecticGeometry.Floer.hamiltonianVectorField_eq_zero_of_hasMFDerivAt_loopChart`
at every time, let `z ∈ U` be such that `κ (t, z) = γ t` for an orbit `γ` of `X_H`, for `θ`, as
for the periodic family of Darboux charts of
`TauCeti.SmoothForm.IsClosed.exists_periodic_isSymplecticMapOn_mfderiv_eq` along `γ` at
`z = 0`. Then the constant curve `z` is a `1`-periodic solution of the Hamiltonian field
`X_{H'_t}` of `ω₀`. -/
theorem const_mem_periodicSolutions_loopChart (hθc : θ.IsClosed)
    (hU : IsOpen U) (hU₀ : StarConvex ℝ 0 U)
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    (hsymp : ∀ t, SmoothTwoForm.IsSymplecticMapOn ω₀.constSmooth θ (fun y ↦ κ (t, y)) U)
    (hσ : ∀ a b, σ ![a, b] = ω₀ a b) {H : ℝ → M → ℝ} {H' : ℝ → F → ℝ} {z : F} (hz : z ∈ U)
    {γ : ℝ → M}
    (hγ : ∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (θ.hamiltonianVectorField (H t) (γ t))))
    (hκγ : ∀ t, κ (t, z) = γ t) (hH : ∀ t, MDifferentiableAt I 𝓘(ℝ) (H t) (γ t))
    (hH' : ∀ t, H' t =ᶠ[𝓝 z] fun x ↦ H t (κ (t, x)) - loopChartHamiltonian I σ κ t x) :
    (fun _ ↦ z) ∈
      periodicSolutions (I := 𝓘(ℝ, F)) (fun t ↦ ω₀.hamiltonianVectorField (H' t)) 1 := by
  obtain rfl : γ = fun t ↦ κ (t, z) := funext fun t ↦ (hκγ t).symm
  refine mem_periodicSolutions.2 ⟨fun t ↦ ?_, fun _ ↦ rfl⟩
  rw [hamiltonianVectorField_eq_zero_of_hasMFDerivAt_loopChart hθc hU hU₀ hκ hinv hsymp hσ hz
    (hγ t) (hH t) (hH' t)]
  exact hasMFDerivAt_iff_hasFDerivAt.2 (hasDerivAt_const t z).hasFDerivAt

open Metric in
/-- **A nondegenerate orbit reads as a nondegenerate stationary point.** Under the hypotheses of
`SymplecticGeometry.Floer.mfderiv_loopChart_comp_dysonSeriesLeft`, let `z ∈ U` be such that
`κ (t, z) = γ t` for an orbit `γ` of `X_H`, for `θ`, as for the periodic family of Darboux charts of
`TauCeti.SmoothForm.IsClosed.exists_periodic_isSymplecticMapOn_mfderiv_eq` along `γ` at `z = 0`.
Then `γ 0` is a nondegenerate fixed point of the time-one map `φ_{0,1}` of `X_H` exactly when the
linearized return map `dysonSeriesLeft (fun t ↦ D X'_t (z)) 1` of the constant orbit `z` of
`X' = X_{H'}` (`SymplecticGeometry.Floer.const_mem_periodicSolutions_loopChart`) fixes no
nonzero vector, the nondegeneracy hypothesis of Tau Ceti's
`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp`.
The two return maps are conjugate by the invertible map `d κ_0 (z)`. Unlike
`SymplecticGeometry.Floer.mfderiv_loopChart_comp_dysonSeriesLeft`, the field `X'` need only be
`C¹` on `ℝ × U`, since the claim depends on it only near `ℝ × {z}`. -/
theorem isNondegenerateFixedPt_timeDependentFlowOf_iff_loopChart [T2Space M]
    [BoundarylessManifold I M] (hθc : θ.IsClosed) (hU : IsOpen U) (hU₀ : StarConvex ℝ 0 U)
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    (hsymp : ∀ t, SmoothTwoForm.IsSymplecticMapOn ω₀.constSmooth θ (fun y ↦ κ (t, y)) U)
    (hσ : ∀ a b, σ ![a, b] = ω₀ a b) (hκ₁ : ∀ z, κ (1, z) = κ (0, z))
    {H : ℝ → M → ℝ} {H' : ℝ → F → ℝ}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, θ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    (hX' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F).tangent 1
      (fun p : ℝ × F ↦
        (⟨p.2, ω₀.hamiltonianVectorField (H' p.1) p.2⟩ : TangentBundle 𝓘(ℝ, F) F)) (univ ×ˢ U))
    (hH : ∀ t, MDifferentiable I 𝓘(ℝ) (H t))
    (hH' : ∀ t, ∀ x ∈ U,
      H' t =ᶠ[𝓝 x] fun x ↦ H t (κ (t, x)) - loopChartHamiltonian I σ κ t x)
    {z : F} (hz : z ∈ U) {γ : ℝ → M}
    (hγ : ∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (θ.hamiltonianVectorField (H t) (γ t))))
    (hκγ : ∀ t, κ (t, z) = γ t) :
    IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ θ.hamiltonianVectorField (H t)) 0 1)
        (γ 0) ↔
      ∀ v : F, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω₀.hamiltonianVectorField (H' t)) z) 1 v = v →
        v = 0 := by
  obtain rfl : γ = fun t ↦ κ (t, z) := funext fun t ↦ (hκγ t).symm
  have hX'z : ∀ t, ω₀.hamiltonianVectorField (H' t) z = 0 := fun t ↦
    hamiltonianVectorField_eq_zero_of_hasMFDerivAt_loopChart hθc hU hU₀ hκ hinv hsymp hσ hz
      (hγ t) (hH t _) (hH' t z hz)
  -- Cut the field `X'_t = X_{H'_t}` off by a bump `χ` about `z`, supported in `U`: the field
  -- `χ • X'` is `C¹` on all of `ℝ × F` and equals `X'` on the ball `V` where `χ = 1`.
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  let χ : ContDiffBump z := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  set X' : ℝ → F → F := fun t ↦ ω₀.hamiltonianVectorField (H' t)
  set Xχ : ℝ → F → F := fun t x ↦ χ x • X' t x
  have hX'c : ContDiffOn ℝ 1 (fun p : ℝ × F ↦ X' p.1 p.2) (univ ×ˢ U) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_prod_modelWithCornersSelf_iff.1
      ((contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F)).comp_contMDiffOn hX'))
  have hXχ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F).tangent 1
      (fun p : ℝ × F ↦ (⟨p.2, Xχ p.1 p.2⟩ : TangentBundle 𝓘(ℝ, F) F)) :=
    contMDiff_tangentBundle_mk_modelSpace contMDiff_snd
      (contMDiff_prod_modelWithCornersSelf_iff.2 (contMDiff_iff_contDiff.2
        (hX'c.contDiff_smul_of_tsupport_subset (isOpen_univ.prod hU)
          (χ.contDiff.comp contDiff_snd).contDiffOn
          ((tsupport_comp_subset_preimage χ continuous_snd).trans fun p hp ↦
            ⟨mem_univ _, hεU (χ.tsupport_eq ▸ hp)⟩))))
  have hXχV (t : ℝ) : EqOn (Xχ t) (X' t) (ball z (ε / 2)) := fun x hx ↦ by
    simp only [Xχ, χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_smul]
  have hzV : z ∈ ball z (ε / 2) := mem_ball_self (half_pos hε)
  have hconj := mfderiv_loopChart_comp_dysonSeriesLeft_of_eqOn hθc hU hU₀ hκ hinv hsymp hσ hκ₁ hX
    hXχ hH hH' isOpen_ball (fun x hx ↦ hεU (ball_subset_closedBall
      (ball_subset_ball (half_le_self hε.le) hx))) hXχV (y := fun _ ↦ z)
    (fun t ↦ by simpa only [hXχV t hzV, X', hX'z] using hasDerivAt_const t z) (fun _ ↦ hzV) rfl
  -- Near `z`, the cut-off field is `X'`, so the two have the same derivative at `z`.
  have hfd : (fun t ↦ fderiv ℝ (Xχ t) z) = fun t ↦ fderiv ℝ (X' t) z := funext fun t ↦
    Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzV) (hXχV t))
  rw [hfd] at hconj
  obtain ⟨A, hA⟩ := hinv 0 z hz
  rw [← hA] at hconj
  have : FiniteDimensional ℝ E := A.toLinearEquiv.finiteDimensional
  rw [isNondegenerateFixedPt_iff_not_hasEigenvalue_one
    ((timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX hγ 0 1).trans (hκ₁ z))
    (mdifferentiableAt_timeDependentFlowOf hX
      (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0 1))]
  -- The two return maps are conjugate by `A`, so they have the same eigenvalues. `A` and the
  -- return map in the chart are given on `F` and `E`, not on tangent spaces, whose module
  -- instances would not match those of the goal.
  refine (not_congr (hasEigenvalue_iff_of_intertwine (U := F) (W := E) (e := A.toLinearEquiv)
    (f := (dysonSeriesLeft (fun t ↦ fderiv ℝ (ω₀.hamiltonianVectorField (H' t)) z) 1 :
      F →L[ℝ] F).toLinearMap) (fun v ↦ congr($hconj v)) 1)).symm.trans ?_
  refine ⟨fun hnd v hv ↦ by_contra fun hv₀ ↦ hnd ?_, fun hnd h ↦ ?_⟩
  · exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (hv.trans (one_smul ℝ v).symm), hv₀⟩
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact hv.2 (hnd v (hv.apply_eq_smul.trans (one_smul ℝ v)))

end Closed

end Floer

end SymplecticGeometry.Floer

end
