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
public import TauCeti.Analysis.PDE.SeibergWitten.RadialGauge
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Contraction
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Derivative
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ModelSpace

/-!
# The velocity field of a family of charts, the form `ι_{Y_t} σ` and its primitive `K_t`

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

Its primitive vanishing at `0` is the correcting Hamiltonian `K_t`: where `U` is star-convex about
`0`, Tau Ceti's Poincaré lemma `StarConvex.extDeriv_poincareHomotopy` makes the Poincaré homotopy
operator with centre `0` of `ι_{Y_t} σ` a primitive of it, a zero-form, which we read as a
function on `F` as Tau Ceti's radial phase `TauCeti.SeibergWitten.radialPhase` does. It is the term
that corrects the Hamiltonian `H_t ∘ κ t` when Floer's equation on `M` is read in the charts
`κ t`.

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
* `SymplecticGeometry.Floer.hasFDerivAt_loopChartHamiltonian`: `d K_t = ι_{Y_t} σ` on `U`.
* `SymplecticGeometry.Floer.contDiffOn_loopChartHamiltonian`: `K_t (y)` is smooth in `(t, y)`
  on `ℝ × U` for `U` convex, and `SymplecticGeometry.Floer.periodic_loopChartHamiltonian`: it
  has period `c` in `t` when `κ` has.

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
  have hK : loopChartHamiltonian I σ κ t = SeibergWitten.radialPhase 0 (loopChartForm I σ κ t) :=
    funext (loopChartHamiltonian_def I σ κ t)
  have hd : DifferentiableAt ℝ (loopChartHamiltonian I σ κ t) y := by
    rw [hK]
    exact ((SeibergWitten.contDiffOn_radialPhase hU₀ hU hα).differentiableOn (by simp) y
      hy).differentiableAt (hU.mem_nhds hy)
  -- The Poincaré lemma, with the zero-form `K ι_{Y_t} σ` read as the function `K_t`.
  have h := hU₀.extDeriv_poincareHomotopy hU (hα.of_le (by simp)) hdα hy
  rw [funext (SeibergWitten.poincareHomotopy_eq_constOfIsEmpty_radialPhase 0 _),
    extDeriv_constOfIsEmpty, ← hK] at h
  rw [← h, Equiv.symm_apply_apply]
  exact hd.hasFDerivAt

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
  refine ((ContinuousAlternatingMap.apply ℝ F ℝ ![]).contDiff.comp_contDiffOn
    (Convex.contDiffOn_uncurry_poincareHomotopy (x₀ := (0 : F)) convex_univ uniqueDiffOn_univ hUc
      hU.uniqueDiffOn hU₀ hα)).congr fun q _ ↦ ?_
  simp [loopChartHamiltonian_def, SeibergWitten.poincareHomotopy_eq_constOfIsEmpty_radialPhase]

end SymplecticGeometry.Floer

end
