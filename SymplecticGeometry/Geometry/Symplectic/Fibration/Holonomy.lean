/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Connection
public import SymplecticGeometry.Geometry.Symplectic.Fibration.HorizontalDistribution
public import SymplecticGeometry.Geometry.Manifold.Submersion.Curvature
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Disc
public import TauCeti.Geometry.Symplectic.Flux.Hamiltonian
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Symplectic.Manifold.Flat
public import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Velocity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import SymplecticGeometry.Analysis.Complex.Circle
import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Period
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Integration.CylinderVariation
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.SymplecticIsotopy
import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.OfContMDiff
import SymplecticGeometry.Geometry.Manifold.Distribution.Horizontal
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Geometry.Manifold.MFDeriv.UniqueDifferential
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Arg
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Holonomy around loops that bound discs

A loop `γ : ℝ → B` *bounds a smooth disc* (`SymplecticGeometry.BoundsSmoothDisc IB γ`) when it is
the boundary `t ↦ w (exp (2πit))` of a map `w` of the plane that is smooth on the closed unit
disc. Such a loop is smooth and `1`-periodic, and it is the boundary of a smooth disc in the sense
of Tau Ceti (`TauCeti.IsSmoothDisc`): `D (s, t) = w ((1 - φ s) + φ s · exp (2πit))`, for a smooth
profile `φ` from `0` to `1`. Conversely, each loop `t ↦ D (s, t)` of a smooth disc `D` bounds a
smooth disc, namely `z ↦ D (s · ψ ‖z‖, arg z / 2π)`, where `ψ` vanishes near `0` and is `1` at
`1`: the map is constant near the origin, where the polar angle is not smooth, and away from
it smooth by `ContMDiff.contMDiffAt_comp_prodMk_arg`.

For an Ehresmann connection `D` on `proj : M → B` with an atlas `A` whose model fibre carries a
two-form `σ`, the holonomy around a loop `γ` at `b`, read in a chart `e` of `A` at `b`, is the
transport `hD.parallelTransportIn e e γ 0 1` from time `0` to time `1`. The connection has
*Hamiltonian holonomy around discs* when this holonomy is a Hamiltonian diffeomorphism of
`(F, σ)` for every loop that bounds a smooth disc and every chart at its base point.

A smooth disc `Δ` with centre `x` sweeps out loops `t ↦ Δ (s, t)` at `x`, constant for `s = 0`.
Read in a chart `e` at `x`, their holonomies form a diffeotopy of the model fibre
(`TauCeti.IsEhresmannConnection.holonomyDiffeotopy`), built with the library's
`TauCeti.Diffeotopy.ofContMDiff`: it starts at the identity since transport along a constant
curve is trivial, and it is jointly smooth because transport depends smoothly on a family of
curves (`TauCeti.IsEhresmannConnection.contMDiffOn_parallelTransportIn_param`). It ends at the
holonomy of the boundary loop of the disc, and for a symplectic connection all its slices
preserve `σ`.

The variation of this diffeotopy in `s` is computed on the cylinders swept out by transport:
for a loop `c` in the model fibre, the point `C (s, t, θ)` is the transport along
`t ↦ Δ (s, t)` from `0` to `t` of the point with coordinates `(Δ (s, 0), c θ)` in `e`
(`TauCeti.IsEhresmannConnection.transportedCylinder`). Starting at `Δ (s, 0)` rather than at the
centre `x` makes `C` smooth on an open set of parameters that contains `[0, 1] × ℝ × ℝ`, so
that its derivative in `s` is an ordinary one even at `s = 0` and `s = 1`; for `s ∈ [0, 1]`
the two starting points agree. Smoothness in the time `t` comes from the smoothness of
transport in a family of curves and in its final time
(`TauCeti.IsEhresmannConnection.contMDiffOn_parallelTransport_param_endTime`), and the same
argument, with a further parameter `a` beside `s`, makes the cylinders of a family `a ↦ Δ a`,
smooth for `a` in an open set, smooth in `a` too
(`TauCeti.IsEhresmannConnection.contMDiffOn_transportedCylinder_param`).

At `t = 1`, the cylinder is read through the holonomy diffeotopy `Φ`: for `s ∈ [0, 1]`,
`C (s, 1, θ) = e⁻¹ (x, Φ (s, c θ))`. Its derivative in `s` is an ordinary one, while the velocity
`X_s` of `Φ` is a derivative on `[0, 1]`, one-sided at the ends. The two are compared through the
fibre coordinate `r ↦ (e (C (r, 1, θ))).2`, a curve on `ℝ` that extends `r ↦ Φ (r, c θ)` and is
differentiable at every `s ∈ [0, 1]`, so that its derivative there is `X_s`
(`TauCeti.Diffeotopy.velocity_apply_eq_mfderiv`); two maps differentiable at `s` that agree on
`[0, 1]` have the same derivative there, as in the proof that the cylinder does not move in `s` at
`t = 0`.

For a two-form `τ` whose horizontal spaces form the connection, `τ (∂ₜC, ∂_θC) = 0`, so every
slice `(t, θ) ↦ C (s, t, θ)` has `τ`-area zero, and so has the derivative of that area in `s`.
The local form of the library's first variation formula,
`TauCeti.hasDerivAt_rectangleIntegral_slice_of_contMDiffOn`, computes this derivative, since `C`
is smooth for parameters `s` near `[0, 1]`.
The term at `t = 0` vanishes, and the term at `t = 1` is the line integral of `ι_{X_s} σ` along
the moved loop `θ ↦ Φ (s, c θ)` when `τ` restricts to `σ`. When `σ` is closed and the
slices of `Φ` preserve it, `ι_{X_s} σ` is closed, and its line integral along the moved loop is
its line integral along `c` (`TauCeti.Diffeotopy.pathIntegral_apply_eq`). This gives the
variation of holonomy, `TauCeti.IsEhresmannConnection.period_interior_velocity_holonomyDiffeotopy`.

## Main definitions

* `SymplecticGeometry.BoundsSmoothDisc IB γ`: the loop `γ` bounds a smooth disc.
* `SymplecticGeometry.BoundsSmoothDisc.path`: such a loop, as a based loop `Path (γ 0) (γ 0)`.
* `TauCeti.IsEhresmannConnection.HasHamiltonianDiscHolonomy hD A σ`: the holonomy of `D` around
  every loop that bounds a smooth disc, read in every chart of `A` at its base point, is a
  Hamiltonian diffeomorphism of `σ`.
* `TauCeti.IsEhresmannConnection.holonomyDiffeotopy`: the diffeotopy of the model fibre whose
  slice at `s` is the holonomy, read in a chart, of the loop `t ↦ Δ (s, t)` of a smooth disc.
* `TauCeti.IsEhresmannConnection.transportedCylinder`: the cylinder `C (s, t, θ)` swept out by
  transporting a loop of the fibre over `Δ (s, 0)` along the curves `t ↦ Δ (s, t)`.
* `TauCeti.IsEhresmannConnection.cylinderCurvatureIntegrand`: for tangent vectors `v₁ v₂` at
  `Δ (s, t)`, the value `τ(Ω(v₁, v₂), ∂_θC)` at `(s, t, θ)` of a two-form `τ`, with `Ω` the
  curvature tensor and `C` the transported cylinder.

## Main results

* `SymplecticGeometry.BoundsSmoothDisc.exists_isSmoothDisc`: a loop that bounds a smooth disc is
  the boundary of a smooth disc in the sense of Tau Ceti.
* `SymplecticGeometry.BoundsSmoothDisc.of_isSmoothDisc_slice`: every loop `t ↦ D (s, t)` of a
  smooth disc `D` bounds a smooth disc.
* `TauCeti.IsEhresmannConnection.hasHamiltonianDiscHolonomy_iff`: the definition, with the
  holonomy as the diffeomorphism `parallelTransportInDiffeomorph`.
* `TauCeti.SmoothForm.exists_mem_hamiltonianGroup_coe_eq_iff_of_comp_eq`: if `T' ∘ P = P ∘ T` for
  a diffeomorphism `P` preserving `σ`, then `T` is a Hamiltonian diffeomorphism exactly when `T'`
  is.
* `TauCeti.IsEhresmannConnection.exists_mem_hamiltonianGroup_parallelTransportIn_of_coordChange`:
  a change of trivialization whose coordinate change at the base point of a loop preserves `σ`
  conjugates the holonomy by that coordinate change, so it keeps the holonomy Hamiltonian, the
  Hamiltonian group being normal in the group of diffeomorphisms preserving `σ`
  (`TauCeti.SmoothForm.mul_mul_inv_mem_hamiltonianGroup`).
* `TauCeti.IsEhresmannConnection.hasHamiltonianDiscHolonomy_iff_forall_exists`: for an atlas whose
  coordinate changes preserve `σ`, one chart per loop suffices, by the change of trivialization
  above.
* `TauCeti.IsEhresmannConnection.contMDiff_parallelTransportIn_isSmoothDisc`: the holonomies of
  the loops of a smooth disc depend smoothly on the loop.
* `TauCeti.IsEhresmannConnection.final_holonomyDiffeotopy`: the holonomy diffeotopy of a disc
  ends at the holonomy of its boundary loop.
* `IsSymplectic.timeSlice_holonomyDiffeotopy_mem_diffeomorphStabilizer`, in the namespace
  `TauCeti.IsEhresmannConnection`: for a symplectic connection, every slice of the holonomy
  diffeotopy preserves `σ`.
* `TauCeti.IsEhresmannConnection.contMDiffOn_transportedCylinder`,
  `TauCeti.IsEhresmannConnection.transportedCylinder_add_one`: the transported cylinder is smooth
  where it starts in the base set of the chart, and `1`-periodic in `θ` for a periodic loop.
* `TauCeti.IsEhresmannConnection.contMDiffOn_transportedCylinder_param`: for a family `a ↦ Δ a`
  smooth for `a` in an open set, the transported cylinder is jointly smooth in `a` too.
* `TauCeti.IsEhresmannConnection.transportedCylinder_zero_of_isSmoothDisc`,
  `TauCeti.IsEhresmannConnection.mfderiv_transportedCylinder_zero_apply`: for a smooth disc and
  `s ∈ [0, 1]`, the cylinder starts at `e.symm (x, c θ)` and does not move in `s` at `t = 0`.
* `TauCeti.IsEhresmannConnection.mfderiv_transportedCylinder_apply_mem`,
  `TauCeti.IsEhresmannConnection.mfderiv_transportedCylinder_apply_mem_ker`: the derivative of the
  cylinder in `t` is horizontal, since its curves in `t` are horizontal lifts, and its derivative
  in `θ` is vertical, since its curves in `θ` stay in one fibre.
* `TauCeti.IsEhresmannConnection.val_mfderiv_transportedCylinder_eq_zero`,
  `TauCeti.IsEhresmannConnection.val_mfderiv_transportedCylinder_slice_eq_zero`: hence a two-form
  whose horizontal spaces are `D` vanishes on these two derivatives, and the integrand of the
  area of each slice `(t, θ) ↦ C (s, t, θ)` for that form is zero.
* `TauCeti.IsEhresmannConnection.mfderiv_proj_transportedCylinder`,
  `TauCeti.IsEhresmannConnection.mfderiv_transportedCylinder_eq_horizontalLiftField`: the
  derivatives of the cylinder project to those of `Δ`, so its derivative in `t` is the horizontal
  lift of any field whose value at `Δ (s, t)` is `∂ₜΔ (s, t)`.
* `TauCeti.IsEhresmannConnection.transportedCylinder_one_of_isSmoothDisc`,
  `TauCeti.IsEhresmannConnection.apply_transportedCylinder_one`: for `s ∈ [0, 1]`, the cylinder
  ends at the point with coordinates `(x, Φ (s, c θ))` in `e`, where `Φ` is the holonomy
  diffeotopy.
* `TauCeti.IsEhresmannConnection.mfderiv_transportedCylinder_one_apply`: at `t = 1` the
  derivative of the cylinder in `s` is the image under `d(e⁻¹)` of `(0, X_s)`, with `X_s` the
  velocity of `Φ`, for every `s ∈ [0, 1]`, ends included.
* `TauCeti.IsEhresmannConnection.apply_mfderiv_transportedCylinder_one_of_restrictsTo`: for a form
  `τ` that restricts to `σ` along an atlas containing `e`, its value at `t = 1` on the derivatives
  of the cylinder in `s` and `θ` is `σ (X_s, ∂_θ Φ (s, c θ))`, the integrand of the line
  integral of `ι_{X_s} σ` along the curve `θ ↦ Φ (s, c θ)`.
* `TauCeti.IsEhresmannConnection.integral_mpullback_mextDeriv_transportedCylinder_add_eq_zero`:
  for such a `τ`, the integral of `dτ (∂ₛC, ∂ₜC, ∂_θC)` over the square plus the integral of
  `τ (∂ₛC, ∂_θC)` along `t = 1` vanishes.
* `TauCeti.IsEhresmannConnection.period_interior_velocity_holonomyDiffeotopy`: the variation of
  holonomy, the line integral of `ι_{X_s} σ` along a loop `c` is minus the integral of
  `dτ (∂ₛC, ∂ₜC, ∂_θC)` over the square.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.4.
* [V. Guillemin, E. Lerman, S. Sternberg, *Symplectic Fibrations and Multiplicity
  Diagrams*][GuilleminLermanSternberg1996], §1.4.
-/

public section

noncomputable section

open Bundle Complex Function Set
open scoped ContDiff Manifold Topology Real

namespace SymplecticGeometry

section Disc

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]

variable (IB) in
/-- A loop `γ : ℝ → B` *bounds a smooth disc* when some map `w` of the complex plane to `B`,
smooth on the closed unit disc, has `w (exp (2πit)) = γ t` for every `t`. -/
def BoundsSmoothDisc (γ : ℝ → B) : Prop :=
  ∃ w : ℂ → B, ContMDiffOn 𝓘(ℝ, ℂ) IB ∞ w (Metric.closedBall 0 1) ∧
    ∀ t : ℝ, w (Circle.exp (2 * π * t)) = γ t

theorem boundsSmoothDisc_def (γ : ℝ → B) :
    BoundsSmoothDisc IB γ ↔ ∃ w : ℂ → B, ContMDiffOn 𝓘(ℝ, ℂ) IB ∞ w (Metric.closedBall 0 1) ∧
      ∀ t : ℝ, w (Circle.exp (2 * π * t)) = γ t :=
  Iff.rfl

/-- A constant loop bounds a smooth disc. -/
theorem boundsSmoothDisc_const (b : B) : BoundsSmoothDisc IB fun _ : ℝ ↦ b :=
  ⟨fun _ ↦ b, contMDiffOn_const, fun _ ↦ rfl⟩

namespace BoundsSmoothDisc

variable {γ : ℝ → B}

/-- A loop that bounds a smooth disc is `1`-periodic. -/
theorem periodic (h : BoundsSmoothDisc IB γ) : Periodic γ 1 := by
  obtain ⟨w, -, hw⟩ := h
  intro t
  rw [← hw, ← hw, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- A loop that bounds a smooth disc ends where it starts. -/
theorem apply_one (h : BoundsSmoothDisc IB γ) : γ 1 = γ 0 := by
  simpa using h.periodic 0

/-- A loop that bounds a smooth disc is smooth. -/
theorem contMDiff (h : BoundsSmoothDisc IB γ) : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ := by
  obtain ⟨w, hw, hγ⟩ := h
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ ↦ (Circle.exp (2 * π * t) : ℂ) :=
    (Circle.contDiff_coe_exp.comp (contDiff_const.mul contDiff_id)).contMDiff
  refine (hw.comp_contMDiff hc fun t ↦ ?_).congr fun t ↦ (hγ t).symm
  rw [mem_closedBall_zero_iff, Circle.norm_coe]

/-- A loop that bounds a smooth disc is continuous. -/
theorem continuous (h : BoundsSmoothDisc IB γ) : Continuous γ :=
  h.contMDiff.continuous

/-- A loop `γ` that bounds a smooth disc, as a loop based at `γ 0` parametrized by the unit
interval. -/
def path (h : BoundsSmoothDisc IB γ) : Path (γ 0) (γ 0) :=
  Path.ofLine h.continuous.continuousOn rfl h.apply_one

@[simp]
theorem path_apply (h : BoundsSmoothDisc IB γ) (t : unitInterval) : h.path t = γ t :=
  (rfl)

/-- **A loop that bounds a smooth disc bounds a disc of Tau Ceti.** If `γ` is the boundary of a
map `w` smooth on the closed unit disc, then `(s, t) ↦ w ((1 - φ s) + φ s · exp (2πit))`, for a
smooth profile `φ` from `0` to `1`, is a smooth disc bounding `γ` with centre `γ 0`. -/
theorem exists_isSmoothDisc (h : BoundsSmoothDisc IB γ) :
    ∃ D : ℝ × ℝ → B, TauCeti.IsSmoothDisc IB h.path D := by
  obtain ⟨w, hw, hγ⟩ := id h
  set φ := Real.smoothTransition
  let c : ℝ × ℝ → ℂ := fun z ↦ (1 - φ z.1 : ℝ) + (φ z.1 : ℝ) * Circle.exp (2 * π * z.2)
  have hc : ContDiff ℝ ∞ c := by
    have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff (n := ⊤)
    have hof : ContDiff ℝ ∞ fun t : ℝ ↦ (t : ℂ) := ofRealCLM.contDiff
    exact (hof.comp (contDiff_const.sub (hφ.comp contDiff_fst))).add
      ((hof.comp (hφ.comp contDiff_fst)).mul
        (Circle.contDiff_coe_exp.comp (contDiff_const.mul contDiff_snd)))
  have hcmem (z : ℝ × ℝ) : c z ∈ Metric.closedBall (0 : ℂ) 1 := by
    have h0 := Real.smoothTransition.nonneg z.1
    have h1 := Real.smoothTransition.le_one z.1
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 h1), Real.norm_of_nonneg h0, sub_add_cancel]
  have hc_one (t : ℝ) : c (1, t) = Circle.exp (2 * π * t) := by
    simp [c, φ]
  have hw1 : w 1 = γ 0 := by simpa using hγ 0
  refine ⟨w ∘ c, ⟨hw.comp_contMDiff hc.contMDiff hcmem, fun z ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
    fun s ↦ ?_⟩⟩
  · simp only [comp_apply, c]
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  · simp [c, φ, hw1]
  · simp only [comp_apply, hc_one, hγ, path_apply]
  · simp [c, hw1]

/-- **The slices of a smooth disc bound smooth discs.** For a smooth disc `D` and every `s`, the
loop `t ↦ D (s, t)` bounds a smooth disc: `z ↦ D (s · ψ ‖z‖, arg z / 2π)`, with `ψ` vanishing
near `0` and equal to `1` at `1`. -/
theorem of_isSmoothDisc_slice {x : B} {γ' : Path x x} {D : ℝ × ℝ → B}
    (hD : TauCeti.IsSmoothDisc IB γ' D) (s : ℝ) : BoundsSmoothDisc IB fun t ↦ D (s, t) := by
  set ψ : ℝ → ℝ := fun r ↦ Real.smoothTransition (2 * r - 1)
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (by fun_prop)
  refine ⟨fun z ↦ D (s * ψ ‖z‖, arg z / (2 * π)),
    fun z _ ↦ (?_ : ContMDiffAt 𝓘(ℝ, ℂ) IB ∞ _ z).contMDiffWithinAt, fun t ↦ ?_⟩
  · rcases lt_or_ge ‖z‖ (1 / 2) with hz | hz
    · -- Near the origin, the map is the centre of the disc.
      refine (contMDiffAt_const (c := x)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
      have : ψ ‖y‖ = 0 := Real.smoothTransition.zero_of_nonpos (by simp at hy; linarith)
      simp only [this, mul_zero]
      exact hD.apply_zero_eq _
    · have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
      have hr : ContDiffAt ℝ ∞ (fun y : ℂ ↦ s * ψ ‖y‖) z :=
        contDiffAt_const.mul (hψ.contDiffAt.comp z (contDiffAt_norm ℝ hz0))
      -- The disc, as a function of the radius and the angle `2πt`, is `2π`-periodic in the angle.
      exact ContMDiff.contMDiffAt_comp_prodMk_arg (G := fun q : ℝ × ℝ ↦ D (q.1, q.2 / (2 * π)))
        (hD.contMDiff.comp (contDiff_fst.prodMk (contDiff_snd.div_const _)).contMDiff)
        (fun r a ↦ by
          simpa only [one_mul] using
            Function.Periodic.div_const (f := fun t ↦ D (r, t))
              (fun t ↦ hD.apply_add_one (r, t)) (2 * π) a)
        hr hz0
  · have : ψ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [Circle.norm_coe, this, mul_one]
    exact Periodic.apply_arg_circleExp_div (g := fun t ↦ D (s, t))
      (fun t ↦ hD.apply_add_one (s, t)) t

end BoundsSmoothDisc

/-- Each loop `t ↦ Δ (s, t)` of a smooth disc `Δ` is smooth. -/
theorem _root_.TauCeti.IsSmoothDisc.contMDiff_slice {x : B} {γ : Path x x} {Δ : ℝ × ℝ → B}
    (hΔ : TauCeti.IsSmoothDisc IB γ Δ) (s : ℝ) : ContMDiff 𝓘(ℝ, ℝ) IB ∞ fun t ↦ Δ (s, t) :=
  hΔ.contMDiff.comp (contDiff_prodMk_right _).contMDiff

end Disc

end SymplecticGeometry

namespace TauCeti

namespace SmoothForm

/-- **Hamiltonian maps under conjugation.** Let `P` be a diffeomorphism of `M` that preserves a
two-form `σ`, and `T T' : M → M` maps with `T' ∘ P = P ∘ T`. Then `T` is a Hamiltonian
diffeomorphism of `σ` exactly when `T'` is: if `T = φ`, then `T' = P * φ * P⁻¹`, and if
`T' = φ'`, then `T = P⁻¹ * φ' * P`. -/
theorem exists_mem_hamiltonianGroup_coe_eq_iff_of_comp_eq {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold J ∞ M] {σ : SmoothTwoForm J M} {P : M ≃ₘ⟮J, J⟯ M}
    (hP : P ∈ diffeomorphStabilizer σ) {T T' : M → M} (h : T' ∘ P = P ∘ T) :
    (∃ φ ∈ hamiltonianGroup σ, ⇑φ = T) ↔ ∃ φ ∈ hamiltonianGroup σ, ⇑φ = T' := by
  -- One direction, for any `P` preserving `σ`; the other is the case of `P⁻¹`.
  have key : ∀ {P : M ≃ₘ⟮J, J⟯ M}, P ∈ diffeomorphStabilizer σ → ∀ {T T' : M → M},
      T' ∘ P = P ∘ T → (∃ φ ∈ hamiltonianGroup σ, ⇑φ = T) →
        ∃ φ ∈ hamiltonianGroup σ, ⇑φ = T' := by
    rintro P hP T T' h ⟨φ, hφ, rfl⟩
    refine ⟨P * φ * P⁻¹, mul_mul_inv_mem_hamiltonianGroup hP hφ, funext fun u ↦ ?_⟩
    rw [Diffeomorph.coe_mul, Diffeomorph.coe_mul, comp_apply, comp_apply,
      ← comp_apply (f := P) (g := φ), ← h, comp_apply, Diffeomorph.coe_inv, P.apply_symm_apply]
  refine ⟨key hP h, key (inv_mem hP) (funext fun u ↦ ?_)⟩
  have hu := congrFun h (P.symm u)
  rw [comp_apply, comp_apply, P.apply_symm_apply] at hu
  rw [comp_apply, comp_apply, Diffeomorph.coe_inv, hu, P.symm_apply_apply]

end SmoothForm

namespace IsEhresmannConnection

open SymplecticGeometry

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless]
  [T2Space M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless]
  [T2Space B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {n : ℕ∞} {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}
  (hD : IsEhresmannConnection IM IB n proj D) (A : MapFiber.Atlas F proj)
  (σ : SmoothTwoForm IF F)

/-- An Ehresmann connection `D` on `proj` has *Hamiltonian holonomy around discs*, for an atlas
`A` of `proj` and a two-form `σ` on its model fibre, when for every loop `γ` that bounds a smooth
disc and every chart `A.trivAt b` whose base set contains `γ 0`, the holonomy of `γ` read in
this chart, transport along `γ` from `0` to `1`, is a Hamiltonian diffeomorphism of `σ`. -/
def HasHamiltonianDiscHolonomy : Prop :=
  ∀ γ : ℝ → B, BoundsSmoothDisc IB γ → ∀ b : B, γ 0 ∈ (A.trivAt b).baseSet →
    ∃ φ ∈ SmoothForm.hamiltonianGroup σ,
      ⇑φ = hD.parallelTransportIn (A.trivAt b) (A.trivAt b) γ 0 1

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [T2Space M]
  [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B] in
theorem hasHamiltonianDiscHolonomy_def :
    hD.HasHamiltonianDiscHolonomy A σ ↔
      ∀ γ : ℝ → B, BoundsSmoothDisc IB γ → ∀ b : B, γ 0 ∈ (A.trivAt b).baseSet →
        ∃ φ ∈ SmoothForm.hamiltonianGroup σ,
          ⇑φ = hD.parallelTransportIn (A.trivAt b) (A.trivAt b) γ 0 1 :=
  Iff.rfl

variable {hD A σ}

/-- **Hamiltonian holonomy around discs, with the holonomy as a diffeomorphism.** For a smooth
Ehresmann connection on a proper map with a smooth atlas `A`, the connection has Hamiltonian
holonomy around discs exactly when, for every loop `γ` that bounds a smooth disc and every chart
`A.trivAt b` at `γ 0`, the diffeomorphism `parallelTransportInDiffeomorph` of transport along `γ`
from `0` to `1`, read in this chart, lies in the Hamiltonian group of `σ`. -/
theorem hasHamiltonianDiscHolonomy_iff {hD : IsEhresmannConnection IM IB ∞ proj D}
    (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM) :
    hD.HasHamiltonianDiscHolonomy A σ ↔
      ∀ γ : ℝ → B, ∀ hγ : BoundsSmoothDisc IB γ, ∀ b : B, ∀ hb : γ 0 ∈ (A.trivAt b).baseSet,
        hD.parallelTransportInDiffeomorph (A.trivAt b) (A.trivAt b) γ 0 1 le_top
            (hA.contMDiff_proj.of_le (by simp)) hfp (hγ.contMDiff.of_le (by simp))
            (hA.isContMDiff_trivAt b) (hA.isContMDiff_trivAt b) hb (hγ.apply_one ▸ hb) ∈
          SmoothForm.hamiltonianGroup σ := by
  refine (hasHamiltonianDiscHolonomy_def hD A σ).trans <| forall_congr' fun γ ↦
    forall_congr' fun hγ ↦ forall_congr' fun b ↦ forall_congr' fun hb ↦ ?_
  simp only [← SetLike.mem_coe]
  exact exists_mem_coe_eq_parallelTransportIn_iff ..

/-- **Hamiltonian holonomy under a change of trivialization.** Let `D` be a `C^n` Ehresmann
connection, `1 ≤ n`, on a proper `C^(n+1)` map `proj`, `γ` a `C^(n+1)` curve with `γ 1 = γ 0`, and
`e`, `e₂` trivializations whose base sets contain `γ 0`. If the coordinate change from `e₂` to `e`
at `γ 0` is a diffeomorphism `ψ` that preserves `σ`, and the holonomy of `γ` read in `e` is a
Hamiltonian diffeomorphism `φ` of `σ`, then the holonomy of `γ` read in `e₂` is a Hamiltonian
diffeomorphism of `σ` too, namely `ψ⁻¹ * φ * ψ`. -/
theorem exists_mem_hamiltonianGroup_parallelTransportIn_of_coordChange (hn : 1 ≤ n)
    (hf : ContMDiff IM IB (n + 1) proj) (hfp : IsProperMap proj) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB (n + 1) γ) (hγ₁ : γ 1 = γ 0) {e e₂ : Trivialization F proj}
    (he : γ 0 ∈ e.baseSet) (he₂ : γ 0 ∈ e₂.baseSet) {ψ : F ≃ₘ⟮IF, IF⟯ F}
    (hψ : ψ ∈ SmoothForm.diffeomorphStabilizer σ) (hψe : ⇑ψ = e₂.coordChange e (γ 0))
    {φ : F ≃ₘ⟮IF, IF⟯ F} (hφ : φ ∈ SmoothForm.hamiltonianGroup σ)
    (hφe : ⇑φ = hD.parallelTransportIn e e γ 0 1) :
    ∃ φ' ∈ SmoothForm.hamiltonianGroup σ, ⇑φ' = hD.parallelTransportIn e₂ e₂ γ 0 1 := by
  -- The inverse of `ψ` is the coordinate change back.
  have hψi : ⇑ψ⁻¹ = e.coordChange e₂ (γ 0) := by
    rw [Diffeomorph.coe_inv, ← Diffeomorph.toEquiv_coe_symm]
    exact Trivialization.symm_eq_coordChange_of_eq_coordChange he₂ he
      (by rw [Diffeomorph.coe_toEquiv, hψe])
  -- Transport read in `e₂` is transport read in `e`, conjugated by `ψ`.
  refine (SmoothForm.exists_mem_hamiltonianGroup_coe_eq_iff_of_comp_eq (inv_mem hψ)
    (funext fun v ↦ ?_)).1 ⟨φ, hφ, hφe⟩
  rw [comp_apply, comp_apply, hD.parallelTransportIn_coordChange hn hf hfp hγ he he₂ (hγ₁ ▸ he),
    hγ₁, ← hψi, ← hψe, Diffeomorph.coe_inv, ψ.apply_symm_apply]

/-- **One chart per loop suffices.** Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a
proper map `proj` with a smooth atlas `A` whose coordinate changes preserve `σ`. Then `D` has
Hamiltonian holonomy around discs exactly when the holonomy of every loop that bounds a smooth
disc is a Hamiltonian diffeomorphism of `σ` when read in some chart of `A` at its base point. -/
theorem hasHamiltonianDiscHolonomy_iff_forall_exists (hn : 1 ≤ n) (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM)
    (hH : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ)) :
    hD.HasHamiltonianDiscHolonomy A σ ↔
      ∀ γ : ℝ → B, BoundsSmoothDisc IB γ → ∃ b : B, γ 0 ∈ (A.trivAt b).baseSet ∧
        ∃ φ ∈ SmoothForm.hamiltonianGroup σ,
          ⇑φ = hD.parallelTransportIn (A.trivAt b) (A.trivAt b) γ 0 1 := by
  refine ⟨fun h γ hγ ↦ ⟨γ 0, A.mem_baseSet_trivAt _, h γ hγ _ (A.mem_baseSet_trivAt _)⟩,
    fun h γ hγ b₂ hb₂ ↦ ?_⟩
  obtain ⟨b, hb, φ, hφ, hφe⟩ := h γ hγ
  obtain ⟨ψ, hψ, hψe⟩ := MapFiber.Atlas.hasStructureGroup_iff.1 hH b₂ b (γ 0) hb₂ hb
  have hn' : (n : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast le_top
  exact hD.exists_mem_hamiltonianGroup_parallelTransportIn_of_coordChange hn
    (hA.contMDiff_proj.of_le hn') hfp (hγ.contMDiff.of_le hn') hγ.apply_one hb hb₂ hψ hψe hφ hφe

section HolonomyDiffeotopy

variable [CompleteSpace EF] [BoundarylessManifold IF F]
  {e : Trivialization F proj} {x : B} {γ : Path x x} {Δ : ℝ × ℝ → B}

omit [IsManifold IF ∞ F] [CompleteSpace EF] [BoundarylessManifold IF F] in
/-- **The holonomies of the slices of a disc depend smoothly on the slice.** Let `D` be a smooth
Ehresmann connection on a proper smooth map `proj`, `Δ` a smooth disc with centre `x`, and `e` a
trivialization of `proj`, smooth with a smooth inverse, whose base set contains `x`. The map
`(s, v) ↦` transport of `v` along the loop `t ↦ Δ (s, t)` from `0` to `1`, read in `e`, is smooth
on `[0, 1] × F`. -/
theorem contMDiff_parallelTransportIn_isSmoothDisc
    (hD : IsEhresmannConnection IM IB ∞ proj D) (hf : ContMDiff IM IB ∞ proj)
    (hfp : IsProperMap proj) (he : e.IsContMDiff ∞ IB IF IM)
    (hΔ : IsSmoothDisc IB γ Δ) (hx : x ∈ e.baseSet) :
    ContMDiff ((𝓡∂ 1).prod IF) IF ∞
      fun p : unitInterval × F ↦ hD.parallelTransportIn e e (fun t ↦ Δ (p.1, t)) 0 1 p.2 := by
  have hΔc : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IB ((⊤ : ℕ∞) + 1) Δ :=
    contMDiff_prod_modelWithCornersSelf_iff.2 (hΔ.contMDiff.of_le (by simp))
  have hT := hD.contMDiffOn_parallelTransportIn_param le_top (hf.of_le (by simp)) hfp
    isOpen_univ hΔc.contMDiffOn he.contMDiffOn_symm he.contMDiffOn 0 1
  exact hT.comp_contMDiff ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd)
    fun p ↦ ⟨mem_univ _, (hΔ.apply_seam p.1).symm ▸ hx, (hΔ.apply_seam_one p.1).symm ▸ hx⟩

/-- **The holonomy diffeotopy of a smooth disc.** Let `D` be a smooth Ehresmann connection on a
proper smooth map `proj`, `Δ` a smooth disc bounding a loop `γ` at `x`, and `e` a trivialization
of `proj`, smooth with a smooth inverse, whose base set contains `x`. The diffeotopy of the model
fibre `F` whose slice at time `s` is the holonomy of the loop `t ↦ Δ (s, t)` read in `e`, the
transport `hD.parallelTransportIn e e (fun t ↦ Δ (s, t)) 0 1`. It starts at the identity, since
the loop at `s = 0` is constant, and ends at the holonomy of the boundary loop
`t ↦ Δ (1, t)`. -/
def holonomyDiffeotopy (hD : IsEhresmannConnection IM IB ∞ proj D)
    (hf : ContMDiff IM IB ∞ proj) (hfp : IsProperMap proj)
    (he : e.IsContMDiff ∞ IB IF IM)
    (hΔ : IsSmoothDisc IB γ Δ) (hx : x ∈ e.baseSet) : Diffeotopy IF ∞ F :=
  Diffeotopy.ofContMDiff
    (fun s ↦ hD.parallelTransportInDiffeomorph e e (fun t ↦ Δ (s, t)) 0 1 le_top
      (hf.of_le (by simp)) hfp
      ((hΔ.contMDiff_slice _).of_le (by simp)) he he
        ((hΔ.apply_seam s).symm ▸ hx) ((hΔ.apply_seam_one s).symm ▸ hx))
    (by simpa only [coe_parallelTransportInDiffeomorph] using
      hD.contMDiff_parallelTransportIn_isSmoothDisc hf hfp he hΔ hx)
    fun v ↦ by
      simp only [coe_parallelTransportInDiffeomorph, Set.Icc.coe_zero, hΔ.apply_zero_eq]
      exact hD.parallelTransportIn_const (by simp) (hf.of_le (by simp)) hx 0 1 v

variable {hD : IsEhresmannConnection IM IB ∞ proj D} {hf : ContMDiff IM IB ∞ proj}
  {hfp : IsProperMap proj} {he : e.IsContMDiff ∞ IB IF IM}

/-- The holonomy diffeotopy of a disc `Δ` sends `(s, v)` to the transport of `v` along the loop
`t ↦ Δ (s, t)` from `0` to `1`, read in `e`. -/
@[simp]
theorem holonomyDiffeotopy_apply (hΔ : IsSmoothDisc IB γ Δ) (hx : x ∈ e.baseSet)
    (p : unitInterval × F) :
    hD.holonomyDiffeotopy hf hfp he hΔ hx p =
      hD.parallelTransportIn e e (fun t ↦ Δ (p.1, t)) 0 1 p.2 := by
  rw [holonomyDiffeotopy, Diffeotopy.ofContMDiff_apply, coe_parallelTransportInDiffeomorph]

/-- The slice at time `s` of the holonomy diffeotopy of a disc `Δ` is the holonomy of the loop
`t ↦ Δ (s, t)` read in `e`, as a diffeomorphism. -/
theorem timeSlice_holonomyDiffeotopy (hΔ : IsSmoothDisc IB γ Δ) (hx : x ∈ e.baseSet)
    (s : unitInterval) :
    (hD.holonomyDiffeotopy hf hfp he hΔ hx).timeSlice s =
      hD.parallelTransportInDiffeomorph e e (fun t ↦ Δ (s, t)) 0 1 le_top
        (hf.of_le (by simp)) hfp
        ((hΔ.contMDiff_slice _).of_le (by simp)) he he
        ((hΔ.apply_seam s).symm ▸ hx) ((hΔ.apply_seam_one s).symm ▸ hx) :=
  by rw [holonomyDiffeotopy, Diffeotopy.timeSlice_ofContMDiff]

/-- **The holonomy diffeotopy ends at the holonomy.** The final map of the holonomy diffeotopy of
a disc `Δ` is the holonomy, read in `e`, of its boundary loop `t ↦ Δ (1, t)`, the `1`-periodic
smooth loop that agrees with `γ` on `[0, 1]`: transport along it from `0` to `1`, as a
diffeomorphism. -/
theorem final_holonomyDiffeotopy (hΔ : IsSmoothDisc IB γ Δ) (hx : x ∈ e.baseSet) :
    (hD.holonomyDiffeotopy hf hfp he hΔ hx).final =
      hD.parallelTransportInDiffeomorph e e (fun t ↦ Δ (1, t)) 0 1 le_top (hf.of_le (by simp))
        hfp ((hΔ.contMDiff_slice _).of_le (by simp)) he he
        ((hΔ.apply_seam 1).symm ▸ hx) ((hΔ.apply_seam_one 1).symm ▸ hx) := by
  rw [Diffeotopy.final_def, timeSlice_holonomyDiffeotopy]
  simp only [Set.Icc.coe_one]

/-- **The holonomy diffeotopy of a symplectic connection is symplectic.** For a symplectic smooth
Ehresmann connection on a proper map with a smooth atlas `A`, every slice of the holonomy
diffeotopy of a disc, read in a chart of `A` whose base set contains the centre of the disc,
preserves `σ`. -/
theorem IsSymplectic.timeSlice_holonomyDiffeotopy_mem_diffeomorphStabilizer
    {A : MapFiber.Atlas F proj} {σ : SmoothTwoForm IF F} (h : hD.IsSymplectic A σ)
    (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM) {b : B}
    (hΔ : IsSmoothDisc IB γ Δ) (hx : x ∈ (A.trivAt b).baseSet) (s : unitInterval) :
    (hD.holonomyDiffeotopy hA.contMDiff_proj hfp (hA.isContMDiff_trivAt b) hΔ hx).timeSlice s ∈
      SmoothForm.diffeomorphStabilizer σ := by
  rw [timeSlice_holonomyDiffeotopy]
  exact h.parallelTransportInDiffeomorph_mem_diffeomorphStabilizer hfp hA
    (hΔ.contMDiff_slice _) _ _

end HolonomyDiffeotopy

section TransportedCylinder

variable {e : Trivialization F proj} {x : B} {γ : Path x x} {Δ : ℝ × ℝ → B} {c : ℝ → F}

/-- **The transported cylinder of a family of curves.** For a family of curves `t ↦ Δ (s, t)` in
`B`, a trivialization `e` of `proj` with fibre `F` and a map `c : ℝ → F`, the point
`hD.transportedCylinder e Δ c (s, t, θ)` is the transport along `t ↦ Δ (s, t)`, from time `0` to
time `t`, of the point with coordinates `(Δ (s, 0), c θ)` in `e`. For a smooth disc `Δ` with
centre `x` and `s ∈ [0, 1]`, it starts at `e.symm (x, c θ)`. -/
def transportedCylinder (hD : IsEhresmannConnection IM IB n proj D) (e : Trivialization F proj)
    (Δ : ℝ × ℝ → B) (c : ℝ → F) (p : ℝ × ℝ × ℝ) : M :=
  hD.parallelTransport (fun t ↦ Δ (p.1, t)) 0 p.2.1
    (e.toOpenPartialHomeomorph.symm (Δ (p.1, 0), c p.2.2))

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [T2Space M] [FiniteDimensional ℝ EB]
  [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B] in
theorem transportedCylinder_def (p : ℝ × ℝ × ℝ) :
    hD.transportedCylinder e Δ c p = hD.parallelTransport (fun t ↦ Δ (p.1, t)) 0 p.2.1
      (e.toOpenPartialHomeomorph.symm (Δ (p.1, 0), c p.2.2)) :=
  (rfl)

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [T2Space M] [IB.Boundaryless] in
variable [CompleteSpace EM] in
/-- **The curvature integrand of a transported cylinder.** Let `D` be an Ehresmann connection on
a smooth map `proj`, `τ` a two-form on `M`, `e` a trivialization of `proj`, `Δ : ℝ × ℝ → B`,
`c : ℝ → F` and `C = hD.transportedCylinder e Δ c`. For tangent vectors `v₁ v₂` of `B` at
`Δ (s, t)`, this is the value of `τ` at `C (s, t, θ)` on the curvature tensor `Ω(v₁, v₂)` of `D`
there and on the derivative `∂_θC` of `C` in `θ` at `(s, t, θ)`. -/
def cylinderCurvatureIntegrand (hD : IsEhresmannConnection IM IB ∞ proj D)
    (τ : SmoothTwoForm IM M) (hf : ContMDiff IM IB ∞ proj) (e : Trivialization F proj)
    (Δ : ℝ × ℝ → B) (c : ℝ → F) (s t θ : ℝ) (v₁ v₂ : TangentSpace IB (Δ (s, t))) : ℝ :=
  τ.val (hD.transportedCylinder e Δ c (s, t, θ))
    ![hD.curvatureTensor (by simp) ((hf _).of_le (by simp)) v₁ v₂,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) (s, t, θ) (0, 0, 1)]

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [T2Space M] [IB.Boundaryless] in
variable [CompleteSpace EM] in
theorem cylinderCurvatureIntegrand_def (hD : IsEhresmannConnection IM IB ∞ proj D)
    (τ : SmoothTwoForm IM M) (hf : ContMDiff IM IB ∞ proj) (e : Trivialization F proj)
    (Δ : ℝ × ℝ → B) (c : ℝ → F) (s t θ : ℝ) (v₁ v₂ : TangentSpace IB (Δ (s, t))) :
    hD.cylinderCurvatureIntegrand τ hf e Δ c s t θ v₁ v₂ =
      τ.val (hD.transportedCylinder e Δ c (s, t, θ))
        ![hD.curvatureTensor (by simp) ((hf _).of_le (by simp)) v₁ v₂,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) (s, t, θ) (0, 0, 1)] :=
  (rfl)

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [T2Space M] [FiniteDimensional ℝ EB]
  [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B] in
/-- At `t = 0` the transported cylinder is the point with coordinates `(Δ (s, 0), c θ)` in
`e`. -/
@[simp]
theorem transportedCylinder_zero (s θ : ℝ) :
    hD.transportedCylinder e Δ c (s, 0, θ) = e.toOpenPartialHomeomorph.symm (Δ (s, 0), c θ) := by
  rw [transportedCylinder_def, parallelTransport_self]

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [T2Space M] [FiniteDimensional ℝ EB]
  [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B] in
/-- The transported cylinder of a `1`-periodic map `c` is `1`-periodic in `θ`. -/
theorem transportedCylinder_add_one (hc : Periodic c 1) (s t θ : ℝ) :
    hD.transportedCylinder e Δ c (s, t, θ + 1) = hD.transportedCylinder e Δ c (s, t, θ) := by
  simp only [transportedCylinder_def, hc θ]

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [FiniteDimensional ℝ EB] [IB.Boundaryless]
  [T2Space B] in
/-- The transported cylinder of the constant family at `b` is `(s, t, θ) ↦ e⁻¹ (b, c θ)`, since
parallel transport along a constant curve is the identity. -/
theorem transportedCylinder_const (hn : 1 ≤ n) (hf : ContMDiff IM IB 2 proj) (b : B)
    (p : ℝ × ℝ × ℝ) :
    hD.transportedCylinder e (fun _ ↦ b) c p = e.toOpenPartialHomeomorph.symm (b, c p.2.2) := by
  rw [transportedCylinder_def, hD.parallelTransport_const (by exact_mod_cast hn) hf]

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [T2Space M] [FiniteDimensional ℝ EB]
  [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B] in
/-- For a smooth disc `Δ` with centre `x` and `s ∈ [0, 1]`, the transported cylinder starts at
`e.symm (x, c θ)`. -/
theorem transportedCylinder_zero_of_isSmoothDisc (hΔ : IsSmoothDisc IB γ Δ) (s : unitInterval)
    (θ : ℝ) :
    hD.transportedCylinder e Δ c (s, 0, θ) = e.toOpenPartialHomeomorph.symm (x, c θ) := by
  rw [transportedCylinder_zero, hΔ.apply_seam]

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [T2Space M] [FiniteDimensional ℝ EB]
  [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B] in
/-- **The transported cylinder does not move in `s` at `t = 0`.** For a smooth disc `Δ` and
`s ∈ [0, 1]`, the derivative of the transported cylinder at `(s, 0, θ)` in the direction of `s`
vanishes. -/
theorem mfderiv_transportedCylinder_zero_apply (hΔ : IsSmoothDisc IB γ Δ) {s : ℝ}
    (hs : s ∈ Icc 0 1) (θ : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) (s, 0, θ) (1, 0, 0) = 0 := by
  by_cases hC : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) (s, 0, θ)
  swap
  · rw [mfderiv_zero_of_not_mdifferentiableAt hC]
    -- `rw [zero_apply]` misses the pattern: the argument is typed as a tangent vector.
    exact zero_apply _
  -- Along the line `r ↦ (r, 0, θ)`, whose derivative sends `1` to `(1, 0, 0)`, the cylinder
  -- agrees on `[0, 1]` with a constant map.
  exact (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
    (uniqueDiffOn_Icc zero_lt_one s hs)).mfderiv_apply_eq_of_eqOn_comp hs hC
    (hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_prodMk_left s ((0 : ℝ), θ))).hasMFDerivWithinAt
    ((hasMFDerivAt_const (e.toOpenPartialHomeomorph.symm (x, c θ)) s).hasMFDerivWithinAt)
    (fun r hr ↦ transportedCylinder_zero_of_isSmoothDisc hΔ ⟨r, hr⟩ θ) 1

section Param

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [IN.Boundaryless]
  [T2Space N]

omit [IsManifold IF ∞ F] in
/-- **The transported cylinder is smooth in an extra parameter.** Let `D` be a smooth Ehresmann
connection on a proper smooth map `proj`, `e` a trivialization of `proj` with a smooth inverse,
`c : ℝ → F` smooth, `U` an open set of a finite-dimensional boundaryless Hausdorff manifold `N`,
and `Δ : N → ℝ × ℝ → B` a family with `(a, s, t) ↦ Δ a (s, t)` smooth on `U ×ˢ univ`. The map
`(a, s, t, θ) ↦ hD.transportedCylinder e (Δ a) c (s, t, θ)` is smooth on the set of the
`(a, s, t, θ)` with `a ∈ U` and `Δ a (s, 0) ∈ e.baseSet`. -/
theorem contMDiffOn_transportedCylinder_param (hD : IsEhresmannConnection IM IB ∞ proj D)
    (hf : ContMDiff IM IB ∞ proj) (hfp : IsProperMap proj)
    (he_symm : ContMDiffOn (IB.prod IF) IM ∞ e.toOpenPartialHomeomorph.symm e.target)
    {U : Set N} (hU : IsOpen U) {Δ : N → ℝ × ℝ → B}
    (hΔ : ContMDiffOn (IN.prod 𝓘(ℝ, ℝ × ℝ)) IB ∞ (fun p : N × ℝ × ℝ ↦ Δ p.1 p.2) (U ×ˢ univ))
    (hc : ContMDiff 𝓘(ℝ, ℝ) IF ∞ c) :
    ContMDiffOn (IN.prod 𝓘(ℝ, ℝ × ℝ × ℝ)) IM ∞
      (fun q : N × ℝ × ℝ × ℝ ↦ hD.transportedCylinder e (Δ q.1) c q.2)
      {q | q.1 ∈ U ∧ Δ q.1 (q.2.1, 0) ∈ e.baseSet} := by
  -- The curves `t ↦ Δ a (s, t)`, as a family with parameters `(a, s)`.
  have hΓ : ContMDiffOn ((IN.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) IB ((⊤ : ℕ∞) + 1)
      (fun p : (N × ℝ) × ℝ ↦ Δ p.1.1 (p.1.2, p.2)) ((U ×ˢ univ) ×ˢ univ) :=
    (hΔ.comp (contMDiff_fst.fst.prodMk (contMDiff_fst.snd.prodMk_space contMDiff_snd)).contMDiffOn
      fun _ (hp : _ ∈ (U ×ˢ univ) ×ˢ univ) ↦ ⟨hp.1.1, mem_univ _⟩).of_le (by simp)
  have hT := hD.contMDiffOn_parallelTransport_param_endTime le_top (hf.of_le (by simp)) hfp
    (hU.prod isOpen_univ) hΓ 0
  -- The parameters `((a, s), t)` and the point where the transport starts.
  have hv : ContMDiffOn (IN.prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (IB.prod IF) ∞
      (fun q : N × ℝ × ℝ × ℝ ↦ (Δ q.1 (q.2.1, 0), c q.2.2.2)) (U ×ˢ univ) :=
    (hΔ.comp (contMDiff_fst.prodMk ((by fun_prop : ContDiff ℝ ∞
        fun p : ℝ × ℝ × ℝ ↦ (p.1, (0 : ℝ))).contMDiff.comp contMDiff_snd)).contMDiffOn
      fun _ (hq : _ ∈ U ×ˢ univ) ↦ ⟨hq.1, mem_univ _⟩).prodMk
      (hc.comp ((by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ ↦ p.2.2).contMDiff.comp
        contMDiff_snd)).contMDiffOn
  have hg : ContMDiffOn (IN.prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (((IN.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).prod IM) ∞
      (fun q : N × ℝ × ℝ × ℝ ↦ (((q.1, q.2.1), q.2.2.1),
        e.toOpenPartialHomeomorph.symm (Δ q.1 (q.2.1, 0), c q.2.2.2)))
      {q | q.1 ∈ U ∧ Δ q.1 (q.2.1, 0) ∈ e.baseSet} :=
    ((contMDiff_fst.prodMk (contDiff_fst.contMDiff.comp contMDiff_snd)).prodMk
        (contDiff_snd.fst.contMDiff.comp contMDiff_snd)).contMDiffOn.prodMk
      (he_symm.comp (hv.mono fun _ hq ↦ ⟨hq.1, mem_univ _⟩) fun _ hq ↦ e.mem_target.2 hq.2)
  exact (hT.comp hg fun q hq ↦ ⟨⟨hq.1, mem_univ _⟩, e.proj_symm_apply' hq.2⟩).congr
    fun q _ ↦ transportedCylinder_def q.2

omit [IsManifold IF ∞ F] in
/-- **The transported cylinder is smooth.** Let `D` be a smooth Ehresmann connection on a proper
smooth map `proj`, `Δ : ℝ × ℝ → B` smooth, `e` a trivialization of `proj` with a smooth inverse,
and `c : ℝ → F` smooth. The transported cylinder is smooth in `(s, t, θ)` on the set of the
parameters with `Δ (s, 0) ∈ e.baseSet`. -/
theorem contMDiffOn_transportedCylinder (hD : IsEhresmannConnection IM IB ∞ proj D)
    (hf : ContMDiff IM IB ∞ proj) (hfp : IsProperMap proj)
    (he_symm : ContMDiffOn (IB.prod IF) IM ∞ e.toOpenPartialHomeomorph.symm e.target)
    (hΔ : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB ∞ Δ) (hc : ContMDiff 𝓘(ℝ, ℝ) IF ∞ c) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) IM ∞ (hD.transportedCylinder e Δ c)
      {p | Δ (p.1, 0) ∈ e.baseSet} :=
  -- The constant family, with parameters in `ℝ`, read at the parameter `0`.
  (hD.contMDiffOn_transportedCylinder_param (IN := 𝓘(ℝ, ℝ)) (Δ := fun _ : ℝ ↦ Δ) hf hfp he_symm
    isOpen_univ (hΔ.comp contMDiff_snd).contMDiffOn hc).comp
    ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id).contMDiffOn fun _ hp ↦ ⟨mem_univ _, hp⟩

end Param

omit [IsManifold IF ∞ F] in
/-- In the setting of `contMDiffOn_transportedCylinder`, the transported cylinder is smooth at
every `p` with `Δ (p.1, 0)` in the base set of `e`. -/
theorem contMDiffAt_transportedCylinder (hD : IsEhresmannConnection IM IB ∞ proj D)
    (hf : ContMDiff IM IB ∞ proj) (hfp : IsProperMap proj)
    (he_symm : ContMDiffOn (IB.prod IF) IM ∞ e.toOpenPartialHomeomorph.symm e.target)
    (hΔ : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB ∞ Δ) (hc : ContMDiff 𝓘(ℝ, ℝ) IF ∞ c)
    {p : ℝ × ℝ × ℝ} (hp : Δ (p.1, 0) ∈ e.baseSet) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) IM ∞ (hD.transportedCylinder e Δ c) p :=
  (hD.contMDiffOn_transportedCylinder hf hfp he_symm hΔ hc).contMDiffAt
    ((e.open_baseSet.preimage (hΔ.continuous.comp (by fun_prop))).mem_nhds hp)

/-! ### Horizontal and vertical derivatives -/

/-- For a `C^n` connection, `1 ≤ n`, on a proper `C^(n+1)` map, a `C^(n+1)` family `Δ` and an `s`
with `Δ (s, 0)` in the base set of `e`, each curve `t ↦ C (s, t, θ)` of the transported cylinder
is horizontal, as the transport of `e.symm (Δ (s, 0), c θ)` along `t ↦ Δ (s, t)`. -/
theorem isHorizontalMap_transportedCylinder (hn : 1 ≤ n) (hf : ContMDiff IM IB (n + 1) proj)
    (hfp : IsProperMap proj) (hΔ : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB (n + 1) Δ) {s : ℝ}
    (hs : Δ (s, 0) ∈ e.baseSet) (θ : ℝ) :
    IsHorizontalMap 𝓘(ℝ, ℝ) D fun t ↦ hD.transportedCylinder e Δ c (s, t, θ) := by
  simp only [transportedCylinder_def]
  exact hD.isHorizontalMap_parallelTransport hn hf hfp
    (hΔ.comp (contDiff_prodMk_right _).contMDiff) (e.proj_symm_apply' hs)

/-- For a `C^n` connection, `1 ≤ n`, on a proper `C^(n+1)` map and a `C^(n+1)` family `Δ`, the
transported cylinder at `(s, t, θ)` lies over `Δ (s, t)` when `Δ (s, 0)` is in the base set of
`e`. -/
theorem proj_transportedCylinder (hn : 1 ≤ n) (hf : ContMDiff IM IB (n + 1) proj)
    (hfp : IsProperMap proj) (hΔ : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB (n + 1) Δ) {s : ℝ}
    (hs : Δ (s, 0) ∈ e.baseSet) (t θ : ℝ) :
    proj (hD.transportedCylinder e Δ c (s, t, θ)) = Δ (s, t) := by
  rw [transportedCylinder_def]
  exact hD.apply_parallelTransport hn hf hfp (hΔ.comp (contDiff_prodMk_right _).contMDiff)
    (e.proj_symm_apply' hs) t

/-- **The derivative of the transported cylinder in `t` is horizontal.** For a `C^n` connection
`D`, `1 ≤ n`, on a proper `C^(n+1)` map and a `C^(n+1)` family `Δ`, the derivative of the
transported cylinder at `p` in the direction of `t` lies in `D` at `C p`, when `Δ (p.1, 0)` is in
the base set of `e`. -/
theorem mfderiv_transportedCylinder_apply_mem (hn : 1 ≤ n) (hf : ContMDiff IM IB (n + 1) proj)
    (hfp : IsProperMap proj) (hΔ : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB (n + 1) Δ) {p : ℝ × ℝ × ℝ}
    (hp : Δ (p.1, 0) ∈ e.baseSet) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) p (0, 1, 0) ∈
      D (hD.transportedCylinder e Δ c p) := by
  obtain ⟨s, t, θ⟩ := p
  exact (hD.isHorizontalMap_transportedCylinder hn hf hfp hΔ hp θ).mfderiv_apply_mem_of_hasDerivAt
    (g := fun r : ℝ ↦ (s, r, θ))
    ((hasDerivAt_const t s).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ)))

/-- **The derivative of the transported cylinder in `θ` is vertical.** For a `C^n` connection,
`1 ≤ n`, on a proper `C^(n+1)` map and a `C^(n+1)` family `Δ`, the derivative of the transported
cylinder at `p` in the direction of `θ` is in the kernel of the derivative of `proj`, when
`Δ (p.1, 0)` is in the base set of `e`: the curve `θ ↦ C (s, t, θ)` stays in the fibre over
`Δ (s, t)`. -/
theorem mfderiv_transportedCylinder_apply_mem_ker (hn : 1 ≤ n)
    (hf : ContMDiff IM IB (n + 1) proj) (hfp : IsProperMap proj)
    (hΔ : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB (n + 1) Δ) {p : ℝ × ℝ × ℝ} (hp : Δ (p.1, 0) ∈ e.baseSet) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) p (0, 0, 1) ∈
      (mfderiv IM IB proj (hD.transportedCylinder e Δ c p)).ker := by
  obtain ⟨s, t, θ⟩ := p
  -- Along the line through `(s, t, θ)` in the direction of `θ`, the projection of the cylinder
  -- is constant.
  refine mfderiv_apply_mem_ker_of_const_line (w := ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
    (hf.mdifferentiable (by simp)).mdifferentiableAt fun r ↦ ?_
  have hr : (s, t, θ) + r • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = (s, t, θ + r) := by
    ext <;> simp
  rw [hr, hD.proj_transportedCylinder hn hf hfp hΔ hp, hD.proj_transportedCylinder hn hf hfp hΔ hp]

/-- **A two-form defining the connection vanishes on the derivatives of the transported cylinder
in `t` and in `θ`.** Let `τ` be a two-form on `M` whose horizontal spaces form the connection
`D` of a proper `C^(n+1)` map, `1 ≤ n`, and `Δ` a `C^(n+1)` family. At every `p` with
`Δ (p.1, 0)` in the base set of `e`, `τ` pairs the derivative of the transported cylinder in `t`
with its derivative in `θ` to zero. -/
theorem val_mfderiv_transportedCylinder_eq_zero {τ : SmoothTwoForm IM M}
    (hτ : SmoothTwoForm.horizontalDistribution IB proj τ = D) (hn : 1 ≤ n)
    (hf : ContMDiff IM IB (n + 1) proj) (hfp : IsProperMap proj)
    (hΔ : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB (n + 1) Δ) {p : ℝ × ℝ × ℝ} (hp : Δ (p.1, 0) ∈ e.baseSet) :
    τ.val (hD.transportedCylinder e Δ c p)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) p (0, 1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) p (0, 0, 1)] = 0 :=
  SmoothTwoForm.val_eq_zero_of_mem_horizontalDistribution_of_mem_ker
    (hτ ▸ hD.mfderiv_transportedCylinder_apply_mem hn hf hfp hΔ hp)
    (hD.mfderiv_transportedCylinder_apply_mem_ker hn hf hfp hΔ hp)

/-- **The area integrand of each slice of the transported cylinder vanishes.** Let `τ` be a
two-form on `M` whose horizontal spaces form the connection `D` of a proper `C^(n+1)` map,
`1 ≤ n`, and `Δ` a `C^(n+1)` family with `Δ (s, 0)` in the base set of `e`. For the slice
`u (t, θ) = C (s, t, θ)` of the transported cylinder, the integrand
`τ (u q) (∂₁u q, ∂₂u q)` of its `τ`-area vanishes at every `q`. -/
theorem val_mfderiv_transportedCylinder_slice_eq_zero {τ : SmoothTwoForm IM M}
    (hτ : SmoothTwoForm.horizontalDistribution IB proj τ = D) (hn : 1 ≤ n)
    (hf : ContMDiff IM IB (n + 1) proj) (hfp : IsProperMap proj)
    (hΔ : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB (n + 1) Δ) {s : ℝ} (hs : Δ (s, 0) ∈ e.baseSet)
    (q : ℝ × ℝ) :
    τ.val (hD.transportedCylinder e Δ c (s, q))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) IM (fun q' ↦ hD.transportedCylinder e Δ c (s, q')) q (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) IM (fun q' ↦ hD.transportedCylinder e Δ c (s, q')) q (0, 1)] = 0 := by
  subst hτ
  obtain ⟨t, θ⟩ := q
  refine SmoothTwoForm.val_eq_zero_of_mem_horizontalDistribution_of_mem_ker (IB := IB)
    (proj := proj) ?_ ?_
  · exact (hD.isHorizontalMap_transportedCylinder hn hf hfp hΔ hs θ).mfderiv_apply_mem_of_hasDerivAt
      (f := fun q' ↦ hD.transportedCylinder e Δ c (s, q')) (g := fun r : ℝ ↦ (r, θ))
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ))
  · -- Along the line through `(t, θ)` in the direction of `θ`, the projection of the slice is
    -- constant.
    refine mfderiv_apply_mem_ker_of_const_line
      (f := fun q' ↦ hD.transportedCylinder e Δ c (s, q')) (z := (t, θ))
      (w := ((0 : ℝ), (1 : ℝ)))
      (hf.mdifferentiable (by simp)).mdifferentiableAt fun r ↦ ?_
    have hr : (t, θ) + r • ((0 : ℝ), (1 : ℝ)) = (t, θ + r) := by
      ext <;> simp
    rw [hr, hD.proj_transportedCylinder hn hf hfp hΔ hs,
      hD.proj_transportedCylinder hn hf hfp hΔ hs]

omit [IsManifold IF ∞ F] in
/-- **The projection of the derivatives of the transported cylinder.** For a smooth connection on
a proper smooth map, a smooth family `Δ`, a trivialization `e` with a smooth inverse and a smooth
`c`, at a point `(s, t, θ)` with `Δ (s, 0)` in the base set of `e`, the derivative of `proj`
sends the derivative of the transported cylinder along `w` to the derivative of `Δ` at `(s, t)`
along `(w.1, w.2.1)`. -/
theorem mfderiv_proj_transportedCylinder (hD : IsEhresmannConnection IM IB ∞ proj D)
    (hf : ContMDiff IM IB ∞ proj) (hfp : IsProperMap proj)
    (he_symm : ContMDiffOn (IB.prod IF) IM ∞ e.toOpenPartialHomeomorph.symm e.target)
    (hΔ : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB ∞ Δ) (hc : ContMDiff 𝓘(ℝ, ℝ) IF ∞ c) {s t θ : ℝ}
    (hs : Δ (s, 0) ∈ e.baseSet) (w : ℝ × ℝ × ℝ) :
    mfderiv IM IB proj (hD.transportedCylinder e Δ c (s, t, θ))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) (s, t, θ) w) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) IB Δ (s, t) (w.1, w.2.1) := by
  set C := hD.transportedCylinder e Δ c
  have hU : IsOpen {p : ℝ × ℝ × ℝ | Δ (p.1, 0) ∈ e.baseSet} :=
    e.open_baseSet.preimage (hΔ.continuous.comp (by fun_prop))
  have hC : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) IM C (s, t, θ) :=
    (hD.contMDiffAt_transportedCylinder hf hfp he_symm hΔ hc hs).mdifferentiableAt (by simp)
  -- Near `(s, t, θ)`, `proj ∘ C` is `Δ` composed with the linear projection `L`.
  have heq : proj ∘ C =ᶠ[𝓝 (s, t, θ)] fun p ↦ Δ (p.1, p.2.1) :=
    Filter.eventually_of_mem (hU.mem_nhds hs) fun p hp ↦
      hD.proj_transportedCylinder (by simp) (hf.of_le (by simp)) hfp (hΔ.of_le (by simp)) hp _ _
  let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hL : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) IB (fun p ↦ Δ (p.1, p.2.1)) (s, t, θ)
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) IB Δ (s, t)).comp L) :=
    (hΔ.mdifferentiableAt (by simp) (x := (s, t))).hasMFDerivAt.comp (s, t, θ)
      (L.hasMFDerivAt (x := (s, t, θ)))
  refine (mfderiv_comp_apply (s, t, θ) (hf.mdifferentiableAt (by simp)) hC w).symm.trans ?_
  rw [(hL.congr_of_eventuallyEq_abuse heq).mfderiv]
  -- The vector `w` is typed as a tangent vector of `ℝ × ℝ × ℝ`, so `comp_apply` does not
  -- rewrite; `L` sends `w` to `(w.1, w.2.1)` by definition.
  rfl

omit [IsManifold IF ∞ F] in
/-- **The derivative of the transported cylinder in `t` is a horizontal lift.** In the setting of
`mfderiv_proj_transportedCylinder`, for a field `v` on `B` whose value at `Δ (s, t)` is the
derivative of `Δ` in `t`, the derivative of the transported cylinder at `(s, t, θ)` in `t` is the
horizontal lift of `v` there. -/
theorem mfderiv_transportedCylinder_eq_horizontalLiftField
    (hD : IsEhresmannConnection IM IB ∞ proj D) (hf : ContMDiff IM IB ∞ proj)
    (hfp : IsProperMap proj)
    (he_symm : ContMDiffOn (IB.prod IF) IM ∞ e.toOpenPartialHomeomorph.symm e.target)
    (hΔ : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB ∞ Δ) (hc : ContMDiff 𝓘(ℝ, ℝ) IF ∞ c) {s t θ : ℝ}
    (hs : Δ (s, 0) ∈ e.baseSet) {v : Π b : B, TangentSpace IB b}
    (hv : v (Δ (s, t)) = mfderiv 𝓘(ℝ, ℝ × ℝ) IB Δ (s, t) (0, 1)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) (s, t, θ) (0, 1, 0) =
      hD.horizontalLiftField v (hD.transportedCylinder e Δ c (s, t, θ)) := by
  have hmem := hD.mfderiv_transportedCylinder_apply_mem (by simp) (hf.of_le (by simp)) hfp
    (hΔ.of_le (by simp)) (c := c) (p := (s, t, θ)) hs
  have hx : proj (hD.transportedCylinder e Δ c (s, t, θ)) = Δ (s, t) :=
    hD.proj_transportedCylinder (by simp) (hf.of_le (by simp)) hfp (hΔ.of_le (by simp)) hs _ _
  rw [horizontalLiftField_apply]
  refine congrArg Subtype.val ((hD.eq_horizontalLift_iff (w := ⟨_, hmem⟩)).2 ?_)
  refine (hD.mfderiv_proj_transportedCylinder hf hfp he_symm hΔ hc hs (0, 1, 0)).trans ?_
  exact hv.symm.trans (congrArg (fun b ↦ (v b : EB)) hx).symm

end TransportedCylinder

section HolonomyCylinder

variable [CompleteSpace EF] [BoundarylessManifold IF F]
  {e : Trivialization F proj} {x : B} {γ : Path x x} {Δ : ℝ × ℝ → B} {c : ℝ → F}
  {hD : IsEhresmannConnection IM IB ∞ proj D}

/-- **The transported cylinder at `t = 1`.** For a smooth disc `Δ` with centre `x`, a
trivialization `e` whose base set contains `x`, and `s ∈ [0, 1]`, the transported cylinder at
`(s, 1, θ)` is the point with coordinates `(x, Φ (s, c θ))` in `e`, where `Φ` is the holonomy
diffeotopy of `Δ` read in `e`. -/
theorem transportedCylinder_one_of_isSmoothDisc (hf : ContMDiff IM IB ∞ proj)
    (hfp : IsProperMap proj) (he : e.IsContMDiff ∞ IB IF IM)
    (hΔ : IsSmoothDisc IB γ Δ) (hx : x ∈ e.baseSet) (s : unitInterval) (θ : ℝ) :
    hD.transportedCylinder e Δ c (s, 1, θ) = e.toOpenPartialHomeomorph.symm
      (x, hD.holonomyDiffeotopy hf hfp he hΔ hx (s, c θ)) := by
  have h₀ : Δ ((s : ℝ), 0) ∈ e.baseSet := (hΔ.apply_seam s).symm ▸ hx
  have h₁ : Δ ((s : ℝ), 1) ∈ e.baseSet := (hΔ.apply_seam_one s).symm ▸ hx
  have h := hD.fiberInclusionMap_parallelTransportIn le_top (hf.of_le (by simp)) hfp
    ((hΔ.contMDiff_slice s).of_le (by simp)) h₀ h₁ (c θ)
  rw [holonomyDiffeotopy_apply, transportedCylinder_def, ← e.fiberInclusionMap_apply h₀, ← h,
    e.fiberInclusionMap_apply, hΔ.apply_seam_one]

/-- For a smooth disc `Δ` with centre `x` and `s ∈ [0, 1]`, the trivialization `e` sends the
transported cylinder at `(s, 1, θ)` to `(x, Φ (s, c θ))`, where `Φ` is the holonomy diffeotopy
of `Δ` read in `e`. -/
theorem apply_transportedCylinder_one (hf : ContMDiff IM IB ∞ proj)
    (hfp : IsProperMap proj) (he : e.IsContMDiff ∞ IB IF IM)
    (hΔ : IsSmoothDisc IB γ Δ) (hx : x ∈ e.baseSet) (s : unitInterval) (θ : ℝ) :
    e (hD.transportedCylinder e Δ c (s, 1, θ)) =
      (x, hD.holonomyDiffeotopy hf hfp he hΔ hx (s, c θ)) := by
  rw [transportedCylinder_one_of_isSmoothDisc hf hfp he hΔ hx, e.apply_symm_apply' hx]

/-- **The derivative in `s` of the transported cylinder at `t = 1`.** Let `Δ` be a smooth disc
with centre `x`, `e` a trivialization, smooth with a smooth inverse, whose base set contains `x`,
`c` a smooth map, and `Φ` the holonomy diffeotopy of `Δ` read in `e`. For `s ∈ [0, 1]`, ends
included, the derivative of the transported cylinder at `(s, 1, θ)` in the direction of `s` is the
image, under the derivative of `e⁻¹` at `(x, Φ (s, c θ))`, of `(0, X_s (Φ (s, c θ)))`, where
`X_s` is the velocity of `Φ`. -/
theorem mfderiv_transportedCylinder_one_apply (hf : ContMDiff IM IB ∞ proj)
    (hfp : IsProperMap proj) (he : e.IsContMDiff ∞ IB IF IM)
    (hΔ : IsSmoothDisc IB γ Δ) (hx : x ∈ e.baseSet)
    (hc : ContMDiff 𝓘(ℝ, ℝ) IF ∞ c) (s : unitInterval) (θ : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) ((s : ℝ), 1, θ) (1, 0, 0) =
      mfderiv (IB.prod IF) IM e.toOpenPartialHomeomorph.symm
        (x, hD.holonomyDiffeotopy hf hfp he hΔ hx (s, c θ))
        ((0 : EB), (hD.holonomyDiffeotopy hf hfp he hΔ hx).velocity s
          (hD.holonomyDiffeotopy hf hfp he hΔ hx (s, c θ))) := by
  set Φ := hD.holonomyDiffeotopy hf hfp he hΔ hx
  -- On `[0, 1]`, the slice `t = 1` of the cylinder is `r ↦ e⁻¹ (x, Φ (r, c θ))`.
  have hC1 (r : unitInterval) : hD.transportedCylinder e Δ c ((r : ℝ), 1, θ) =
      e.toOpenPartialHomeomorph.symm (x, Φ (r, c θ)) :=
    transportedCylinder_one_of_isSmoothDisc hf hfp he hΔ hx r θ
  obtain ⟨C, hC⟩ : ∃ C, C = hD.transportedCylinder e Δ c := ⟨_, rfl⟩
  rw [← hC]
  rw [← hC] at hC1
  have hCd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) IM C ((s : ℝ), 1, θ) :=
    hC ▸ (hD.contMDiffAt_transportedCylinder hf hfp he.contMDiffOn_symm hΔ.contMDiff hc
      ((congrArg (· ∈ e.baseSet) (hΔ.apply_seam s)).mpr hx)).mdifferentiableAt (by simp)
  have hmem : C ((s : ℝ), 1, θ) ∈ e.source := by
    rw [hC1]
    exact e.toOpenPartialHomeomorph.map_target (e.mem_target.2 hx)
  have hed : MDifferentiableAt IM (IB.prod IF) e (C ((s : ℝ), 1, θ)) :=
    (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hmem)).mdifferentiableAt (by simp)
  -- The line `r ↦ (r, 1, θ)` and its derivative.
  have hι : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun r : ℝ ↦ (r, (1 : ℝ), θ)) s
      (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_prodMk_left (s : ℝ) ((1 : ℝ), θ))
  -- The fibre coordinate of the cylinder along the line extends `r ↦ Φ (r, c θ)` past `[0, 1]`.
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → F, g = fun r ↦ (e (C (r, 1, θ))).2 := ⟨_, rfl⟩
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) IF g s := hgdef ▸
    mdifferentiableAt_snd.comp (s : ℝ) (hed.comp (s : ℝ) (hCd.comp (s : ℝ) hι.mdifferentiableAt))
  have hgΦ (r : unitInterval) : g r = Φ (r, c θ) := by
    rw [hgdef]; dsimp only; rw [hC1 r, e.apply_symm_apply' hx]
  have hX := Φ.velocity_apply_eq_mfderiv (by simp) hgΦ hg
  have hesd : MDifferentiableAt (IB.prod IF) IM e.toOpenPartialHomeomorph.symm (x, g s) :=
    (he.contMDiffOn_symm.contMDiffAt
      (e.open_target.mem_nhds (e.mem_target.2 hx))).mdifferentiableAt (by simp)
  -- Along the line, the cylinder agrees on `[0, 1]` with `r ↦ e⁻¹ (x, g r)`.
  refine ((uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
    (uniqueDiffOn_Icc zero_lt_one s s.property)).mfderiv_apply_eq_of_eqOn_comp s.property hCd
    hι.hasMFDerivWithinAt (hesd.hasMFDerivAt.comp (s : ℝ)
      ((hasMFDerivAt_const x (s : ℝ)).prodMk hg.hasMFDerivAt)).hasMFDerivWithinAt
    (fun r hr ↦ by rw [comp_apply, comp_apply, hC1 ⟨r, hr⟩, ← hgΦ ⟨r, hr⟩]) 1).trans ?_
  rw [hX, ← hgΦ]
  -- The tangent space of `B × F` at `(x, g s)` is `EB × EF` only by definition, so the composite
  -- and the pair are evaluated through `exact`, up to that unfolding.
  exact congrArg (mfderiv (IB.prod IF) IM e.toOpenPartialHomeomorph.symm (x, g s))
    (ContinuousLinearMap.prod_apply (R := ℝ) 0 (mfderiv 𝓘(ℝ, ℝ) IF g s) 1)

/-- **The coupling integrand on the edge `t = 1`.** Let `Δ` be a smooth disc with centre `x`,
`c` a smooth map, `e = A.trivAt b` a chart of an atlas `A`, smooth with a smooth inverse, whose
base set contains `x`, and `Φ` the holonomy diffeotopy of `Δ` read in `e`. If the two-form `τ`
restricts to `σ` along `A`, then for `s ∈ [0, 1]` the value of `τ` at the point `C (s, 1, θ)` of
the transported cylinder `C`, on the derivatives of `C` in `s` and in `θ`, is
`σ (X_s, ∂_θ Φ (s, c θ))` at `Φ (s, c θ)`, where `X_s` is the velocity of `Φ`: the integrand of
the line integral of the contraction of `σ` with `X_s` along the curve `θ ↦ Φ (s, c θ)`. -/
theorem apply_mfderiv_transportedCylinder_one_of_restrictsTo {A : MapFiber.Atlas F proj} {b : B}
    (hA : A.trivAt b = e) {σ : SmoothTwoForm IF F} {τ : SmoothTwoForm IM M}
    (hτ : A.RestrictsTo σ τ) (hf : ContMDiff IM IB ∞ proj)
    (hfp : IsProperMap proj) (he : e.IsContMDiff ∞ IB IF IM)
    (hΔ : IsSmoothDisc IB γ Δ) (hx : x ∈ e.baseSet)
    (hc : ContMDiff 𝓘(ℝ, ℝ) IF ∞ c) (s : unitInterval) (θ : ℝ) :
    τ.val (hD.transportedCylinder e Δ c ((s : ℝ), 1, θ))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) ((s : ℝ), 1, θ) (1, 0, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) ((s : ℝ), 1, θ) (0, 0, 1)] =
      σ.val (hD.holonomyDiffeotopy hf hfp he hΔ hx (s, c θ))
        ![(hD.holonomyDiffeotopy hf hfp he hΔ hx).velocity s
            (hD.holonomyDiffeotopy hf hfp he hΔ hx (s, c θ)),
          Manifold.curveVelocity IF
            (fun θ ↦ hD.holonomyDiffeotopy hf hfp he hΔ hx (s, c θ)) θ] := by
  subst hA
  set C := hD.transportedCylinder (A.trivAt b) Δ c
  set Φ := hD.holonomyDiffeotopy hf hfp he hΔ hx
  set ι := (A.trivAt b).fiberInclusionMap hx
  have hesd : MDifferentiableAt (IB.prod IF) IM (A.trivAt b).toOpenPartialHomeomorph.symm
      (x, Φ (s, c θ)) :=
    (he.contMDiffOn_symm.contMDiffAt ((A.trivAt b).open_target.mem_nhds
      ((A.trivAt b).mem_target.2 hx))).mdifferentiableAt (by simp)
  -- The loop `θ ↦ Φ (s, c θ)` and the slice `θ ↦ C (s, 1, θ)`, which is its image under `ι`.
  set φ : ℝ → F := fun θ ↦ Φ (s, c θ)
  have hφ : MDifferentiableAt 𝓘(ℝ, ℝ) IF φ θ :=
    ((Φ.contMDiff.comp (contMDiff_const.prodMk hc)).mdifferentiable (by simp)) θ
  have hCι : (fun θ' : ℝ ↦ C ((s : ℝ), 1, θ')) = ι ∘ φ := funext fun θ' ↦ by
    simp only [comp_apply, C, ι, φ, Φ, (A.trivAt b).fiberInclusionMap_apply,
      transportedCylinder_one_of_isSmoothDisc hf hfp he hΔ hx]
  have hιd : MDifferentiableAt IF IM ι (φ θ) :=
    ((A.trivAt b).contMDiff_fiberInclusionMap he.contMDiffOn_symm hx).mdifferentiableAt (by simp)
  have hCd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) IM C ((s : ℝ), 1, θ) :=
    (hD.contMDiffAt_transportedCylinder hf hfp he.contMDiffOn_symm hΔ.contMDiff hc
      ((congrArg (· ∈ (A.trivAt b).baseSet) (hΔ.apply_seam s)).mpr hx)).mdifferentiableAt
      (by simp)
  -- The derivative in `θ`.
  have hdθ : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM C ((s : ℝ), 1, θ) (0, 0, 1) =
      mfderiv IF IM ι (φ θ) (Manifold.curveVelocity IF φ θ) := by
    rw [← hCd.curveVelocity_comp_mfderiv (g := fun r : ℝ ↦ ((s : ℝ), (1 : ℝ), r))
      ((hasDerivAt_const θ (s : ℝ)).prodMk ((hasDerivAt_const θ (1 : ℝ)).prodMk
        (hasDerivAt_id θ))), comp_def, hCι, Manifold.curveVelocity_map hιd hφ]
  -- The derivative in `s`.
  have hds : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM C ((s : ℝ), 1, θ) (1, 0, 0) =
      mfderiv IF IM ι (φ θ) (Φ.velocity s (Φ (s, c θ))) := by
    rw [mfderiv_transportedCylinder_one_apply hf hfp he hΔ hx hc,
      (A.trivAt b).mfderiv_fiberInclusionMap_apply hx _ hesd]
  have hp : C ((s : ℝ), 1, θ) = ι (φ θ) := congrFun hCι θ
  rw [hds, hdθ, hp, ← TauCeti.mpullback_apply_pair, MapFiber.Atlas.restrictsTo_iff.1 hτ b x hx]


omit [IsManifold IF ∞ F] [CompleteSpace EF] [BoundarylessManifold IF F] in
/-- **The first variation of the vanishing area of the transported cylinder.** Let `τ` be a
two-form whose horizontal spaces form the smooth connection `D` of a proper smooth map, `Δ` a
smooth disc with centre `x`, `e` a trivialization with a smooth inverse whose base set contains
`x`, and `c` a smooth `1`-periodic map, with transported cylinder `C`. Every slice
`(t, θ) ↦ C (s, t, θ)` has `τ`-area zero, and so has the derivative of that area in `s`. For
`s ∈ [0, 1]`, by the first variation formula and since `C` does not move in `s` at `t = 0`, the
integral of `dτ (∂ₛC, ∂ₜC, ∂_θC)` over the square plus the integral over `θ ∈ [0, 1]` of
`τ (∂ₛC, ∂_θC)` at `t = 1` vanishes. -/
theorem integral_mpullback_mextDeriv_transportedCylinder_add_eq_zero {τ : SmoothTwoForm IM M}
    (hτD : SmoothTwoForm.horizontalDistribution IB proj τ = D) (hf : ContMDiff IM IB ∞ proj)
    (hfp : IsProperMap proj)
    (he_symm : ContMDiffOn (IB.prod IF) IM ∞ e.toOpenPartialHomeomorph.symm e.target)
    (hΔ : IsSmoothDisc IB γ Δ) (hx : x ∈ e.baseSet) (hc : ContMDiff 𝓘(ℝ, ℝ) IF ∞ c)
    (hcp : Periodic c 1) (s : unitInterval) :
    (∫ t in 0..1, ∫ θ in 0..1, mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c)
        (mextDeriv τ.val) ((s : ℝ), t, θ) ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]) +
      ∫ θ in 0..1, mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) τ.val
        ((s : ℝ), 1, θ) ![(1, 0, 0), (0, 0, 1)] = 0 := by
  set C := hD.transportedCylinder e Δ c
  -- The parameters `s` at which the cylinder starts in the base set of `e`, a neighbourhood of
  -- every `s ∈ [0, 1]`, on which `C` is smooth.
  set S := {r : ℝ | Δ (r, 0) ∈ e.baseSet}
  have hS : S ∈ 𝓝 (s : ℝ) :=
    (e.open_baseSet.preimage (hΔ.contMDiff.continuous.comp (by fun_prop))).mem_nhds
      ((congrArg (· ∈ e.baseSet) (hΔ.apply_seam s)).mpr hx)
  have hC : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) IM 2 C (S ×ˢ univ) :=
    ((hD.contMDiffOn_transportedCylinder hf hfp he_symm hΔ.contMDiff hc).of_le (by simp)).mono
      fun p hp ↦ hp.1
  -- The `τ`-area of every slice of `C` over `S` vanishes, since `τ (∂ₜC, ∂_θC) = 0`.
  have hzero : ∀ᶠ r in 𝓝 (s : ℝ), rectangleIntegral τ.val (fun z ↦ C (r, z)) (0, 0) (1, 1) = 0 := by
    filter_upwards [hS] with r hr
    rw [rectangleIntegral_def]
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans intervalIntegral.integral_zero
    refine (intervalIntegral.integral_congr fun θ _ ↦ ?_).trans intervalIntegral.integral_zero
    exact (mpullback_apply_pair _ _ _ _ _).trans <|
      hD.val_mfderiv_transportedCylinder_slice_eq_zero (n := ⊤) (c := c) hτD le_top
        (hf.of_le (by simp)) hfp (hΔ.contMDiff.of_le (by simp)) hr (t, θ)
  -- So its derivative in `s` vanishes; by the first variation formula, it is the left side
  -- plus the integral at `t = 0`.
  have key := (hasDerivAt_rectangleIntegral_slice_of_contMDiffOn (τ := τ.val)
    (τ.isSmoothForm.of_le (by simp)) hS hC
    (fun r _ t θ ↦ hD.transportedCylinder_add_one hcp r t θ)).unique
    ((hasDerivAt_const (s : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  -- At `t = 0` the cylinder does not move in `s`.
  have h₀ (θ : ℝ) :
      mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) IM C τ.val ((s : ℝ), 0, θ) ![(1, 0, 0), (0, 0, 1)] = 0 := by
    rw [mpullback_apply]
    exact (τ.val (C ((s : ℝ), 0, θ))).map_coord_zero 0
      (hD.mfderiv_transportedCylinder_zero_apply hΔ s.property θ)
  simpa only [h₀, sub_zero] using key
end HolonomyCylinder

end IsEhresmannConnection

end TauCeti

namespace TauCeti

namespace IsEhresmannConnection

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless]
  [T2Space M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless]
  [T2Space B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless]
  {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F] [T2Space F]
  {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}
  {hD : IsEhresmannConnection IM IB ∞ proj D} {A : MapFiber.Atlas F proj} {b x : B}
  {γ : Path x x} {Δ : ℝ × ℝ → B} {c : ℝ → F}

/-- **The variation of holonomy.** Let `τ` be a two-form on `M` that restricts to a closed form
`σ` on the fibres of a smooth atlas `A` of a proper map, and whose horizontal spaces form the
smooth connection `D`. Let `Δ` be a smooth disc with centre `x` in the base set of a chart
`e = A.trivAt b`, `Φ` its holonomy diffeotopy read in `e`, all of whose slices preserve `σ`, and
`X_s` the velocity of `Φ` at time `s`. For a smooth `1`-periodic loop `c` in `F` with transported
cylinder `C`, the line integral of `ι_{X_s} σ` along `c` from `0` to `1` is minus the integral of
`dτ (∂ₛC, ∂ₜC, ∂_θC)` over `(t, θ) ∈ [0, 1] × [0, 1]`. -/
theorem period_interior_velocity_holonomyDiffeotopy {σ : SmoothTwoForm IF F}
    {τ : SmoothTwoForm IM M} (hτD : SmoothTwoForm.horizontalDistribution IB proj τ = D)
    (hτ : A.RestrictsTo σ τ) (hσ : σ.IsClosed) (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM) (hΔ : IsSmoothDisc IB γ Δ)
    (hx : x ∈ (A.trivAt b).baseSet)
    (hΦ : ∀ s, (hD.holonomyDiffeotopy hA.contMDiff_proj hfp (hA.isContMDiff_trivAt b) hΔ
        hx).timeSlice s ∈ SmoothForm.diffeomorphStabilizer σ)
    (hc : ContMDiff 𝓘(ℝ, ℝ) IF ∞ c) (hcp : Periodic c 1) (s : unitInterval) :
    pathIntegral (σ.interiorₗ ((hD.holonomyDiffeotopy hA.contMDiff_proj hfp
        (hA.isContMDiff_trivAt b) hΔ hx).smoothVelocity s)).val
        c 0 1 =
      -∫ t in 0..1, ∫ θ in 0..1, mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) IM
        (hD.transportedCylinder (A.trivAt b) Δ c) (mextDeriv τ.val) ((s : ℝ), t, θ)
          ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] := by
  have key := integral_mpullback_mextDeriv_transportedCylinder_add_eq_zero (hD := hD) hτD
    hA.contMDiff_proj hfp (hA.contMDiffOn_trivAt_symm b) hΔ hx hc hcp s
  set Φ := hD.holonomyDiffeotopy hA.contMDiff_proj hfp (hA.isContMDiff_trivAt b) hΔ hx
  set C := hD.transportedCylinder (A.trivAt b) Δ c
  set α := σ.interiorₗ (Φ.smoothVelocity s)
  -- At `t = 1` the integrand is that of the line integral of `ι_{X_s} σ` along the moved loop.
  have h₁ (θ : ℝ) :
      mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) IM C τ.val ((s : ℝ), 1, θ) ![(1, 0, 0), (0, 0, 1)] =
        α.val (Φ (s, c θ)) fun _ ↦ Manifold.curveVelocity IF (fun θ ↦ Φ (s, c θ)) θ := by
    rw [SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply, Diffeotopy.coe_smoothVelocity]
    refine (mpullback_apply_pair _ _ _ _ _).trans <|
      (apply_mfderiv_transportedCylinder_one_of_restrictsTo (hD := hD) rfl hτ hA.contMDiff_proj
        hfp (hA.isContMDiff_trivAt b) hΔ hx hc s θ).trans ?_
    congr 1
    ext i
    fin_cases i <;> rfl
  -- The closed form `ι_{X_s} σ` has the same line integral along `c` and along the moved loop.
  have hα := (mem_closedForms IF α).1 (Φ.interiorₗ_smoothVelocity_mem_closedForms hσ hΦ s)
  rw [← Φ.pathIntegral_apply_eq (α.isSmoothForm.of_le (by simp)) hα (hc.of_le (by simp))
    (by simpa using hcp 0) s, pathIntegral_def]
  simp only [h₁] at key
  linear_combination key

end IsEhresmannConnection

end TauCeti

end
