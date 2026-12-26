/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LoopC1Dist
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
public import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.UnitaryLoopFrame.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.HalfCylinder
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.TrajectoryEnds

/-!
# Exponential decay at the ends of the cylinders of a thickened trajectory

Let `x` be a thickened Floer trajectory over a family `σ` of Floer data on the simplex, and `i`
one of its cylinders, with map `u = x.cylinderMap i`. Write `v₊ = (x.orbit i.succ).1` for the
vertex of the orbit at the positive end of the cylinder and `v₋ = (x.orbit i.castSucc).1` for that
at its negative end. The perturbation terms of the data vanish near both ends
(`SymplecticGeometry.Floer.ThickeningDatum.eventually_cylinderPerturbation_eq_zero_atTop`), so
that there the thickened operator is the Floer operator of the flow line
(`SymplecticGeometry.Floer.TrajectoryDomain.cylinderOperatorOfTerms_of_forall_eq_zero`), and the
structure and the Hamiltonian of the flow line are those of the vertex of the end. So near each
end `u` is a Floer half-cylinder for the data `(σ.vertexJ v, -σ.vertexH v)` of that vertex, which
converges to a nondegenerate orbit, and the exponential decay of
`Floer/ExponentialDecay/HalfCylinder.lean` applies to it.

## Main results

In the namespace `SymplecticGeometry.Floer.ThickenedTrajectory`:

* `eventually_floerOperator_cylinderMap_eq_zero_atTop` and `_atBot`: near each end, `u` solves
  Floer's equation for the data of the flow line.
* `eventually_isComplexLinearMap_perturbedMFDeriv_atTop` and `_atBot`: near each end, `u` solves
  Floer's equation for the data of the vertex of that end, as complex linearity of its perturbed
  derivative. These are the counterparts for thickened trajectories of
  `SymplecticGeometry.Floer.Trajectory.eventually_isComplexLinearMap_perturbedMFDeriv_atTop`
  (`Limit/TrajectoryEnds.lean`).
* `exists_pos_eventually_loopC1Dist_add_norm_fderiv_fderiv_sub_le_exp_atTop` and `_atBot`: for
  every `t₀`, in the extended chart
  `φ` at the point at time `t₀` of the orbit `γ` of the end, the `C¹` distance
  `loopC1Dist φ u γ s t` plus the norm of the difference of the second derivatives of `φ ∘ u` and
  of `(s, t) ↦ φ (γ t)` is at most `C e^{-κ |s|}` near the end, for `t` near `t₀`. In particular
  `∂ₛ (φ ∘ u)`, `∂ₛ∂ₛ (φ ∘ u)` and `∂ₜ∂ₛ (φ ∘ u)` decay exponentially, since those of the
  stationary cylinder vanish.
* `IsLoopChartAtTop` and `IsLoopChartAtBot`: chart data `ρ`, `ψ`, `κ`, `a`, `v` for `u` at the
  positive and at the negative end, as in the next item.
* `exists_loopChart_cylinderMap_atTop` and `_atBot`: at each end, a loop of unitary frames `ψ`
  along the orbit of the end and a periodic family `κ` of Darboux charts along it, with
  `d κ_t (0) = ψ t`, in which `u (s, t) = κ (t, v (s, t))` near the end for a map `v` that decays
  exponentially with its first and second derivatives, uniformly in `t`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for thickened moduli spaces of Floer
  trajectories.
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2, for the exponential decay;
  as in `Floer/ExponentialDecay/HalfCylinder.lean`, this citation was not checked, since no copy
  of the lectures that is legally free to read was found.
-/

public section

open Filter Function Set TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer.ThickenedTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
  {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A) (i : Fin (x.domain.length + 1))

/-! ### Floer's equation at the ends -/

/-- **Floer's equation near the positive end.** For `s` large, the map of the cylinder `i` solves
Floer's equation for the structure and the Hamiltonian of its flow line at every `(s, t)`: the
perturbation terms of the data vanish there. -/
theorem eventually_floerOperator_cylinderMap_eq_zero_atTop :
    ∀ᶠ s in atTop, ∀ t, ω.floerOperator
      (fun z y ↦ (σ.J ((x.flowLine i).curve z.1)).toEndomorphism y) (fun _ _ ↦ 0)
      (σ.flowLineHamiltonian (x.flowLine i)) (x.cylinderMap i) (s, t) = 0 := by
  filter_upwards [x.eventually_forall_cylinderPerturbation_eq_zero_atTop i] with s hs t
  have h0 := x.cylinderOperatorOfTerms_eq_zero i (s, t)
  rwa [TrajectoryDomain.cylinderOperatorOfTerms_of_forall_eq_zero _ _ _ _ _ _
    fun α ↦ hs α t _ _, ← PreTrajectory.cylinderMap_def] at h0

/-- **Floer's equation near the negative end.** For `s` small enough, the map of the cylinder `i`
solves Floer's equation for the structure and the Hamiltonian of its flow line at every `(s, t)`:
the perturbation terms of the data vanish there. -/
theorem eventually_floerOperator_cylinderMap_eq_zero_atBot :
    ∀ᶠ s in atBot, ∀ t, ω.floerOperator
      (fun z y ↦ (σ.J ((x.flowLine i).curve z.1)).toEndomorphism y) (fun _ _ ↦ 0)
      (σ.flowLineHamiltonian (x.flowLine i)) (x.cylinderMap i) (s, t) = 0 := by
  filter_upwards [x.eventually_forall_cylinderPerturbation_eq_zero_atBot i] with s hs t
  have h0 := x.cylinderOperatorOfTerms_eq_zero i (s, t)
  rwa [TrajectoryDomain.cylinderOperatorOfTerms_of_forall_eq_zero _ _ _ _ _ _
    fun α ↦ hs α t _ _, ← PreTrajectory.cylinderMap_def] at h0

/-- **Floer's equation for the data of the vertex near the positive end.** Near `s = ∞`, the map
of the cylinder `i` solves Floer's equation for the data `(σ.vertexJ v, -σ.vertexH v)` of the
vertex `v` of the orbit at its positive end, written as complex linearity of its perturbed
derivative. -/
theorem eventually_isComplexLinearMap_perturbedMFDeriv_atTop :
    ∀ᶠ s in atTop, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((σ.vertexJ (x.orbit i.succ).1).almostComplexStructureAt (x.cylinderMap i (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ (-σ.vertexH (x.orbit i.succ).1) w.2)
        (x.cylinderMap i) (s, t)).toLinearMap := by
  filter_upwards [x.eventually_floerOperator_cylinderMap_eq_zero_atTop i,
    x.eventually_J_curve_eq_atTop i, x.eventually_flowLineHamiltonian_eq_atTop i]
    with s h0 hJ hH t
  exact x.isComplexLinearMap_perturbedMFDeriv_of_isComplexLinearMap_of_eq i
    ((ω.floerOperator_toEndomorphism_eq_zero_iff (fun w ↦ σ.J ((x.flowLine i).curve w.1)) _ _
      (x.mdifferentiableAt_cylinderMap i (s, t))).1 (h0 t)) hJ (hH t)

/-- **Floer's equation for the data of the vertex near the negative end.** Near `s = -∞`, the
map of the cylinder `i` solves Floer's equation for the data `(σ.vertexJ v, -σ.vertexH v)` of the
vertex `v` of the orbit at its negative end, written as complex linearity of its perturbed
derivative. -/
theorem eventually_isComplexLinearMap_perturbedMFDeriv_atBot :
    ∀ᶠ s in atBot, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((σ.vertexJ (x.orbit i.castSucc).1).almostComplexStructureAt (x.cylinderMap i (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ (-σ.vertexH (x.orbit i.castSucc).1) w.2)
        (x.cylinderMap i) (s, t)).toLinearMap := by
  filter_upwards [x.eventually_floerOperator_cylinderMap_eq_zero_atBot i,
    x.eventually_J_curve_eq_atBot i, x.eventually_flowLineHamiltonian_eq_atBot i]
    with s h0 hJ hH t
  exact x.isComplexLinearMap_perturbedMFDeriv_of_isComplexLinearMap_of_eq i
    ((ω.floerOperator_toEndomorphism_eq_zero_iff (fun w ↦ σ.J ((x.flowLine i).curve w.1)) _ _
      (x.mdifferentiableAt_cylinderMap i (s, t))).1 (h0 t)) hJ (hH t)

/-! ### Exponential decay at the ends -/

/-- **Exponential `C²` convergence at the positive end of a cylinder of a thickened
trajectory.** Let `γ = (x.orbit i.succ).2` be the orbit at the positive end of the cylinder `i`.
For every `t₀` there are `ρ > 0`, `κ > 0` and `C` such that, with `φ` the extended chart at
`γ t₀`, for `s` large and `t ∈ [t₀ - ρ, t₀ + ρ]`, the point `x.cylinderMap i (s, t)` lies in the
source of `φ`, and the `C¹` distance `loopC1Dist φ (x.cylinderMap i) γ s t` plus the norm of the
difference of the second derivatives of `φ ∘ x.cylinderMap i` and `(s, t) ↦ φ (γ t)` at `(s, t)`
is at most `C e^{-κ s}`. -/
theorem exists_pos_eventually_loopC1Dist_add_norm_fderiv_fderiv_sub_le_exp_atTop (t₀ : ℝ) :
    ∃ ρ > 0, ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
      x.cylinderMap i (s, t) ∈ (extChartAt I ((x.orbit i.succ).2.val t₀)).source ∧
      loopC1Dist (extChartAt I ((x.orbit i.succ).2.val t₀)) (x.cylinderMap i)
          (x.orbit i.succ).2.val s t +
        ‖fderiv ℝ (fderiv ℝ (extChartAt I ((x.orbit i.succ).2.val t₀) ∘ x.cylinderMap i)) (s, t) -
          fderiv ℝ (fderiv ℝ (fun z : ℝ × ℝ ↦
            extChartAt I ((x.orbit i.succ).2.val t₀) ((x.orbit i.succ).2.val z.2))) (s, t)‖ ≤
        C * Real.exp (-(κ * s)) :=
  Floer.exists_pos_eventually_loopC1Dist_add_norm_fderiv_fderiv_sub_le_exp_atTop
    (H := -σ.vertexH (x.orbit i.succ).1) hω
    (σ.contMDiff_uncurry_vertexH _).neg (fun t ↦ congrArg Neg.neg (σ.periodic_vertexH _ t))
    (σ.compatible_vertexJ _)
    (x.contMDiff_cylinderMap i) (fun z ↦ x.cylinderMap_add_one i z.1 z.2)
    (x.eventually_isComplexLinearMap_perturbedMFDeriv_atTop i) (x.orbit i.succ).2
    (x.tendsto_cylinderMap_atTop_nhds i) (σ.isNondegenerateFixedPt_vertexH _ _) t₀

/-- **Exponential `C²` convergence at the negative end of a cylinder of a thickened
trajectory.** Let `γ = (x.orbit i.castSucc).2` be the orbit at the negative end of the cylinder
`i`. For every `t₀` there are `ρ > 0`, `κ > 0` and `C` such that, with `φ` the extended chart at
`γ t₀`, for `s` near `-∞` and `t ∈ [t₀ - ρ, t₀ + ρ]`, the point `x.cylinderMap i (s, t)` lies in
the source of `φ`, and the `C¹` distance `loopC1Dist φ (x.cylinderMap i) γ s t` plus the norm of
the difference of the second derivatives of `φ ∘ x.cylinderMap i` and `(s, t) ↦ φ (γ t)` at
`(s, t)` is at most `C e^{κ s}`. -/
theorem exists_pos_eventually_loopC1Dist_add_norm_fderiv_fderiv_sub_le_exp_atBot (t₀ : ℝ) :
    ∃ ρ > 0, ∃ κ > 0, ∃ C, ∀ᶠ s in atBot, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
      x.cylinderMap i (s, t) ∈ (extChartAt I ((x.orbit i.castSucc).2.val t₀)).source ∧
      loopC1Dist (extChartAt I ((x.orbit i.castSucc).2.val t₀)) (x.cylinderMap i)
          (x.orbit i.castSucc).2.val s t +
        ‖fderiv ℝ (fderiv ℝ (extChartAt I ((x.orbit i.castSucc).2.val t₀) ∘ x.cylinderMap i))
            (s, t) -
          fderiv ℝ (fderiv ℝ (fun z : ℝ × ℝ ↦
            extChartAt I ((x.orbit i.castSucc).2.val t₀) ((x.orbit i.castSucc).2.val z.2)))
            (s, t)‖ ≤
        C * Real.exp (κ * s) :=
  Floer.exists_pos_eventually_loopC1Dist_add_norm_fderiv_fderiv_sub_le_exp_atBot
    (H := -σ.vertexH (x.orbit i.castSucc).1) hω
    (σ.contMDiff_uncurry_vertexH _).neg (fun t ↦ congrArg Neg.neg (σ.periodic_vertexH _ t))
    (σ.compatible_vertexJ _)
    (x.contMDiff_cylinderMap i) (fun z ↦ x.cylinderMap_add_one i z.1 z.2)
    (x.eventually_isComplexLinearMap_perturbedMFDeriv_atBot i) (x.orbit i.castSucc).2
    (x.tendsto_cylinderMap_atBot_nhds i) (σ.isNondegenerateFixedPt_vertexH _ _) t₀

/-! ### The cylinder maps in periodic charts along the orbits of the ends -/

/-- **Chart data for the cylinder map at its positive end.** Let `v₊ = (x.orbit i.succ).1` be the
vertex at the positive end of the cylinder `i` and `γ` its orbit `(x.orbit i.succ).2`. The
predicate says that `ρ > 0`; that `ψ` is a loop of unitary frames along `γ` for `ω` and the
structure `σ.vertexJ v₊`; that `κ : ℝ × F → M` is smooth on `univ ×ˢ ball 0 ρ`, of period one in
`t`, with `κ (t, 0) = γ t` and `d κ_t (0) = ψ t`, and each `κ t` injective on the ball with open
image there and symplectic there from `Im ⟪·, ·⟫` to `ω`; that `v` is smooth on `Ioi a ×ˢ univ`
and of period one in `t`, with `‖v (s, t)‖ < ρ` and `x.cylinderMap i (s, t) = κ (t, v (s, t))`
for `s > a`; and that `‖v (s, t)‖ + ‖D v (s, t)‖ + ‖D² v (s, t)‖ ≤ C e^{-κ' s}` for all `s > a`
and all `t`, for some constants `κ' > 0` and `C`. -/
structure IsLoopChartAtTop (ρ : ℝ) (ψ : ℝ → F →L[ℝ] E) (κ : ℝ × F → M) (a : ℝ)
    (v : ℝ × ℝ → F) : Prop where
  /-- The radius of the ball of the charts is positive. -/
  pos : 0 < ρ
  /-- `ψ` is a loop of unitary frames along the orbit of the end. -/
  isUnitaryLoopFrame :
    IsUnitaryLoopFrame ω (σ.vertexJ (x.orbit i.succ).1) (x.orbit i.succ).2.val ψ
  /-- The chart family is smooth on `univ ×ˢ ball 0 ρ`. -/
  contMDiffOn : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I (⊤ : ℕ∞) κ (univ ×ˢ Metric.ball 0 ρ)
  /-- The chart family has period one in `t`. -/
  periodic : ∀ t y, κ (t + 1, y) = κ (t, y)
  /-- The chart at time `t` sends `0` to the point of the orbit at time `t`. -/
  apply_zero : ∀ t, κ (t, 0) = (x.orbit i.succ).2.val t
  /-- The derivative at `0` of the chart at time `t` is `ψ t`. -/
  mfderiv_zero : ∀ t, mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) 0 = ψ t
  /-- Each chart is injective on the ball. -/
  injOn : ∀ t, InjOn (fun y ↦ κ (t, y)) (Metric.ball 0 ρ)
  /-- Each chart has open image on the ball. -/
  isOpen_image : ∀ t, IsOpen ((fun y ↦ κ (t, y)) '' Metric.ball 0 ρ)
  /-- Each chart is symplectic on the ball, from `Im ⟪·, ·⟫` to `ω`. -/
  isSymplecticMapOn : ∀ t, (imInnerSymplecticForm F).constSmooth.IsSymplecticMapOn ω
    (fun y ↦ κ (t, y)) (Metric.ball 0 ρ)
  /-- The map `v` is smooth on `Ioi a ×ˢ univ`. -/
  contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) v (Ioi a ×ˢ univ)
  /-- The map `v` has period one in `t`. -/
  periodic_snd : ∀ s t, v (s, t + 1) = v (s, t)
  /-- For `s > a`, `v (s, t)` lies in the ball of radius `ρ`. -/
  norm_lt : ∀ s > a, ∀ t, ‖v (s, t)‖ < ρ
  /-- For `s > a`, the cylinder map at `(s, t)` is `κ (t, v (s, t))`. -/
  cylinderMap_eq : ∀ s > a, ∀ t, x.cylinderMap i (s, t) = κ (t, v (s, t))
  /-- The map `v` decays exponentially with its first and second derivatives. -/
  exists_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp : ∃ κ' > 0, ∃ C, ∀ s > a, ∀ t,
    ‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ + ‖fderiv ℝ (fderiv ℝ v) (s, t)‖ ≤
      C * Real.exp (-(κ' * s))

/-- **Chart data for the cylinder map at its negative end.** Let `v₋ = (x.orbit i.castSucc).1` be
the vertex at the negative end of the cylinder `i` and `γ` its orbit `(x.orbit i.castSucc).2`. The
predicate says that `ρ > 0`; that `ψ` is a loop of unitary frames along `γ` for `ω` and the
structure `σ.vertexJ v₋`; that `κ : ℝ × F → M` is smooth on `univ ×ˢ ball 0 ρ`, of period one in
`t`, with `κ (t, 0) = γ t` and `d κ_t (0) = ψ t`, and each `κ t` injective on the ball with open
image there and symplectic there from `Im ⟪·, ·⟫` to `ω`; that `v` is smooth on `Iio a ×ˢ univ`
and of period one in `t`, with `‖v (s, t)‖ < ρ` and `x.cylinderMap i (s, t) = κ (t, v (s, t))`
for `s < a`; and that `‖v (s, t)‖ + ‖D v (s, t)‖ + ‖D² v (s, t)‖ ≤ C e^{κ' s}` for all `s < a`
and all `t`, for some constants `κ' > 0` and `C`. -/
structure IsLoopChartAtBot (ρ : ℝ) (ψ : ℝ → F →L[ℝ] E) (κ : ℝ × F → M) (a : ℝ)
    (v : ℝ × ℝ → F) : Prop where
  /-- The radius of the ball of the charts is positive. -/
  pos : 0 < ρ
  /-- `ψ` is a loop of unitary frames along the orbit of the end. -/
  isUnitaryLoopFrame :
    IsUnitaryLoopFrame ω (σ.vertexJ (x.orbit i.castSucc).1) (x.orbit i.castSucc).2.val ψ
  /-- The chart family is smooth on `univ ×ˢ ball 0 ρ`. -/
  contMDiffOn : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I (⊤ : ℕ∞) κ (univ ×ˢ Metric.ball 0 ρ)
  /-- The chart family has period one in `t`. -/
  periodic : ∀ t y, κ (t + 1, y) = κ (t, y)
  /-- The chart at time `t` sends `0` to the point of the orbit at time `t`. -/
  apply_zero : ∀ t, κ (t, 0) = (x.orbit i.castSucc).2.val t
  /-- The derivative at `0` of the chart at time `t` is `ψ t`. -/
  mfderiv_zero : ∀ t, mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) 0 = ψ t
  /-- Each chart is injective on the ball. -/
  injOn : ∀ t, InjOn (fun y ↦ κ (t, y)) (Metric.ball 0 ρ)
  /-- Each chart has open image on the ball. -/
  isOpen_image : ∀ t, IsOpen ((fun y ↦ κ (t, y)) '' Metric.ball 0 ρ)
  /-- Each chart is symplectic on the ball, from `Im ⟪·, ·⟫` to `ω`. -/
  isSymplecticMapOn : ∀ t, (imInnerSymplecticForm F).constSmooth.IsSymplecticMapOn ω
    (fun y ↦ κ (t, y)) (Metric.ball 0 ρ)
  /-- The map `v` is smooth on `Iio a ×ˢ univ`. -/
  contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) v (Iio a ×ˢ univ)
  /-- The map `v` has period one in `t`. -/
  periodic_snd : ∀ s t, v (s, t + 1) = v (s, t)
  /-- For `s < a`, `v (s, t)` lies in the ball of radius `ρ`. -/
  norm_lt : ∀ s < a, ∀ t, ‖v (s, t)‖ < ρ
  /-- For `s < a`, the cylinder map at `(s, t)` is `κ (t, v (s, t))`. -/
  cylinderMap_eq : ∀ s < a, ∀ t, x.cylinderMap i (s, t) = κ (t, v (s, t))
  /-- The map `v` decays exponentially with its first and second derivatives. -/
  exists_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp : ∃ κ' > 0, ∃ C, ∀ s < a, ∀ t,
    ‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ + ‖fderiv ℝ (fderiv ℝ v) (s, t)‖ ≤
      C * Real.exp (κ' * s)

/-- **The cylinder map near its positive end, in a periodic family of Darboux charts.** Let `F`
be a finite-dimensional complex inner product space of the real dimension of `M`. Then there
are chart data `ρ`, `ψ`, `κ`, `a`, `v` for `x.cylinderMap i` at its positive end, in the sense of
`IsLoopChartAtTop`: a loop `ψ` of unitary frames along the orbit of the end, a periodic family
`κ` of Darboux charts along it with `d κ_t (0) = ψ t`, and `v` with
`x.cylinderMap i (s, t) = κ (t, v (s, t))` for `s > a`, which decays exponentially with its first
and second derivatives, uniformly in `t`. -/
theorem exists_loopChart_cylinderMap_atTop (hF : Module.finrank ℝ F = Module.finrank ℝ E) :
    ∃ ρ, ∃ ψ : ℝ → F →L[ℝ] E, ∃ κ a v, x.IsLoopChartAtTop i ρ ψ κ a v := by
  obtain ⟨ρ, hρ, ψ, hψ, κ, hκ, hκper, hκγ, hκψ, hκinj, hκopen, hκω, a, v, hv, hvper, hvu, hdec⟩ :=
    Floer.exists_periodic_isSymplecticMapOn_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atTop
      (H := -σ.vertexH (x.orbit i.succ).1) hω
      (σ.contMDiff_uncurry_vertexH _).neg (fun t ↦ congrArg Neg.neg (σ.periodic_vertexH _ t))
      (σ.compatible_vertexJ _)
      (x.contMDiff_cylinderMap i) (fun z ↦ x.cylinderMap_add_one i z.1 z.2)
      (x.eventually_isComplexLinearMap_perturbedMFDeriv_atTop i) (x.orbit i.succ).2
      (x.tendsto_cylinderMap_atTop_nhds i) (σ.isNondegenerateFixedPt_vertexH _ _) hF
  exact ⟨ρ, ψ, κ, a, v, hρ, hψ, hκ, hκper, hκγ, hκψ, hκinj, hκopen, hκω, hv, hvper,
    fun s hs t ↦ (hvu s hs t).1, fun s hs t ↦ (hvu s hs t).2, hdec⟩

/-- **The cylinder map near its negative end, in a periodic family of Darboux charts.** Let `F`
be a finite-dimensional complex inner product space of the real dimension of `M`. Then there
are chart data `ρ`, `ψ`, `κ`, `a`, `v` for `x.cylinderMap i` at its negative end, in the sense of
`IsLoopChartAtBot`: a loop `ψ` of unitary frames along the orbit of the end, a periodic family
`κ` of Darboux charts along it with `d κ_t (0) = ψ t`, and `v` with
`x.cylinderMap i (s, t) = κ (t, v (s, t))` for `s < a`, which decays exponentially with its first
and second derivatives, uniformly in `t`. -/
theorem exists_loopChart_cylinderMap_atBot (hF : Module.finrank ℝ F = Module.finrank ℝ E) :
    ∃ ρ, ∃ ψ : ℝ → F →L[ℝ] E, ∃ κ a v, x.IsLoopChartAtBot i ρ ψ κ a v := by
  obtain ⟨ρ, hρ, ψ, hψ, κ, hκ, hκper, hκγ, hκψ, hκinj, hκopen, hκω, a, v, hv, hvper, hvu, hdec⟩ :=
    Floer.exists_periodic_isSymplecticMapOn_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atBot
      (H := -σ.vertexH (x.orbit i.castSucc).1) hω
      (σ.contMDiff_uncurry_vertexH _).neg (fun t ↦ congrArg Neg.neg (σ.periodic_vertexH _ t))
      (σ.compatible_vertexJ _)
      (x.contMDiff_cylinderMap i) (fun z ↦ x.cylinderMap_add_one i z.1 z.2)
      (x.eventually_isComplexLinearMap_perturbedMFDeriv_atBot i) (x.orbit i.castSucc).2
      (x.tendsto_cylinderMap_atBot_nhds i) (σ.isNondegenerateFixedPt_vertexH _ _) hF
  exact ⟨ρ, ψ, κ, a, v, hρ, hψ, hκ, hκper, hκγ, hκψ, hκinj, hκopen, hκω, hv, hvper,
    fun s hs t ↦ (hvu s hs t).1, fun s hs t ↦ (hvu s hs t).2, hdec⟩

end SymplecticGeometry.Floer.ThickenedTrajectory

end
