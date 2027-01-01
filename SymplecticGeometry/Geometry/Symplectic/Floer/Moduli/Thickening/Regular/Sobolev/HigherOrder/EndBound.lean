/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.EndDecay
import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.UnitaryLoopFrame.Exists

/-!
# The loop-chart reading at the ends of a cylinder, with every derivative bounded

Let `x` be a thickened Floer trajectory and `i` one of its cylinders, with map
`u = x.cylinderMap i`. Near each end, `Sobolev/EndDecay.lean` reads `u` in a periodic family `κ`
of Darboux charts along the orbit of that end, as `u (s, t) = κ (t, v (s, t))`, with `v` decaying
exponentially with its first and second derivatives
(`SymplecticGeometry.Floer.ThickenedTrajectory.exists_loopChart_cylinderMap_atTop`). This file
gives such chart data in which, moreover, every derivative of `v` is bounded on the half-cylinder
where `v` is defined.

## Main results

In the namespace `SymplecticGeometry.Floer.ThickenedTrajectory`:

* `exists_loopChart_cylinderMap_bounded_atTop`: chart data for `u` at its positive end, in the
  sense of `SymplecticGeometry.Floer.IsLoopChartAtTop`, with `‖D^m v (s, t)‖ ≤ C_m` for all `m`,
  all `s > a` and all `t`.
* `exists_loopChart_cylinderMap_bounded_atBot`: the same at the negative end, for `s < a`, in
  the sense of `SymplecticGeometry.Floer.IsLoopChartAtBot`.

## The argument

In the charts, `v` solves Floer's equation in `F` for the structure
`SymplecticGeometry.Floer.loopChartAlmostComplexStructure` and the Hamiltonian field of the
Hamiltonian of the end read in the charts, cut off away from `0`; these data are smooth near
the closed ball where `v` lies. So the bounds on every derivative of a solution of Floer's equation
in a vector space, `SymplecticGeometry.Floer.exists_norm_iteratedFDeriv_le_of_floer_atTop`
(`Floer/ExponentialDecay/HigherOrder.lean`), apply to `v` beyond the point where its first
derivative is bounded. They are recorded with the chart data by
`Floer.exists_isLoopChartAtTop_and_forall_norm_iteratedFDeriv_le_of_isDarbouxLoopChart`
(`Floer/ExponentialDecay/HalfCylinder.lean`), and its version at `-∞`; this file applies them to
the ends of the cylinders of `x`, with the charts of
`SymplecticGeometry.exists_isUnitaryLoopFrame_isDarbouxLoopChart`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for thickened moduli spaces of Floer
  trajectories.
* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Theorem 4.1.1 and Appendix B.4][McDuffSalamon2012], for elliptic bootstrapping.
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

/-- **The cylinder map near its positive end, in Darboux charts, with every derivative
bounded.** Let `F` be a finite-dimensional complex inner product space of the real dimension of
`M`. Then there are chart data `ρ`, `ψ`, `κ`, `a`, `v` for `x.cylinderMap i` at its positive end,
for the structure `σ.vertexJ v₊` and the orbit of the end, in the sense of
`SymplecticGeometry.Floer.IsLoopChartAtTop`, such that for every `m` the `m`-th derivative of `v`
is bounded on `s > a`, uniformly in `t`. -/
theorem exists_loopChart_cylinderMap_bounded_atTop
    (hF : Module.finrank ℝ F = Module.finrank ℝ E) :
    ∃ ρ, ∃ ψ : ℝ → F →L[ℝ] E, ∃ κ a v, IsLoopChartAtTop ω (σ.vertexJ (x.orbit i.succ).1)
      (x.orbit i.succ).2.val (x.cylinderMap i) ρ ψ κ a v ∧
      ∀ m : ℕ, ∃ C, ∀ s > a, ∀ t, ‖iteratedFDeriv ℝ m v (s, t)‖ ≤ C := by
  obtain ⟨ψ, ρ, κ, hψ, hκ⟩ := SymplecticGeometry.exists_isUnitaryLoopFrame_isDarbouxLoopChart
    (G := -σ.vertexH (x.orbit i.succ).1) hω
    (σ.contMDiff_uncurry_vertexH _).neg (fun t ↦ congrArg Neg.neg (σ.periodic_vertexH _ t))
    (σ.compatible_vertexJ _) (x.orbit i.succ).2 hF
  obtain ⟨a, v, h⟩ :=
    Floer.exists_isLoopChartAtTop_and_forall_norm_iteratedFDeriv_le_of_isDarbouxLoopChart
      (H := -σ.vertexH (x.orbit i.succ).1) hω
      (σ.contMDiff_uncurry_vertexH _).neg (fun t ↦ congrArg Neg.neg (σ.periodic_vertexH _ t))
      (σ.compatible_vertexJ _).tames
      (x.contMDiff_cylinder i) (fun z ↦ x.cylinderMap_add_one i z.1 z.2)
      (x.eventually_isComplexLinearMap_perturbedMFDeriv_atTop i) (x.orbit i.succ).2
      (x.tendsto_cylinderMap_atTop_nhds i) (σ.isNondegenerateFixedPt_vertexH _ _) hψ hκ
  exact ⟨ρ, ψ, κ, a, v, h⟩

/-- **The cylinder map near its negative end, in Darboux charts, with every derivative
bounded.** Let `F` be a finite-dimensional complex inner product space of the real dimension of
`M`. Then there are chart data `ρ`, `ψ`, `κ`, `a`, `v` for `x.cylinderMap i` at its negative end,
for the structure `σ.vertexJ v₋` and the orbit of the end, in the sense of
`SymplecticGeometry.Floer.IsLoopChartAtBot`, such that for every `m` the `m`-th derivative of `v`
is bounded on `s < a`, uniformly in `t`. -/
theorem exists_loopChart_cylinderMap_bounded_atBot
    (hF : Module.finrank ℝ F = Module.finrank ℝ E) :
    ∃ ρ, ∃ ψ : ℝ → F →L[ℝ] E, ∃ κ a v, IsLoopChartAtBot ω (σ.vertexJ (x.orbit i.castSucc).1)
      (x.orbit i.castSucc).2.val (x.cylinderMap i) ρ ψ κ a v ∧
      ∀ m : ℕ, ∃ C, ∀ s < a, ∀ t, ‖iteratedFDeriv ℝ m v (s, t)‖ ≤ C := by
  obtain ⟨ψ, ρ, κ, hψ, hκ⟩ := SymplecticGeometry.exists_isUnitaryLoopFrame_isDarbouxLoopChart
    (G := -σ.vertexH (x.orbit i.castSucc).1) hω
    (σ.contMDiff_uncurry_vertexH _).neg (fun t ↦ congrArg Neg.neg (σ.periodic_vertexH _ t))
    (σ.compatible_vertexJ _) (x.orbit i.castSucc).2 hF
  obtain ⟨a, v, h⟩ :=
    Floer.exists_isLoopChartAtBot_and_forall_norm_iteratedFDeriv_le_of_isDarbouxLoopChart
      (H := -σ.vertexH (x.orbit i.castSucc).1) hω
      (σ.contMDiff_uncurry_vertexH _).neg (fun t ↦ congrArg Neg.neg (σ.periodic_vertexH _ t))
      (σ.compatible_vertexJ _).tames
      (x.contMDiff_cylinder i) (fun z ↦ x.cylinderMap_add_one i z.1 z.2)
      (x.eventually_isComplexLinearMap_perturbedMFDeriv_atBot i) (x.orbit i.castSucc).2
      (x.tendsto_cylinderMap_atBot_nhds i) (σ.isNondegenerateFixedPt_vertexH _ _) hψ hκ
  exact ⟨ρ, ψ, κ, a, v, h⟩

end SymplecticGeometry.Floer.ThickenedTrajectory

end
