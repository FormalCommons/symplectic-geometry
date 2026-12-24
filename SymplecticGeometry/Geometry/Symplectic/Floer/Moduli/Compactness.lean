/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.Energy
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.LoopCappedOrbit

/-!
# Compactness of the spaces of Floer trajectories

This file is the place of the compactness theorem for the spaces of Floer trajectories of a family
`σ : JHSimplex ω n` of Floer data over the simplex `Δⁿ`, on a closed manifold `M` with a closed
two-form `ω`.

It holds the energy bound: every trajectory `x` of type `(σ, γx, γy, β)` has energy
`0 ≤ E(x) ≤ a(β) + ∫₀¹ H_n(γy) - ∫₀¹ H_0(γx) + c(σ)`, where `a(β)` is the area
`SymplecticGeometry.CylinderClass.area` of the class of cylinders `β` and `c(σ)` is the
variation `SymplecticGeometry.Floer.JHSimplex.variation` of the Hamiltonians of `σ` over the
simplex. It combines the nonnegativity of the energy,
`SymplecticGeometry.Floer.Trajectory.energy_nonneg`, with its upper bound
`SymplecticGeometry.Floer.Trajectory.energy_le_area_add_integral_sub_integral_add_variation`,
which comes from the energy identity of `Limit/Energy.lean`.

For capped solutions `p = (γx, x̄)` and `q = (γy, ȳ)` of one class of loops
(`SymplecticGeometry.Floer.LoopCappedOrbit`) whose cappings satisfy `ȳ + β = x̄`, the first three
terms of the bound are `a(q) - a(p)`, the difference of the actions
`SymplecticGeometry.Floer.LoopCappedOrbit.action`, since the area of glued classes is the sum of
their areas (`SymplecticGeometry.CylinderClass.area_trans`).

In the compactness theorems of the sources, a bound on the energy is the hypothesis on a sequence
of curves; for Floer trajectories this bound depends only on `σ`, `γx`, `γy` and `β`.

## Main results

* `SymplecticGeometry.Floer.Trajectory.energy_le`: the energy bound.
* `SymplecticGeometry.Floer.Trajectory.energy_le_action_sub_action_add_variation`: the energy
  bound `0 ≤ E(x) ≤ a(q) - a(p) + c(σ)` for capped solutions `p` and `q`.

## References

* [F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki and E. Zehnder, *Compactness results in
  symplectic field theory*][BourgeoisEliashbergHoferWysockiZehnder2003], Theorems 10.1 and 10.2.
* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2019], §2.10 and
  Theorem 2.27.
-/

public noncomputable section

open TauCeti

namespace SymplecticGeometry.Floer

namespace Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [CompactSpace M] [T2Space M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  (x : Trajectory σ γx γy β)
  (hωc : ω ∈ closedForms I M 2)

/-- **The energy bound.** On a closed manifold with a closed two-form `ω`, the energy of a
trajectory `x` of type `(σ, γx, γy, β)` satisfies

`0 ≤ E(x) ≤ a(β) + ∫₀¹ H_n(γy(t)) dt - ∫₀¹ H_0(γx(t)) dt + c(σ)`,

with `a(β)` the area `CylinderClass.area` of `β` for `ω` and `c(σ) = σ.variation`. For capped
solutions `p = (γx, x̄)` and `q = (γy, ȳ)` with `ȳ + β = x̄`, the first three terms of the bound are
the difference of the actions of `q` and `p` (`energy_le_action_sub_action_add_variation`).

Milestone: *Compactness of the space of Floer trajectories* (`P9E7N`, `C2S2Q@1`), its first
clause, the energy bound. -/
theorem energy_le :
    0 ≤ x.energy ∧ x.energy ≤
      CylinderClass.area ⟨ω, hωc⟩ β + (∫ t in (0 : ℝ)..1, σ.vertexH (Fin.last n) t (γy.val t)) -
        (∫ t in (0 : ℝ)..1, σ.vertexH 0 t (γx.val t)) + σ.variation :=
  ⟨x.energy_nonneg, x.energy_le_area_add_integral_sub_integral_add_variation hωc⟩

omit x in
include hωc in
/-- **The energy bound through the actions.** On a closed manifold with a closed two-form `ω`,
let `R` be reference loops, `p = (γx, x̄)` a capped solution of `H_0` and `q = (γy, ȳ)` one of
`H_n`, in the same class `c` of loops (`LoopCappedOrbit`), and `β` a class of cylinders from the
loop of `γy` to that of `γx` with `ȳ + β = x̄`. Then every trajectory `x` of type
`(σ, γx, γy, β)` satisfies

`0 ≤ E(x) ≤ a(q) - a(p) + c(σ)`,

with `a` the action `LoopCappedOrbit.action` and `c(σ) = σ.variation`.

Milestone: *Compactness of the space of Floer trajectories* (`P9E7N`, `C2S2Q@1`), its first
clause, the energy bound, for the capped solutions of `LoopCappedOrbit`. -/
theorem energy_le_action_sub_action_add_variation (R : ReferenceLoops I ω)
    {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)} (p : LoopCappedOrbit R (σ.vertexH 0) c)
    (q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c)
    {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
    (hβ : q.snd.trans β = p.snd) (x : Trajectory σ p.solution q.solution β) :
    0 ≤ x.energy ∧ x.energy ≤
      LoopCappedOrbit.action (by simpa only [Pi.neg_apply] using
          σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n)) q -
        LoopCappedOrbit.action (by simpa only [Pi.neg_apply] using
          σ.contMDiff_hamiltonianVectorField_neg_vertexH 0) p + σ.variation := by
  refine ⟨x.energy_nonneg, ?_⟩
  have hp := (x.contMDiff_loop_coe (Fin.last _))
  have hq := (x.contMDiff_loop_coe 0)
  rw [PreTrajectory.loop_last] at hp
  rw [PreTrajectory.loop_zero] at hq
  rw [LoopCappedOrbit.action_eq_sub_area _ hωc, LoopCappedOrbit.action_eq_sub_area _ hωc, ← hβ,
    CylinderClass.area_trans ⟨ω, hωc⟩ (R.contMDiff_point_coe c) hq hp]
  linarith [x.energy_le_area_add_integral_sub_integral_add_variation hωc]

end Trajectory

end SymplecticGeometry.Floer

end
