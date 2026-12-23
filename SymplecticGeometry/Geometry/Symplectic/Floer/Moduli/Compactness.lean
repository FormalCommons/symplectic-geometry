/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.Energy

/-!
# Compactness of the spaces of Floer trajectories

This file is the place of the compactness theorem for the spaces of Floer trajectories of a family
`σ : JHSimplex ω n` of Floer data over the simplex `Δⁿ`, on a closed manifold `M` with a closed
two-form `ω`.

It holds the energy bound: every trajectory `x` of type `(σ, γx, γy, β)` has energy
`0 ≤ E(x) ≤ a q - a p + c(σ)`, where `a` is the action
`SymplecticGeometry.Floer.DiscCappedOrbit.action` of the capped orbits and `c(σ)` is the
variation `SymplecticGeometry.Floer.JHSimplex.variation` of the Hamiltonians of `σ` over the
simplex. It combines the nonnegativity of the energy,
`SymplecticGeometry.Floer.Trajectory.energy_nonneg`, with its upper bound
`SymplecticGeometry.Floer.Trajectory.energy_le_action_sub_action_add_variation`, which comes from
the energy identity of `Limit/Energy.lean`.

In the compactness theorems of the sources, a bound on the energy is the hypothesis on a sequence
of curves; for Floer trajectories this bound depends only on `p`, `q` and `σ`.

## Main results

* `SymplecticGeometry.Floer.Trajectory.energy_le`: the energy bound.

## References

* [F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki and E. Zehnder, *Compactness results in
  symplectic field theory*][BourgeoisEliashbergHoferWysockiZehnder2003], Theorems 10.1 and 10.2.
* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2019], §2.10 and
  Theorem 2.27.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup TauCeti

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
  (hσ : IsSmoothForm I 1 ω.val) (hdσ : mextDeriv ω.val = 0)
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  (harea : ∀ y a, area (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)

/-- **The energy bound.** On a closed manifold with a closed two-form `ω`, let `area` be a
homomorphism on `H₂(M; ℤ)` which is the integral of `ω` on spherical classes, and `a` the action
`DiscCappedOrbit.action` of the capped orbits that it defines. Then the energy of a trajectory `x`
of type `(σ, γx, γy, β)` satisfies `0 ≤ E(x) ≤ a q - a p + c(σ)`, with `c(σ) = σ.variation`.

Milestone: *Compactness of the space of Floer trajectories* (`P9E7N`, `C2S2Q@1`), its first
clause, the energy bound. -/
theorem energy_le :
    0 ≤ x.energy ∧ x.energy ≤
      DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH _) hσ hdσ harea q -
        DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH _) hσ hdσ harea p +
        σ.variation :=
  ⟨x.energy_nonneg, x.energy_le_action_sub_action_add_variation hσ hdσ harea⟩

end Trajectory

end SymplecticGeometry.Floer

end
