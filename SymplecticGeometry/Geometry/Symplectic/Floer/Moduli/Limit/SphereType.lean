/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereCount
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Parent
import SymplecticGeometry.Data.Fintype.Pigeonhole

/-!
# A fixed combinatorial type of the sphere components, along a subsequence

Let `x ν` be stable Floer trajectories of type `(σ, γx, γy, β)` and energy at most `E₀`, on a
compact manifold with a closed `ω`. The components of their domains that are not cylinders form a
forest, given by the parent map `SymplecticGeometry.Floer.TrajectoryDomain.parent` (the
neighbour in the dual tree towards the attached cylinder, `none` for a component joined to a
cylinder directly). Along a subsequence, these forests are all isomorphic to one forest on
`Fin k`.

Their numbers of vertices are bounded
(`SymplecticGeometry.Floer.Trajectory.exists_natCard_notMem_range_cylinders_le`), so finitely many
isomorphism types occur, and one of them along a subsequence
(`Finite.exists_strictMono_forall_map_eq_optionMap`).

The levels of the chain on which the roots are placed are not fixed here: they come with further
subsequences.

## Main results

* `SymplecticGeometry.Floer.Trajectory.exists_strictMono_forall_parent_eq_optionMap`: along a
  subsequence, the sphere components of stable trajectories of bounded energy have a fixed
  combinatorial type, a map `p : Fin k → Option (Fin k)` that the equivalences with the sphere
  components carry to their parent maps.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, for the combinatorial types of stable maps along a subsequence in Gromov compactness.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
-/

public section

open Set TauCeti

namespace SymplecticGeometry.Floer

namespace Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n} {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

/-- **A fixed combinatorial type of the sphere components, along a subsequence.** Let `ω` be a
closed two-form on a compact boundaryless Hausdorff manifold, and `x ν` stable trajectories of
type `(σ, γx, γy, β)` with energy at most `E₀`. Then there are a strictly monotone
`φ : ℕ → ℕ`, a number `k`, a map `p : Fin k → Option (Fin k)` and, for every `ν`, an equivalence
`e ν` between `Fin k` and the components of the domain of `x (φ ν)` that are not cylinders, which
carries `p` to the parent map of that domain (`TrajectoryDomain.parent`). -/
theorem exists_strictMono_forall_parent_eq_optionMap [I.Boundaryless] [CompactSpace M]
    [T2Space M] (hω : ω.IsClosed) {E₀ : ℝ} (x : ℕ → Trajectory σ γx γy β)
    (hx : ∀ ν, (x ν).IsStable) (hE : ∀ ν, (x ν).energy ≤ E₀) :
    ∃ (φ : ℕ → ℕ) (k : ℕ) (p : Fin k → Option (Fin k))
      (e : ∀ ν, Fin k ≃ {v // v ∉ range (x (φ ν)).domain.cylinders}),
      StrictMono φ ∧ ∀ ν a, (x (φ ν)).domain.parent (e ν a) = (p a).map (e ν) := by
  obtain ⟨N, hN⟩ := exists_natCard_notMem_range_cylinders_le hω σ E₀
  obtain ⟨φ, k, p, e, hφ, -, he⟩ := Finite.exists_strictMono_forall_map_eq_optionMap
    (fun ν ↦ hN (x ν) (hx ν) (hE ν)) fun ν ↦ (x ν).domain.parent
  exact ⟨φ, k, p, e, hφ, he⟩

end Trajectory

end SymplecticGeometry.Floer

end
