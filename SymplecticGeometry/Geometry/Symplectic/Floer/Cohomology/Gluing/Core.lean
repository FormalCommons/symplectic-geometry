/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.Core
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Domain

/-!
# The cores of the components of the moved domain

Let `x` be a thickened trajectory, `g : x.GluingParam` a gluing parameter and `ρ₀` a radius. The
moved domain `g.deformDomain` has the components of `x.domain`, with the special points moved to
the positions `y` of `g`. The core of a component `v` in the moved domain is
`g.deformDomain.core ρ₀ v`, the core `StableCurve.TreeCurve.core` of `v` in the tree of spheres
`g.deformDomain`: the points of `v` outside the open disc of radius `ρ₀` about each special point
of `v` at its moved position (`GluingParam.specialPoints_deformDomain`). Its general properties
are those of `StableCurve/Tree/Core.lean`, and on a cylinder those of
`Floer/Moduli/Trajectory/Core.lean`.

Following [Pardon2016], §C.4, the later steps of the gluing keep each old component at its own
scale, away from its special points; the cores are the parts of the components that they keep.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.core_deformDomain_zero`: at `g = 0`,
  the core of `v` in the moved domain is its core in `x.domain`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4.
-/

public section

open TauCeti

namespace SymplecticGeometry

namespace Floer

namespace ThickenedTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
  {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

namespace GluingParam

/-- **The core at the parameter `0`**: the core of a component `v` in the moved domain of the
parameter `0` is its core in `x.domain`, since that parameter moves no special point. -/
@[simp]
theorem core_deformDomain_zero (ρ₀ : ℝ) (v : x.domain.V) :
    (0 : x.GluingParam).deformDomain.core ρ₀ v = x.domain.core ρ₀ v := by
  ext z
  refine StableCurve.TreeCurve.mem_core_iff.trans ?_
  rw [specialPoints_deformDomain_zero, StableCurve.TreeCurve.mem_core_iff]

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
