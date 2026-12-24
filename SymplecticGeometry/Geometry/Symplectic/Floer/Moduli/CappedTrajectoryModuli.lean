/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.FloerTrajectory
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.LoopCappedOrbit
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Trans

/-!
# Moduli spaces of Floer trajectories with capped ends

For reference loops `R`, a class `c` of loops and periodic solutions `p = (x, x̄)` and
`q = (y, ȳ)` of class `c`, capped from the reference loop `R.point c`
(`SymplecticGeometry.Floer.LoopCappedOrbit`), the moduli space with capped ends `(σ, p, q)` is the
space `SymplecticGeometry.Floer.trajectoryModuli σ x y β` of the class of cylinders `β` with
`ȳ.trans β = x̄`. It is kept apart from `FloerTrajectory.lean`, so that the files built on the
spaces of type `(σ, x, y, β)` do not import the cappings.

## Main definitions

* `SymplecticGeometry.Floer.cappedTrajectoryModuli`: the moduli space with capped ends
  `(σ, p, q)`, an abbreviation for `trajectoryModuli σ x y (ȳ.symm.trans x̄)`.

## Main results

* `SymplecticGeometry.Floer.cappedTrajectoryModuli_eq`: the space is `trajectoryModuli σ x y β`
  for every `β` with `ȳ.trans β = x̄`.
* `SymplecticGeometry.Floer.cappedTrajectoryModuli_vadd`: a torus class of `c`, acting on both
  ends, does not change the space.
* `SymplecticGeometry.Floer.cappedTrajectoryModuli_changeReference`: a change of reference loops,
  applied to both ends, does not change the space.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
-/

public noncomputable section

open TauCeti

namespace SymplecticGeometry.Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

/-- **The moduli space of Floer trajectories with capped ends** `(σ, p, q)`, for reference loops
`R`, a class `c` of loops and solutions `p = (x, x̄)` at the vertex `0` and `q = (y, ȳ)` at the
vertex `n` of `σ`, both of the class `c` and capped from its reference loop `R.point c`: the
moduli space `trajectoryModuli σ x y β` of the one class of cylinders `β` from the loop of `y` to
that of `x` with `ȳ.trans β = x̄`, namely `β = ȳ.symm.trans x̄`
(`SymplecticGeometry.Floer.cappedTrajectoryModuli_eq`).

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`), the moduli
spaces of type `(σ, p, q)`, as sets without their Gromov topology. -/
abbrev cappedTrajectoryModuli (σ : JHSimplex ω n) (p : LoopCappedOrbit R (σ.vertexH 0) c)
    (q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c) : Type 1 :=
  trajectoryModuli σ p.solution q.solution (q.snd.symm.trans p.snd)

/-- The moduli space with capped ends `(σ, p, q)` is the moduli space of type `(σ, x, y, β)` for
every class `β` of cylinders from the loop of `y` to that of `x` with `ȳ.trans β = x̄`, where
`p = (x, x̄)` and `q = (y, ȳ)`. -/
theorem cappedTrajectoryModuli_eq (σ : JHSimplex ω n) (p : LoopCappedOrbit R (σ.vertexH 0) c)
    (q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c)
    {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
    (hβ : q.snd.trans β = p.snd) :
    cappedTrajectoryModuli σ p q = trajectoryModuli σ p.solution q.solution β := by
  rw [cappedTrajectoryModuli, ← hβ, CylinderClass.symm_trans_trans]

/-- **The moduli space with capped ends is invariant under the torus classes**: a torus class `h`
of `c`, acting on both ends, does not change it. -/
theorem cappedTrajectoryModuli_vadd (σ : JHSimplex ω n) (h : torusClasses c)
    (p : LoopCappedOrbit R (σ.vertexH 0) c) (q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c) :
    cappedTrajectoryModuli σ (h +ᵥ p) (h +ᵥ q) = cappedTrajectoryModuli σ p q := by
  rw [cappedTrajectoryModuli, LoopCappedOrbit.vadd_snd, LoopCappedOrbit.vadd_snd,
    CylinderClass.vadd_symm_trans_vadd]

/-- **The moduli space with capped ends does not depend on the reference loops**: the change of
reference loops `LoopCappedOrbit.changeReference δ` from `R` to `R'`, applied to both ends, does
not change it. -/
theorem cappedTrajectoryModuli_changeReference {R' : ReferenceLoops I ω} (σ : JHSimplex ω n)
    (δ : CylinderClass (R'.point c) (R.point c)) (p : LoopCappedOrbit R (σ.vertexH 0) c)
    (q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c) :
    cappedTrajectoryModuli σ (LoopCappedOrbit.changeReference δ p)
      (LoopCappedOrbit.changeReference δ q) = cappedTrajectoryModuli σ p q := by
  rw [cappedTrajectoryModuli, LoopCappedOrbit.changeReference_apply,
    LoopCappedOrbit.changeReference_apply, CylinderClass.trans_symm_trans_trans]

end SymplecticGeometry.Floer

end
