/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.FirstOrder
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.SimplexCoordDeriv
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SimplexCoordDeriv

/-!
# The extra marks of a thickened Floer trajectory and their velocity

The finite terms of the derivative of the thickened operator, on the spheres
(`Sobolev/SphereFiniteTerm.lean`) and on the cylinders (`Sobolev/CylinderMarkDeriv.lean`,
`Sobolev/Comparison.lean`), depend on a variation only through its values at the extra marks of
the data and through the velocity of the starting points of the flow lines. This file gathers the
extra marks into one finite set and writes the velocity of the marks of a datum as a linear map of
those values. It is the Floer counterpart of `StableMap.ThickenedMap.extraMarks` and
`StableMap.ThickenedMap.markVelocity`, whose definitions it follows.

## Main definitions and results

* `Floer.ThickenedTrajectory.extraMarks x`: the finite set of the extra marks
  `x.extraMarkPoint α k` of all the data, as points of the punctured domain.
* `Floer.ThickenedTrajectory.FiniteDirections x`: the finite-dimensional space of vectors at the
  extra marks, directions of the starting points and vectors of the obstruction spaces, on which
  the terms of finite rank act.
* `Floer.ThickenedTrajectory.markVelocity x α`: the linear map that sends tangent vectors `vs` of
  `M` at the values of `x.u` at the extra marks, read in `E`, and directions `ċ` of the starting
  points of the flow lines to the tuple whose `k`-th entry is `x.markDirectionL α k` of the vector
  at the `k`-th extra mark and of `x.domain.simplexCoordDeriv (fun i ↦ x.flowLine i 0)` of `ċ` at
  that mark.
* `Floer.ThickenedTrajectory.Variation.markVelocity_eq`: along a variation `v`, the velocity of
  the extra marks `Variation.markVelocity v α`, which `Variation.hasMFDerivAt_markDirection`
  shows is the velocity of their motion, is `markVelocity x α` of the variation of `v.u` at the
  extra marks and of `deriv v.χ 0`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup Set Bundle TauCeti TauCeti.NodalGluing
open scoped Manifold Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

variable [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A)

open Classical in
/-- **The extra marks** of a thickened trajectory `x`: the finite set of the points
`x.extraMarkPoint α k` of the punctured domain, over all data `α` and all indices `k`. -/
def extraMarks : Finset x.domain.punctured :=
  Finset.univ.biUnion fun α : A ↦ Finset.univ.image fun k ↦ x.extraMarkPoint α k

/-- A point lies in the extra marks of `x` exactly when it is the `k`-th extra mark of some datum
`α`. -/
@[simp]
theorem mem_extraMarks_iff (z : x.domain.punctured) :
    z ∈ x.extraMarks ↔ ∃ (α : A) (k : Fin α.val.2.r), x.extraMarkPoint α k = z := by
  classical
  simp [extraMarks]

/-- The `k`-th extra mark of a datum lies in the extra marks of `x`. -/
theorem extraMarkPoint_mem_extraMarks (α : A) (k : Fin α.val.2.r) :
    x.extraMarkPoint α k ∈ x.extraMarks :=
  (x.mem_extraMarks_iff _).2 ⟨α, k, rfl⟩

/-- **The directions of the marks** of a thickened trajectory `x`: pairs `(vs, ċ)` of tangent
vectors `vs` of `M` at the values of `x.u` at the extra marks, read in `E`, and directions `ċ` of
the starting points of the flow lines. It is the domain of `ThickenedTrajectory.markVelocity`, and
the first factor of `ThickenedTrajectory.FiniteDirections`. -/
abbrev MarkDirections :=
  (x.extraMarks → E) × (Fin (x.domain.length + 1) → Fin n → ℝ)

/-- **The finite-dimensional directions** of a thickened trajectory `x`: triples `((vs, ċ), ė)` of
tangent vectors `vs` of `M` at the values of `x.u` at the extra marks, read in `E`, directions `ċ`
of the starting points of the flow lines, and vectors `ė α` of the obstruction spaces of the data.
It is the domain of the terms of finite rank of the linearization, such as
`ThickenedTrajectory.cylinderFiniteTerm`. As a product of finite-dimensional normed spaces, it is
one too. -/
abbrev FiniteDirections :=
  x.MarkDirections × (∀ α : A, α.val.2.E)

/-- **The velocity of the auxiliary marks of a datum**, from tangent vectors `vs` of `M` at the
values of `x.u` at the extra marks and directions `ċ` of the starting points of the flow lines:
the tuple whose `k`-th entry is `ThickenedTrajectory.markDirectionL α k` applied to the vector of
`vs` at the `k`-th extra mark and to the derivative of the simplex coordinate in the starting
points (`TrajectoryDomain.simplexCoordDeriv`), at that mark, applied to `ċ`. Applied to the
variation of `v.u` at the extra marks and to `deriv v.χ 0`, for a variation `v`, it gives
`Variation.markVelocity v α`, the velocity of the extra marks along `v`
(`Variation.markVelocity_eq`). The vectors `vs` are read in `E`, which is each tangent space of
`M` by definition, so that the maps built from this one have an operator norm. -/
def markVelocity (α : A) :
    x.MarkDirections →ₗ[ℝ] Fin α.val.2.r → ℂ :=
  LinearMap.pi fun k ↦ (x.markDirectionL α k).toLinearMap ∘ₗ
    ((LinearMap.proj (R := ℝ) (φ := fun _ : x.extraMarks ↦ E)
        ⟨_, x.extraMarkPoint_mem_extraMarks α k⟩ ∘ₗ LinearMap.fst ℝ _ _).prod
      ((x.domain.simplexCoordDeriv (fun i ↦ x.flowLine i 0) (x.extraMarkPoint α k)).toLinearMap ∘ₗ
        LinearMap.snd ℝ _ _))

@[simp]
theorem markVelocity_apply (α : A)
    (vs : x.extraMarks → E) (ċ : Fin (x.domain.length + 1) → Fin n → ℝ) (k : Fin α.val.2.r) :
    x.markVelocity α (vs, ċ) k = x.markDirectionL α k
      (vs ⟨_, x.extraMarkPoint_mem_extraMarks α k⟩,
        x.domain.simplexCoordDeriv (fun i ↦ x.flowLine i 0) (x.extraMarkPoint α k) ċ) :=
  (rfl)

variable {x} in
/-- **The velocity of the marks along a variation.** Along a variation `v` of `x`, the velocity of
the extra marks of a datum `α` (`Variation.markVelocity v α`, the velocity at `0` of their motion
by `Variation.hasMFDerivAt_markDirection`) is the linear map `markVelocity x α` applied to the
variation of `v.u` at the extra marks and to `deriv v.χ 0`. -/
theorem Variation.markVelocity_eq (v : x.Variation) (α : A) :
    v.markVelocity α = x.markVelocity α (fun z ↦ v.mapVariation z, deriv v.χ 0) := by
  funext k
  rw [v.markVelocity_apply, (v.hasDerivAt_displacement_simplexCoordDeriv _).deriv]
  exact (x.markVelocity_apply α (fun z ↦ v.mapVariation z) (deriv v.χ 0) k).symm

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
