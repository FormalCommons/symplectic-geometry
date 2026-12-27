/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.LoopCappedOrbit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Fredholm
import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Linear.Cylinder
import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Linear.Grading
import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Linear.Node
import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Linear.Sphere

/-!
# The index theorem for thickened Floer trajectories

Let `x` be a thickened Floer trajectory from the capped solution `q` at `s = -∞` to `p` at
`s = +∞`, and `x.sobolevL w Φ hf 𝒜 κ r` the weighted realization of its linearized operator on
`W^{1,r}`, `2 < r < ∞`, for an admissible weight `κ`. This file computes its index:

`index = gr q - gr p + dim x.flowLineDirections + ∑ α, dim E_α`.

## Main results

* `ThickenedTrajectory.index_sobolevL`: the index formula above.

## Proof

The index adds up over the pieces of the operator
(`ThickenedTrajectory.IsAdmissibleWeight.index_sobolevL_eq_sum`): the weighted operators on the
cylinders, the Cauchy–Riemann operators on the spheres, the flow-line and obstruction directions,
minus the rank of the node differences. With `o` the capping of `x`, the cylinder `i` has index
`gr (o.orbit i.castSucc) - gr (o.endOrbit i)`
(`ThickenedTrajectory.CylinderFrame.index_jetOperator_frameCoeff`, whose hypotheses are
`PreTrajectory.Capping.sigmaSolution_orbit`, `…sigmaSolution_endOrbit` and `…endOrbit_snd`); the
sphere `a` has index `dim M + 2 c₁(A_a)` (`ThickenedTrajectory.index_sphereSobolevSuccL`); the
node differences have rank `dim M` times the number of spheres
(`ThickenedTrajectory.finrank_range_sobolevNodeDiffL`). The terms `dim M` cancel, and the
cylinder and Chern terms add up to `gr q - gr p` (`PreTrajectory.Capping.grading_sub_grading`).

The references below are those of the files this theorem assembles, each with the result it
gives there; this file was not compared with their texts.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 (the operator, its splitting into pieces, and the
  grading of capped orbits)
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the index of the operator
  on a cylinder as a difference of Conley–Zehnder indices)
* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  Theorem C.1.10 (the Riemann–Roch theorem, for the operators on the spheres)
-/

public section

open Set MeasureTheory TauCeti Module
open scoped ENNReal Manifold

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

open scoped ContDiff

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
  {Φ : ∀ i, x.CylinderFrame i F}
  {f : ∀ _ : {a : x.domain.V // a ∉ range x.domain.cylinders}, C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯}
  (hf : ∀ a y, f a y = x.u (x.domain.spherePoint a.property y))
  (𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).Fiber)
  {κ : ℝ → ℝ} {r : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (2 < r)]

/-- **The index theorem for a thickened Floer trajectory.** Let `x` be a thickened Floer
trajectory from `q` at `s = -∞` to `p` at `s = +∞`, with obstruction spaces `E_α` for `α ∈ A`.
For an admissible weight `κ` and `2 < r < ∞`, the weighted realization `x.sobolevL w Φ hf 𝒜 κ r`
of its linearized operator has index

`gr q - gr p + dim x.flowLineDirections + ∑ α, dim E_α`,

with `gr` the grading of capped solutions (`LoopCappedOrbit.grading`). -/
theorem index_sobolevL {δ : ℝ} (hκ : IsAdmissibleWeight Φ κ δ) (hr : r ≠ ⊤) :
    -- The spaces are given as in `isFredholm_sobolevL`.
    ContinuousLinearMap.index (𝕜 := ℝ) (E := sobolevDomain Φ 𝒜 κ r)
      (F := (∀ _ : Fin (x.domain.length + 1), Lp F r StripSobolev.stripMeasure) ×
        (∀ a, zeroOneSobolevSections (𝒜 a) volume r 0)) (sobolevL w Φ hf 𝒜 κ r) =
      LoopCappedOrbit.grading (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n)) hω
          (σ.contMDiff_vertexH (Fin.last n)) q -
        LoopCappedOrbit.grading (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0) hω
          (σ.contMDiff_vertexH 0) p +
        finrank ℝ x.flowLineDirections + ∑ α : A, finrank ℝ α.val.2.E := by
  have h2r : (2 : ℝ≥0∞) < r := Fact.out
  have := (Φ 0).finiteDimensional
  set o := x.isBrokenAtLeast.capping
  rw [hκ.index_sobolevL_eq_sum w hf 𝒜 hr, finrank_range_sobolevNodeDiffL,
    o.grading_sub_grading G]
  rw [Finset.sum_congr rfl fun i _ ↦ CylinderFrame.index_jetOperator_frameCoeff hκ i h2r.le hr
      (o.sigmaSolution_orbit i.castSucc) (o.sigmaSolution_endOrbit i) (o.endOrbit_snd i),
    Finset.sum_congr rfl fun a _ ↦ index_sphereSobolevSuccL (hf a) (𝒜 a)
      (ENNReal.one_lt_two.trans h2r) hr 0]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, nsmul_eq_mul, mul_neg, Finset.sum_neg_distrib]
  push_cast
  ring

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
