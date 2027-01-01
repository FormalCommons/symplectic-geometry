/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Cylinder
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Cokernel
import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Linear.Exponent.Kernel.Equiv

/-!
# The index of the weighted cylinder operator does not depend on the exponent

Let `Φ i : x.CylinderFrame i F` be frames along the cylinders of a thickened Floer trajectory and
`κ` an admissible weight (`ThickenedTrajectory.IsAdmissibleWeight`). The weighted operator
`(Φ i).weightedOperatorL κ r` of the cylinder `i`, the operator of the field
`Φ.frameCoeff - deriv κ • fst`, is Fredholm from `W1p F r` to `Lʳ` for every `2 ≤ r < ∞`. This
file shows that its index for `2 < r < ∞` is its index for `r = 2`, on `H1 F`, where Tau Ceti's
index theorems for cylinder operators apply.

## Main results

* `ThickenedTrajectory.IsAdmissibleWeight.index_weightedOperatorL_eq`: for `2 < r < ∞`, the
  index of `(Φ i).weightedOperatorL κ r` equals that of `(Φ i).weightedOperatorL κ 2`.

## Proof

The index is the dimension of the kernel minus that of the cokernel. The kernels have the same
dimension by `IsAdmissibleWeight.finrank_ker_weightedOperatorL_eq` (`Exponent/Kernel/Equiv.lean`),
and the cokernels by `IsAdmissibleWeight.finrank_quotient_range_weightedOperatorL_eq`
(`Regular/Sobolev/Weighted/Cokernel.lean`).

## The model space

Unlike `Gluing/Linear/Grading.lean` and `Moduli/Thickening/Stratum.lean`, which allow any model
space `H`, this file takes `I : ModelWithCorners ℝ E E`: its statements are about the thickened
trajectories of `Moduli/Thickening/Basic.lean` (`ThickenedTrajectory`), which are defined only over
such a model. So they apply to what `Grading.lean` gives only when `H = E`.
-/

public section

open TauCeti
open scoped ENNReal

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M]

variable [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace IsAdmissibleWeight

variable {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ}

/-- **The index of the weighted operator does not depend on the exponent.** For an admissible
weight `κ` and `2 < r < ∞`, the weighted operator of the cylinder `i` has the same index on
`W1p F r` as on `H1 F = W1p F 2`. -/
theorem index_weightedOperatorL_eq (hκ : IsAdmissibleWeight Φ κ δ)
    {i : Fin (x.domain.length + 1)} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 < r) (hrt : r ≠ ∞) :
    ((Φ i).weightedOperatorL κ r).index = ((Φ i).weightedOperatorL κ 2).index := by
  rw [ContinuousLinearMap.index_eq_finrank_sub, ContinuousLinearMap.index_eq_finrank_sub,
    hκ.finrank_ker_weightedOperatorL_eq hr hrt,
    hκ.finrank_quotient_range_weightedOperatorL_eq hr hrt]

end IsAdmissibleWeight

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
