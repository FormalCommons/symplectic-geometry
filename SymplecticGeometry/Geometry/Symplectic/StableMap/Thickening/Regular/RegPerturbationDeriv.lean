/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MarkTerm.Basic
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MarkTerm.Deriv
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MovingPullback.Deriv

/-!
# The moving terms and the perturbation term of the regular locus have the same derivative
For a thickened map `x` and unfoldings `w` of the charts at the points `(x.presentation α).b`, the
perturbation term `SymplecticGeometry.StableMap.ThickenedMap.regPerturbation x w` that the regular
locus uses depends on a map only through its value at the point and its values at the extra marks,
while the moving terms `SymplecticGeometry.StableMap.ThickenedMap.movingPullback x w α` pull the
perturbations back along arrows that follow the extra marks as the map moves. This file shows that
the two agree to first order at `x.u`:

* `SymplecticGeometry.StableMap.ThickenedMap.sectionDeriv_movingPullback_eq`: along a smooth
  family `t ↦ (u t, e t)` with `u 0 = x.u`, at every point `z`, the derivative at `t = 0` of the
  sum over the data `α` of the antilinear parts, for `Jfam x.p` at `u t z`, of the moving terms
  of `e t α` at `u t` is the derivative of `regPerturbation x w` at `u t` and `e t`.

So the two terms give the same vertical linearization at `(x.u, x.e)`, which is how
`regPerturbation x w` stands for the motion of the extra marks in Pardon's definition of the
regular locus ([Pardon2016], §9.1 and Definition 9.2.5).

The proof adds the derivatives over the data. The derivative of the moving term of one datum is
that of its frozen term plus the mark term of the datum in the direction of the motion of the
marks (`ThickenedMap.sectionDeriv_movingPullback`, through `ThickenedMap.markTermIn`). The sum
over the data of these mark terms is the derivative of the mark term
`ThickenedMap.markPerturbation` (`ThickenedMap.sectionDeriv_markPerturbation`). The frozen term
`ThickenedMap.frozenPerturbation` is the sum over the data of the frozen terms, and the
derivative of a sum of families whose chart readings are differentiable is the sum of their
derivatives (`SymplecticGeometry.StableMap.sectionDeriv_sum`,
`SymplecticGeometry.StableMap.sectionDeriv_add`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.1 and Definition 9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold Topology

namespace SymplecticGeometry

namespace StableMap

open TauCeti

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} {x : ThickenedMap Jfam β A}
  {w : ∀ α : A, α.val.chart.Unfolding (x.presentation α).b} [FiniteDimensional ℝ F] [T2Space M]
  {u : ℝ → (Σ i, x.curve.X i) → M}

/-- **The moving terms and the perturbation term of the regular locus have the same derivative.**
Let `u` be a smooth family of maps from the normalization (`StableMap.IsSmoothFamily`) with
`u 0 = x.u`, and `e` a smooth family of parameters. Then at every point `z`, the derivative at
`t = 0` of the sum over the data `α` of the antilinear parts, for the complex structure of the
curve at `z` and for `Jfam x.p` at `u t z`, of the moving terms of `e t α` at `u t`
(`ThickenedMap.movingPullback`) is the derivative at `t = 0` of the perturbation term of the
regular locus (`ThickenedMap.regPerturbation`) at `u t`, `z` and `e t`. Neither `e 0 = x.e` nor
a condition at the nodes is needed. -/
theorem sectionDeriv_movingPullback_eq (hu : IsSmoothFamily I u) (h0 : u 0 = x.u)
    {e : ℝ → (α : A) → α.val.E} (he : ContDiff ℝ ∞ e) (z : Σ i, x.curve.X i) :
    sectionDeriv u (fun t z ↦ ∑ α : A, LinearMap.toContinuousLinearMap
      (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
        (x.movingPullback w α (e t α) (u t) z))) z =
      sectionDeriv u (fun t z ↦ (x.regPerturbation w).toFun (u t) z (e t)) z := by
  have hc : ContinuousAt (fun t ↦ u t z) 0 := (hu.continuous z).continuousAt
  have he' (α : A) : ContDiff ℝ ∞ fun t ↦ e t α := contDiff_pi.1 he α
  -- The chart reading of the frozen term of one datum is differentiable.
  have hF (α : A) : DifferentiableAt ℝ (sectionInChart (u 0 z) u (fun t z ↦
      LinearMap.toContinuousLinearMap (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
        (α.val.chart.pullback (α.val.perturbation (e t α)).val (x.presentation α).φ (u t) z))) z)
            0 := by
    simpa only [Datum.pullbackPerturbation_toFun_apply] using
      (α.val.pullbackPerturbation (Jfam x.p) (x.presentation α).φ).differentiableAt_sectionInChart u
        (fun t ↦ e t α) z hu (he' α)
  -- The chart reading of the mark terms of one datum is differentiable.
  have hM (α : A) := (hasDerivAt_sectionInChart_markTerm (w := w) hu h0
    (he' α).continuous.continuousAt z).differentiableAt
  simp only [regPerturbation_toFun_apply, add_apply]
  rw [sectionDeriv_sum _ hc fun α _ ↦ (hasDerivAt_sectionInChart_movingPullback hu h0
      ((he' α).differentiable (by simp) 0) z).differentiableAt,
    sectionDeriv_add hc
      (by simp only [frozenPerturbation_toFun_apply, sectionInChart_sum]
          exact .fun_sum fun α _ ↦ hF α)
      (by simp only [markPerturbation_toFun_apply, sectionInChart_sum]
          exact .fun_sum fun α _ ↦ hM α),
    sectionDeriv_markPerturbation hu h0 he.continuous.continuousAt]
  simp only [frozenPerturbation_toFun_apply]
  rw [sectionDeriv_sum _ hc fun α _ ↦ hF α, ← Finset.sum_add_distrib]
  -- The derivative of the moving term of each datum is that of its frozen term plus its mark
  -- term in the direction of the motion of the marks.
  exact Finset.sum_congr rfl fun α _ ↦
    sectionDeriv_movingPullback hu h0 ((he' α).differentiable (by simp) 0) z

end ThickenedMap

end StableMap

end SymplecticGeometry

end
