/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MarkTerm
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.MarkTermDeriv
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.MovingPullbackDeriv

/-!
# The moving terms and the perturbation term of the regular locus have the same derivative

For a thickened map `x` and unfoldings `w` of the charts at the points `x.b α`, the perturbation
term `SymplecticGeometry.StableMap.ThickenedMap.regPerturbation x w` that the regular locus uses
depends on a map only through its value at the point and its values at the extra marks, while
the moving terms `SymplecticGeometry.StableMap.ThickenedMap.movingPullback x w α` pull the
perturbations back along arrows that follow the extra marks as the map moves. This file shows
that the two agree to first order at `x.u`:

* `SymplecticGeometry.StableMap.ThickenedMap.sectionDeriv_movingPullback_eq`: along a smooth
  family `t ↦ (u t, e t)` with `u 0 = x.u`, at every point `z`, the derivative at `t = 0` of the
  sum over the data `α` of the antilinear parts, for `Jfam x.p` at `u t z`, of the moving terms
  of `e t α` at `u t` is the derivative of `regPerturbation x w` at `u t` and `e t`.

So the two terms give the same vertical linearization at `(x.u, x.e)`, which is how
`regPerturbation x w` stands for the motion of the extra marks in Pardon's definition of the
regular locus ([Pardon2016], §9.1 and Definition 9.2.5).

The proof reads every term in the chart of `M` at `u 0 z` and adds the derivatives over the data.
The derivative of the moving term of one datum is that of its frozen term plus a term in the
motion of the marks (`ThickenedMap.hasDerivAt_sectionInChart_movingPullback`), and that term is
the derivative of the mark terms of the datum (`ThickenedMap.hasDerivAt_sectionInChart_markTerm`).
The frozen term (`ThickenedMap.frozenPerturbation`) and the mark term
(`ThickenedMap.markPerturbation`) are sums over the data of these, and the chart reading of a sum
is the sum of the readings (`SymplecticGeometry.StableMap.sectionInChart_sum`).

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
  {w : ∀ α : A, α.val.chart.Unfolding (x.b α)} [FiniteDimensional ℝ F] [T2Space M]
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
        (α.val.pullback (e t α) (x.φ α) (u t) z))) z) 0 := by
    simpa only [Datum.pullbackPerturbation_toFun_apply] using
      (α.val.pullbackPerturbation (Jfam x.p) (x.φ α)).differentiableAt_sectionInChart u
        (fun t ↦ e t α) z hu (he' α)
  -- The chart reading of the perturbation term of the regular locus, as a sum over the data.
  have hread : sectionInChart (u 0 z) u (fun t z ↦ (x.regPerturbation w).toFun (u t) z (e t)) z =
      fun t ↦ ∑ α : A, sectionInChart (u 0 z) u (fun t z ↦ LinearMap.toContinuousLinearMap
          (complexAntilinearPart
            ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
              (x.curve.X z.1)).almostComplexStructureAt z.2).toLinearMap
            ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
            (α.val.pullback (e t α) (x.φ α) (u t) z))) z t +
        ∑ α : A, sectionInChart (u 0 z) u (fun t z ↦ x.markTerm w α z (u t z)
          (fun k ↦ u t ((x.marking α).point (.inr k))) (e t α)) z t := by
    simp only [regPerturbation_toFun_apply, add_apply,
      frozenPerturbation_toFun_apply, markPerturbation_toFun_apply]
    rw [sectionInChart_add, sectionInChart_sum, sectionInChart_sum]
  rw [sectionDeriv_eq_deriv_self hc, sectionDeriv_eq_deriv_self hc, sectionInChart_sum, hread,
    (HasDerivAt.fun_sum fun α _ ↦
      hasDerivAt_sectionInChart_movingPullback hu h0 ((he' α).differentiable (by simp) 0) z).deriv,
    ((HasDerivAt.fun_sum fun α _ ↦ (hF α).hasDerivAt).fun_add (HasDerivAt.fun_sum fun α _ ↦
      (hasDerivAt_sectionInChart_markTerm hu h0 (he' α).continuous.continuousAt z).congr_deriv
        (markTermIn_apply ..))).deriv,
    Finset.sum_add_distrib]
  -- `markTermIn_apply` types the direction of the marks and the derivative of `x.φ α` with plain
  -- vector spaces, the other side with tangent spaces: the same types, but not syntactically.
  rfl

end ThickenedMap

end StableMap

end SymplecticGeometry

end
