/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# The Cauchy–Riemann section in charts

Let `(M, j)` and `(M', J)` be manifolds with smooth almost complex structures and `u : M → M'`.
Tau Ceti's chart results in `TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann` assume that `u`
is pseudoholomorphic, so they only say that the coordinate Cauchy–Riemann operator vanishes. This
file reads every value of Tau Ceti's Cauchy–Riemann section `∂bar_J u = (du + J ∘ du ∘ j) / 2` in
charts, and shows that two maps with the same germ at a point have the same section there:

* `Filter.EventuallyEq.cauchyRiemannSection_eq`: if `u` and `u'` agree near `x`, their
  Cauchy–Riemann sections at `x` are equal.

* `TauCeti.cauchyRiemannOperator_writtenInExtChartAt_eq_neg_two_smul_cauchyRiemannSection`: when
  `M` has no boundary, at a point `x` where `u` is differentiable, Tau Ceti's coordinate operator
  `TauCeti.cauchyRiemannOperator` (`dv ∘ j - J ∘ dv`) of the expression of `u` in the extended
  charts at `x` and at `u x`, taken at the chart centre, is `-2 J ∘ ∂bar_J u (x)`.

The germ lemma follows Tau Ceti's `Filter.EventuallyEq.cauchyRiemannLinearization_eq`, its
counterpart for the linearization in coordinates. The chart formula follows Tau Ceti's
`TauCeti.IsPseudoholomorphicAt.cauchyRiemannOperator_writtenInExtChartAt_eq_zero`, which is the
case where `∂bar_J u (x) = 0`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 3.1.
-/

public section

open scoped Manifold ContDiff

noncomputable section

namespace TauCeti

variable {E H M E' H' M' : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-- The Cauchy–Riemann section of `u` at `x` depends only on the germ of `u` at `x`: maps that
agree on a neighbourhood of `x` have the same section there. -/
theorem _root_.Filter.EventuallyEq.cauchyRiemannSection_eq (j : SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure I' M') {u u' : M → M'} {x : M} (h : u =ᶠ[nhds x] u') :
    cauchyRiemannSection j J u x = cauchyRiemannSection j J u' x := by
  rw [cauchyRiemannSection_def, cauchyRiemannSection_def, h.mfderiv_eq]
  congr
  exact h.self_of_nhds

/-- **The Cauchy–Riemann section in charts.** When `M` has no boundary, at a point `x` where `u`
is differentiable, Tau Ceti's coordinate Cauchy–Riemann operator of `u`, written in the extended
charts at `x` and at `u x` and taken at the chart centre, is `-2 J ∘ ∂bar_J u (x)`. The factor
`-2 J` converts between the two normalizations: `cauchyRiemannOperator` is `dv ∘ j - J ∘ dv`, while
the section is `(du + J ∘ du ∘ j) / 2`. At the chart centre the derivatives of both charts are the
identity, so the two sides are maps between the same spaces. -/
theorem cauchyRiemannOperator_writtenInExtChartAt_eq_neg_two_smul_cauchyRiemannSection
    [I.Boundaryless] (j : SmoothAlmostComplexStructure I M) (J : SmoothAlmostComplexStructure I' M')
    {u : M → M'} {x : M} (hu : MDifferentiableAt I I' u x) :
    cauchyRiemannOperator (j.inChart x (extChartAt I x x)) (J.inChart (u x))
        (writtenInExtChartAt I I' x u) (extChartAt I x x) =
      (-2 : ℝ) • (J.toEndomorphism (u x)).comp (cauchyRiemannSection j J u x) := by
  have hop : cauchyRiemannOperator (j.inChart x (extChartAt I x x)) (J.inChart (u x))
        (writtenInExtChartAt I I' x u) (extChartAt I x x) =
      (mfderiv I I' u x).comp (j.toEndomorphism x) -
        (J.toEndomorphism (u x)).comp (mfderiv I I' u x) := by
    ext v
    rw [cauchyRiemannOperator_apply, hu.fderiv_writtenInExtChartAt,
      writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x), J.inChart_extChartAt_self,
      j.inChart_extChartAt_self]
    -- `ext` reads `v` in the model space `E`, while the right side is typed on the tangent spaces,
    -- which are definitionally `E` and `E'`; so `sub_apply` and `comp_apply` do not match.
    rfl
  rw [hop, cauchyRiemannSection_def, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc, J.square_neg,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.id_comp, smul_smul,
    show (-2 : ℝ) * 2⁻¹ = -1 by norm_num, neg_one_smul, neg_add, neg_neg, sub_eq_neg_add]

end TauCeti

end
