/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Topology.VectorBundle.Coordinates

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

* `TauCeti.cauchyRiemannOperator_writtenInExtChartAt_eq_neg_two_smul_inCoordinates`: the same in
  the extended charts at any `b` and at `u b` whose sources contain `x` and `u x`, at the chart
  image of `x`, with `-2 J ∘ ∂bar_J u (x)` read in the tangent coordinates of these charts.

Both rest on `TauCeti.mfderiv_comp_sub_comp_mfderiv_eq_neg_two_smul_cauchyRiemannSection`, which
says that `du ∘ j - J ∘ du = -2 J ∘ ∂bar_J u`.

The germ lemma follows Tau Ceti's `Filter.EventuallyEq.cauchyRiemannLinearization_eq`, its
counterpart for the linearization in coordinates. The chart formula follows Tau Ceti's
`TauCeti.IsPseudoholomorphicAt.cauchyRiemannOperator_writtenInExtChartAt_eq_zero`, which is the
case where `∂bar_J u (x) = 0`. Its form in any charts extends
`TauCeti.IsPseudoholomorphicAt.cauchyRiemannOperator_writtenInExtChartAt_eq_zero_of_mem` in the
same way; the derivative of the chart expression is read with Tau Ceti's
`MDifferentiableAt.fderiv_writtenInExtChartAt_eq_inTangentCoordinates`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 3.1.
-/

public section

open scoped Manifold ContDiff

open ContinuousLinearMap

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

/-- The difference `du ∘ j - J ∘ du`, the intrinsic form of Tau Ceti's coordinate operator
`TauCeti.cauchyRiemannOperator`, is `-2 J ∘ ∂bar_J u (x)`. -/
theorem mfderiv_comp_sub_comp_mfderiv_eq_neg_two_smul_cauchyRiemannSection
    (j : SmoothAlmostComplexStructure I M) (J : SmoothAlmostComplexStructure I' M') (u : M → M')
    (x : M) :
    (mfderiv I I' u x).comp (j.toEndomorphism x) -
        (J.toEndomorphism (u x)).comp (mfderiv I I' u x) =
      (-2 : ℝ) • (J.toEndomorphism (u x)).comp (cauchyRiemannSection j J u x) := by
  rw [cauchyRiemannSection_def, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc, J.square_neg,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.id_comp, smul_smul,
    show (-2 : ℝ) * 2⁻¹ = -1 by norm_num, neg_one_smul, neg_add, neg_neg, sub_eq_neg_add]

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
  rw [hop, mfderiv_comp_sub_comp_mfderiv_eq_neg_two_smul_cauchyRiemannSection]

/-- **The Cauchy–Riemann section in any charts.** When `M` has no boundary, let `x` lie in the
source of the extended chart at `b`, with `u x` in the source of the extended chart at `u b`, and
let `u` be differentiable at `x`. Then Tau Ceti's coordinate Cauchy–Riemann operator of `u`,
written in the extended charts at `b` and at `u b` and taken at the chart image of `x`, is
`-2 J ∘ ∂bar_J u (x)` read in the tangent coordinates at `b` and at `u b`. For `b = x` this is
`cauchyRiemannOperator_writtenInExtChartAt_eq_neg_two_smul_cauchyRiemannSection`. -/
theorem cauchyRiemannOperator_writtenInExtChartAt_eq_neg_two_smul_inCoordinates
    [I.Boundaryless] (j : SmoothAlmostComplexStructure I M) (J : SmoothAlmostComplexStructure I' M')
    {u : M → M'} {b x : M} (hx : x ∈ (extChartAt I b).source)
    (hux : u x ∈ (extChartAt I' (u b)).source) (hu : MDifferentiableAt I I' u x) :
    cauchyRiemannOperator (j.inChart b (extChartAt I b x)) (J.inChart (u b))
        (writtenInExtChartAt I I' b u) (extChartAt I b x) =
      (-2 : ℝ) • inCoordinates E (TangentSpace I) E' (TangentSpace I') b x (u b) (u x)
        ((J.toEndomorphism (u x)).comp (cauchyRiemannSection j J u x)) := by
  have hxb : x ∈ (trivializationAt E (TangentSpace I) b).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  have hub : u x ∈ (trivializationAt E' (TangentSpace I') (u b)).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I']
  have hd : fderiv ℝ (writtenInExtChartAt I I' b u) (extChartAt I b x) =
      inCoordinates E (TangentSpace I) E' (TangentSpace I') b x (u b) (u x) (mfderiv I I' u x) :=
    hu.fderiv_writtenInExtChartAt_eq_inTangentCoordinates (by rwa [← extChartAt_source I])
      (by rwa [← extChartAt_source I'])
  have hw : writtenInExtChartAt I I' b u (extChartAt I b x) = extChartAt I' (u b) (u x) := by
    rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply,
      (extChartAt I b).left_inv hx]
  have hj : j.inChart b (extChartAt I b x) =
      inCoordinates E (TangentSpace I) E (TangentSpace I) b x b x (j.toEndomorphism x) := by
    rw [SmoothAlmostComplexStructure.inChart_def, (extChartAt I b).left_inv hx]
  have hJ : J.inChart (u b) (extChartAt I' (u b) (u x)) =
      inCoordinates E' (TangentSpace I') E' (TangentSpace I') (u b) (u x) (u b) (u x)
        (J.toEndomorphism (u x)) := by
    rw [SmoothAlmostComplexStructure.inChart_def, (extChartAt I' (u b)).left_inv hux]
  have hop : cauchyRiemannOperator (j.inChart b (extChartAt I b x)) (J.inChart (u b))
        (writtenInExtChartAt I I' b u) (extChartAt I b x) =
      (fderiv ℝ (writtenInExtChartAt I I' b u) (extChartAt I b x)).comp
          (j.inChart b (extChartAt I b x)) -
        (J.inChart (u b) (writtenInExtChartAt I I' b u (extChartAt I b x))).comp
          (fderiv ℝ (writtenInExtChartAt I I' b u) (extChartAt I b x)) := by
    ext v
    simp only [cauchyRiemannOperator_apply, sub_apply,
      comp_apply]
  rw [hop, hd, hw, hj, hJ, ← inCoordinates_comp _ _ hxb,
    ← inCoordinates_comp _ _ hub, ← inCoordinates_smul,
    ← mfderiv_comp_sub_comp_mfderiv_eq_neg_two_smul_cauchyRiemannSection]
  simp only [inCoordinates, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]

end TauCeti

end
