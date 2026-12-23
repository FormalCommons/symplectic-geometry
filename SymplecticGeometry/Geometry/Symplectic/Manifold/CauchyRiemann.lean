/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import SymplecticGeometry.Topology.VectorBundle.Coordinates
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates

/-!
# The Cauchy–Riemann section in charts and under local diffeomorphisms

Let `(M, j)` and `(M', J)` be manifolds with smooth almost complex structures and `u : M → M'`.
Tau Ceti's chart results in `TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann` assume that `u`
is pseudoholomorphic, so they only say that the coordinate Cauchy–Riemann operator vanishes. This
file reads every value of Tau Ceti's Cauchy–Riemann section `∂bar_J u = (du + J ∘ du ∘ j) / 2` in
charts, shows that two maps with the same germ at a point have the same section there, and shows
that precomposing a map with a pseudoholomorphic local diffeomorphism precomposes its section with
the derivative of that diffeomorphism, with no differentiability hypothesis on the map:

* `Filter.EventuallyEq.cauchyRiemannSection_eq`: if `u` and `u'` agree near `x`, their
  Cauchy–Riemann sections at `x` are equal.

* `TauCeti.cauchyRiemannOperator_writtenInExtChartAt_eq_neg_two_smul_cauchyRiemannSection`: when
  `M` has no boundary, at a point `x` where `u` is differentiable, Tau Ceti's coordinate operator
  `TauCeti.cauchyRiemannOperator` (`dv ∘ j - J ∘ dv`) of the expression of `u` in the extended
  charts at `x` and at `u x`, taken at the chart centre, is `-2 J ∘ ∂bar_J u (x)`.

* `TauCeti.cauchyRiemannOperator_writtenInExtChartAt_eq_neg_two_smul_inCoordinates`: the same in
  the extended charts at any `b` and at `u b` whose sources contain `x` and `u x`, at the chart
  image of `x`, with `-2 J ∘ ∂bar_J u (x)` read in the tangent coordinates of these charts.

* `TauCeti.cauchyRiemannSection_comp_of_isPseudoholomorphicAt_of_isLocalDiffeomorphAt`: if
  `φ` is pseudoholomorphic and a local diffeomorphism at `x`, then `∂bar_J (u ∘ φ) (x)` is
  `∂bar_J u (φ x) ∘ dφ_x` for every map `u`, differentiable at `φ x` or not.

The two chart formulas rest on
`TauCeti.mfderiv_comp_sub_comp_mfderiv_eq_neg_two_smul_cauchyRiemannSection`, which says that
`du ∘ j - J ∘ du = -2 J ∘ ∂bar_J u`.

The germ lemma follows Tau Ceti's `Filter.EventuallyEq.cauchyRiemannLinearization_eq`, its
counterpart for the linearization in coordinates. The chart formula follows Tau Ceti's
`TauCeti.IsPseudoholomorphicAt.cauchyRiemannOperator_writtenInExtChartAt_eq_zero`, which is the
case where `∂bar_J u (x) = 0`. Its form in any charts extends
`TauCeti.IsPseudoholomorphicAt.cauchyRiemannOperator_writtenInExtChartAt_eq_zero_of_mem` in the
same way; the derivative of the chart expression is read with Tau Ceti's
`MDifferentiableAt.fderiv_writtenInExtChartAt_eq_inTangentCoordinates`. The naturality lemma is
the proof of Tau Ceti's `TauCeti.cauchyRiemannSection_comp_of_isPseudoholomorphicAt_right`, which
asks `u` to be differentiable at `φ x`, with Tau Ceti's chain rule
`IsLocalDiffeomorphAt.mfderiv_comp`, which needs no such hypothesis, in place of `mfderiv_comp`.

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

/-- **The Cauchy–Riemann section in any charts.** When `M` has no boundary, let `x` lie in the
source of the extended chart at `b`, with `u x` in the source of the extended chart at `u b`, and
let `u` be differentiable at `x`. Then Tau Ceti's coordinate Cauchy–Riemann operator of `u`,
written in the extended charts at `b` and at `u b` and taken at the chart image of `x`, is
`-2 J ∘ ∂bar_J u (x)` read in the tangent coordinates at `b` and at `u b`. The factor `-2 J`
converts between the two normalizations: `cauchyRiemannOperator` is `dv ∘ j - J ∘ dv`, while the
section is `(du + J ∘ du ∘ j) / 2`. -/
theorem cauchyRiemannOperator_writtenInExtChartAt_eq_neg_two_smul_inCoordinates
    [I.Boundaryless] (j : SmoothAlmostComplexStructure I M) (J : SmoothAlmostComplexStructure I' M')
    {u : M → M'} {b x : M} (hx : x ∈ (extChartAt I b).source)
    (hux : u x ∈ (extChartAt I' (u b)).source) (hu : MDifferentiableAt I I' u x) :
    cauchyRiemannOperator (j.inChart b (extChartAt I b x)) (J.inChart (u b))
        (writtenInExtChartAt I I' b u) (extChartAt I b x) =
      (-2 : ℝ) • inCoordinates E (TangentSpace I) E' (TangentSpace I') b x (u b) (u x)
        ((J.toEndomorphism (u x)).comp (cauchyRiemannSection j J u x)) := by
  have hd : fderiv ℝ (writtenInExtChartAt I I' b u) (extChartAt I b x) =
      inCoordinates E (TangentSpace I) E' (TangentSpace I') b x (u b) (u x) (mfderiv I I' u x) :=
    hu.fderiv_writtenInExtChartAt_eq_inTangentCoordinates (by rwa [← extChartAt_source I])
      (by rwa [← extChartAt_source I'])
  have hop : cauchyRiemannOperator (j.inChart b (extChartAt I b x)) (J.inChart (u b))
        (writtenInExtChartAt I I' b u) (extChartAt I b x) =
      (fderiv ℝ (writtenInExtChartAt I I' b u) (extChartAt I b x)).comp
          (j.inChart b (extChartAt I b x)) -
        (J.inChart (u b) (writtenInExtChartAt I I' b u (extChartAt I b x))).comp
          (fderiv ℝ (writtenInExtChartAt I I' b u) (extChartAt I b x)) := by
    ext v
    simp only [cauchyRiemannOperator_apply, sub_apply, comp_apply]
  rw [hop, hd, writtenInExtChartAt_apply_extChartAt hx, j.inChart_extChartAt hx,
    J.inChart_extChartAt hux,
    ← inCoordinates_comp _ _
      (TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source hx),
    ← inCoordinates_comp _ _
      (TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source hux),
    ← inCoordinates_sub, ← inCoordinates_smul,
    ← mfderiv_comp_sub_comp_mfderiv_eq_neg_two_smul_cauchyRiemannSection]

/-- **The Cauchy–Riemann section in charts.** When `M` has no boundary, at a point `x` where `u`
is differentiable, Tau Ceti's coordinate Cauchy–Riemann operator of `u`, written in the extended
charts at `x` and at `u x` and taken at the chart centre, is `-2 J ∘ ∂bar_J u (x)`. This is the
case `b = x` of `cauchyRiemannOperator_writtenInExtChartAt_eq_neg_two_smul_inCoordinates`: at the
chart centre the tangent coordinates change nothing. -/
theorem cauchyRiemannOperator_writtenInExtChartAt_eq_neg_two_smul_cauchyRiemannSection
    [I.Boundaryless] (j : SmoothAlmostComplexStructure I M) (J : SmoothAlmostComplexStructure I' M')
    {u : M → M'} {x : M} (hu : MDifferentiableAt I I' u x) :
    cauchyRiemannOperator (j.inChart x (extChartAt I x x)) (J.inChart (u x))
        (writtenInExtChartAt I I' x u) (extChartAt I x x) =
      (-2 : ℝ) • (J.toEndomorphism (u x)).comp (cauchyRiemannSection j J u x) := by
  rw [cauchyRiemannOperator_writtenInExtChartAt_eq_neg_two_smul_inCoordinates j J
    (mem_extChartAt_source x) (mem_extChartAt_source (u x)) hu]
  exact congrArg _ (Manifold.inCoordinates_tangentSpace_self x (u x) _)

section Naturality

variable {E₀ H₀ M₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]

/-- **Naturality of the Cauchy–Riemann section under a pseudoholomorphic local diffeomorphism.**
If `φ` is pseudoholomorphic for `j₀` and `j` at `x` and a `C^n` local diffeomorphism at `x`, with
`n ≠ 0`, then `∂bar_J (u ∘ φ) (x) = ∂bar_J u (φ x) ∘ dφ_x` for every map `u`. Where `u` is not
differentiable at `φ x`, neither is `u ∘ φ` at `x`, and both sides vanish. -/
theorem cauchyRiemannSection_comp_of_isPseudoholomorphicAt_of_isLocalDiffeomorphAt
    {j₀ : SmoothAlmostComplexStructure I₀ M₀} {j : SmoothAlmostComplexStructure I M}
    {J : SmoothAlmostComplexStructure I' M'} {n : WithTop ℕ∞} {φ : M₀ → M} {x : M₀}
    (hφ : IsPseudoholomorphicAt j₀ j φ x) (hφ' : IsLocalDiffeomorphAt I₀ I n φ x) (hn : n ≠ 0)
    (u : M → M') :
    cauchyRiemannSection j₀ J (u ∘ φ) x =
      (cauchyRiemannSection j J u (φ x)).comp (mfderiv I₀ I φ x) := by
  ext v
  simp only [cauchyRiemannSection_apply, hφ'.mfderiv_comp hn u, ContinuousLinearMap.comp_apply,
    Function.comp_apply]
  rw [hφ.mfderiv_apply_commute]

end Naturality

end TauCeti

end
