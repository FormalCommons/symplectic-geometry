/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.JHolomorphic.Linearization
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Chart
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.TangentCoordinates
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.PullbackFiber
import SymplecticGeometry.Geometry.Symplectic.Manifold.CauchyRiemann
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.ExtChartAt.Comp
import TauCeti.Geometry.Manifold.MFDeriv.Chart.CoordChange
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The linearized operator of the inhomogeneous Cauchy–Riemann equation

Let `f : S → M` be a smooth map from a Riemann surface into a boundaryless manifold with a smooth
almost complex structure `J`, and let `ν` be an inhomogeneous term over `S × M`: one of Tau
Ceti's `TauCeti.InhomogeneousTerm`, antilinear for the complex structure of `S` and for the
constant family of `J`. This file defines the linearization at `f` of the inhomogeneous
Cauchy–Riemann expression `f ↦ ∂bar_J f + ν(·, f)`, where `∂bar_J f = ½ (df + J df ∘ j)`, as an
operator on the sections of Tau Ceti's complex bundle `f^*(TM, J)`
(`(J.pullbackComplexStructure f).Fiber`).

At a point `x`, read in the extended charts at `x` and at `f x`, its value is the sum of

* `SymplecticGeometry.normalizedCauchyRiemannDeriv` of the chart representative of `f`, in the
  direction of the coordinate reading of the section (`TauCeti.Manifold.sectionCoord`): the
  derivative of `u ↦ ½ J(u) ∘ (du ∘ j - J(u) ∘ du)`, which is `∂bar_J` in coordinates;
* the derivative at the chart reading of `f x`, in the direction of the section, of the chart
  reading of `ν(x, ·)` as a field of one-forms on `ℂ`. Tau Ceti's
  `TauCeti.InhomogeneousTerm.chartTerm` reads `ν` in charts as twice its value on the coordinate
  vector `∂ₛ`; half of it is the value on `1` of the one-form, which, being antilinear, sends
  `i` to `-J` of that value (`SymplecticGeometry.antilinearOneForm`). This field is
  `SymplecticGeometry.inhomogeneousTermInChart`.

The derivative of `∂bar_J` is taken with `normalizedCauchyRiemannDeriv`, not with Tau Ceti's
`TauCeti.normalizedCauchyRiemannLinearization`: the two differ by `½ dJ(ξ) ∘ CR(f)`, which
vanishes only where `f` is pseudoholomorphic, and at a solution of the inhomogeneous equation
with `ν ≠ 0` this term is needed. For `ν = 0`, at a point where `f` is pseudoholomorphic, the
operator is Tau Ceti's `TauCeti.linearizedCauchyRiemannOperator`
(`inhomogeneousLinearizedCauchyRiemannOperator_zero_eq_linearizedCauchyRiemannOperator`).
Away from solutions its value depends on the charts; at a point where `∂bar_J f + ν(·, f)`
vanishes it does not, for sections differentiable at that point
(`inhomogeneousCauchyRiemannDeriv_writtenInExtChartAt_eq_tangentCoordChange_comp`). Where
`∂bar_J f + ν(·, f)` vanishes on all of `S`, the operator is a real Cauchy–Riemann operator
(`isRealCauchyRiemannOperator_inhomogeneousLinearizedCauchyRiemannOperator`): at such a point the
complex linear parts of the term with `dJ(ξ)` and of the derivative of `ν(x, ·)` cancel. If
moreover `ν` is smooth, the operator sends smooth sections to smooth one-forms
(`contMDiffCovariantDerivativeOn_inhomogeneousLinearizedCauchyRiemannOperator`): by the
independence of the charts, near each point it is the chart formula in one pair of charts, which
is smooth.

## Main definitions

* `SymplecticGeometry.inhomogeneousManifoldCauchyRiemannLinearization`: the chart formula above,
  for sections of the pullback `f *ᵖ TM`, carried to the fibre at `x` by the inverse of the
  preferred trivialization at `x`.
* `SymplecticGeometry.inhomogeneousLinearizedCauchyRiemannOperator`: the operator on the sections
  of `f^*(TM, J)`, carried to the fibres as Tau Ceti's `TauCeti.linearizedCauchyRiemannOperator`.

## Main results

* `SymplecticGeometry.fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_apply`: the value
  read in `f *ᵖ TM`.
* `Filter.EventuallyEq.inhomogeneousLinearizedCauchyRiemannOperator_eq`: the value at `x`
  depends only on the germ of the section at `x`.
* `SymplecticGeometry.inhomogeneousLinearizedCauchyRiemannOperator_smul` and
  `SymplecticGeometry.inhomogeneousLinearizedCauchyRiemannOperator_add`: real homogeneity, and
  additivity on sections differentiable at the point.
* `inhomogeneousLinearizedCauchyRiemannOperator_zero_eq_linearizedCauchyRiemannOperator`:
  for `ν = 0`, at a point where `f` is pseudoholomorphic, it is Tau Ceti's operator.
* `SymplecticGeometry.inhomogeneousManifoldCauchyRiemannLinearization_fun_smul`: the Leibniz rule
  in `f *ᵖ TM`.
* `SymplecticGeometry.isComplexAntilinear_inhomogeneousManifoldCauchyRiemannLinearization`: at a
  point where `∂bar_J f + ν(·, f)` vanishes, the linearization is complex antilinear.
* `SymplecticGeometry.isRealCauchyRiemannOperator_inhomogeneousLinearizedCauchyRiemannOperator`:
  where `∂bar_J f + ν(·, f)` vanishes on all of `S`, the operator is a real Cauchy–Riemann
  operator.
* `inhomogeneousCauchyRiemannDeriv_writtenInExtChartAt_eq_tangentCoordChange_comp`: at a
  point where `∂bar_J f + ν(·, f)` vanishes, and for a section differentiable there, the chart
  formula in the charts at `x` and `f x` is the one in the charts at any `b` and `f b` around
  them, transported by the tangent coordinate changes;
  `SymplecticGeometry.inCoordinates_inhomogeneousManifoldCauchyRiemannLinearization` reads the
  linearization in the trivializations at `b` in this way.
* `SymplecticGeometry.contDiffOn_inhomogeneousCauchyRiemannDeriv_writtenInExtChartAt`: for a
  smooth `ν` and a smooth section, the chart formula in the charts at `x` and `f x` is smooth on
  the common domain of these charts.
* `SymplecticGeometry.contMDiff_inhomogeneousManifoldCauchyRiemannLinearization` and
  `SymplecticGeometry.contMDiffCovariantDerivativeOn_inhomogeneousLinearizedCauchyRiemannOperator`:
  for a smooth `ν`, where `∂bar_J f + ν(·, f)` vanishes on all of `S`, smooth sections have
  smooth images, in `f *ᵖ TM` and in `f^*(TM, J)`.

The definitions and most proofs adapt those of Tau Ceti's linearized Cauchy–Riemann operator, with
`normalizedCauchyRiemannDeriv` in place of Tau Ceti's coordinate linearization and the term of `ν`
added:

* `inhomogeneousManifoldCauchyRiemannLinearization` adapts
  `TauCeti.normalizedManifoldCauchyRiemannLinearization`, its first summand being the body of that
  definition, and its lemmas `_apply`, germ dependence, `_smul` and `_add` adapt
  `TauCeti.normalizedManifoldCauchyRiemannLinearization_def`,
  `Filter.EventuallyEq.normalizedManifoldCauchyRiemannLinearization_eq`,
  `TauCeti.normalizedManifoldCauchyRiemannLinearization_smul` and
  `TauCeti.normalizedManifoldCauchyRiemannLinearization_add`;
* `inhomogeneousLinearizedCauchyRiemannOperator` and
  `fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_apply` adapt
  `TauCeti.linearizedCauchyRiemannOperator` and
  `TauCeti.fiberEquiv_linearizedCauchyRiemannOperator_apply`;
* `inhomogeneousLinearizedCauchyRiemannOperator_add` is an instance of
  `TauCeti.SmoothAlmostComplexStructure.pullback_fiberEquiv_symm_comp_add`;
* `isRealCauchyRiemannOperator_inhomogeneousLinearizedCauchyRiemannOperator` is an instance of
  `TauCeti.SmoothAlmostComplexStructure.isRealCauchyRiemannOperator_pullback_fiberEquiv_symm_comp`,
  whose hypotheses are the antilinearity, additivity and Leibniz rule of the linearization;
* `inhomogeneousManifoldCauchyRiemannLinearization_fun_smul` is reduced to
  `TauCeti.normalizedManifoldCauchyRiemannLinearization_fun_smul`, since the extra terms see the
  section only through its value at the point;
* `isComplexAntilinear_inhomogeneousManifoldCauchyRiemannLinearization` adapts
  `TauCeti.isComplexAntilinear_normalizedManifoldCauchyRiemannLinearization`, and the reading of
  the equation in charts
  (`inv_two_smul_comp_cauchyRiemannOperator_add_inhomogeneousTermInChart_eq_zero`) takes from
  it the reading of the coordinate Cauchy–Riemann operator at a pseudoholomorphic point;
* `inhomogeneousCauchyRiemannDeriv_writtenInExtChartAt_eq_tangentCoordChange_comp` and
  `inCoordinates_inhomogeneousManifoldCauchyRiemannLinearization` adapt
  `TauCeti.normalizedCauchyRiemannLinearization_writtenInExtChartAt_eq_tangentCoordChange_comp`
  and `TauCeti.inCoordinates_normalizedManifoldCauchyRiemannLinearization`, with the chain rules
  `inhomogeneousCauchyRiemannDeriv_comp` and `inhomogeneousCauchyRiemannDeriv_comp_right` in
  place of Tau Ceti's
  `TauCeti.normalizedCauchyRiemannLinearization_comp_of_cauchyRiemannOperator_eq_zero`
  and `TauCeti.normalizedCauchyRiemannLinearization_comp_right`, the changes of chart of
  `inhomogeneousTermInChart` for those of `ν`, and the equation read in the charts at `b` and
  `f b` (`inChart_comp_cauchyRiemannOperator_add_inhomogeneousTermInChart_eq_zero`) in place of
  pseudoholomorphy. The change of the target chart and that of the source chart are private
  lemmas of their own, and the germs of the coordinate readings are matched by Tau Ceti's
  `ContinuousAt.writtenInExtChartAt_eventuallyEq_coordChange` and its analogue for sections,
  `ContinuousAt.sectionCoord_comp_extChartAt_symm_eventuallyEq_coordChange`;
* `contDiffOn_inhomogeneousCauchyRiemannDeriv_writtenInExtChartAt`,
  `contMDiff_inhomogeneousManifoldCauchyRiemannLinearization` and
  `contMDiffCovariantDerivativeOn_inhomogeneousLinearizedCauchyRiemannOperator` adapt
  `TauCeti.contDiffOn_normalizedCauchyRiemannLinearization_writtenInExtChartAt`,
  `TauCeti.contMDiff_normalizedManifoldCauchyRiemannLinearization` and
  `TauCeti.contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator`, with
  `ContDiffAt.contDiffAt_inhomogeneousCauchyRiemannDeriv` and the joint regularity of
  `inhomogeneousTermInChart` (from Tau Ceti's
  `TauCeti.InhomogeneousTerm.contDiffOn_chartTerm_chartAt`) for the smoothness of the chart
  formula, and the hypothesis that the equation holds everywhere in place of pseudoholomorphy.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Proposition 3.1.1, Section 8.1 and Definition C.1.5.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Lemma 9.2.9.
-/

public section

noncomputable section

namespace SymplecticGeometry

open TauCeti Bundle ContinuousLinearMap Filter
open scoped Manifold Topology ContDiff TauCeti.ComplexManifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (f : C^∞⟮𝓘(ℝ, ℂ), S; I, M⟯) (J : SmoothAlmostComplexStructure I M) {n : ℕ∞}

local notation "V" => ((f : S → M) *ᵖ (TangentSpace I))

local notation "j" => (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ)

/-- The inhomogeneous terms over `S × M` for the complex structure of `S` and the constant family
of `J`. -/
local notation "Term" => InhomogeneousTerm (I := I) (M := M) (IP := 𝓘(ℝ, ℂ)) (P := S)
    (SmoothAlmostComplexStructure.toContMDiff
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) n)
    (ContMDiffAlmostComplexStructureFamily.const (SmoothAlmostComplexStructure.toContMDiff J n))

/-- **The linearization of `∂bar_J f + ν(·, f)` in charts**, on sections `ξ` of `f *ᵖ TM`. At
`x`, read in the extended charts at `x` and at `f x`, it is the sum of
`normalizedCauchyRiemannDeriv` of the chart representative of `f` in the direction of the
coordinate reading of `ξ`, and of the derivative at the chart reading of `f x`, in the direction
of `ξ x`, of the chart reading `y ↦ antilinearOneForm (J y) (½ η y)` of `ν(x, ·)` as a field of
one-forms on `ℂ` (`inhomogeneousTermInChart`), where `η` is Tau Ceti's
`InhomogeneousTerm.chartTerm`. This sum, with values in the model space `E`, is carried to the
fibre of `f *ᵖ TM` at `x` by the inverse of the preferred trivialization at `x`, which is the
identity of `E` (`inhomogeneousManifoldCauchyRiemannLinearization_apply`). -/
def inhomogeneousManifoldCauchyRiemannLinearization (ν : Term) (ξ : ∀ y : S, V y) (x : S) :
    ℂ →L[ℝ] V x :=
  (trivializationAt E V x).symmL ℝ x ∘L
    (normalizedCauchyRiemannDeriv j (J.inChart (f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
        (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
        (extChartAt 𝓘(ℝ, ℂ) x x) +
      fderiv ℝ (inhomogeneousTermInChart J ν x (f x) (extChartAt 𝓘(ℝ, ℂ) x x))
        (extChartAt I (f x) (f x)) (Manifold.sectionCoord ℝ (F := E) f ξ (f x) x))

/-- The definition of `inhomogeneousManifoldCauchyRiemannLinearization`. -/
theorem inhomogeneousManifoldCauchyRiemannLinearization_def (ν : Term) (ξ : ∀ y : S, V y)
    (x : S) :
    inhomogeneousManifoldCauchyRiemannLinearization f J ν ξ x =
      (trivializationAt E V x).symmL ℝ x ∘L
        (normalizedCauchyRiemannDeriv j (J.inChart (f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
            (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
            (extChartAt 𝓘(ℝ, ℂ) x x) +
          fderiv ℝ (inhomogeneousTermInChart J ν x (f x) (extChartAt 𝓘(ℝ, ℂ) x x))
            (extChartAt I (f x) (f x)) (Manifold.sectionCoord ℝ (F := E) f ξ (f x) x)) :=
  (rfl)

/-- Evaluation of the linearization: its value at `v` is the chart formula at `v`, read in the
fibre of `f *ᵖ TM` at `x`, which is `E`. -/
theorem inhomogeneousManifoldCauchyRiemannLinearization_apply (ν : Term) (ξ : ∀ y : S, V y)
    (x : S) (v : ℂ) :
    inhomogeneousManifoldCauchyRiemannLinearization f J ν ξ x v =
      ((normalizedCauchyRiemannDeriv j (J.inChart (f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
            (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
            (extChartAt 𝓘(ℝ, ℂ) x x) +
          fderiv ℝ (inhomogeneousTermInChart J ν x (f x) (extChartAt 𝓘(ℝ, ℂ) x x))
            (extChartAt I (f x) (f x)) (Manifold.sectionCoord ℝ (F := E) f ξ (f x) x)) v :
        V x) := by
  rw [inhomogeneousManifoldCauchyRiemannLinearization_def, comp_apply]
  -- The preferred trivialization of `f *ᵖ TM` at `x` is the tangent chart at `f x` pulled back
  -- along `f`, whose inverse at its own centre is the identity.
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
    Trivialization.pullback_symmL_apply]
  exact Manifold.symmL_trivializationAt_self (f x) _

/-- The linearization at `x` depends only on the germ of the section at `x`. -/
theorem _root_.Filter.EventuallyEq.inhomogeneousManifoldCauchyRiemannLinearization_eq
    (ν : Term) {ξ ζ : ∀ y : S, V y} {x : S} (h : ξ =ᶠ[𝓝 x] ζ) :
    inhomogeneousManifoldCauchyRiemannLinearization f J ν ξ x =
      inhomogeneousManifoldCauchyRiemannLinearization f J ν ζ x := by
  have hsec : Manifold.sectionCoord ℝ (F := E) f ξ (f x) =ᶠ[𝓝 x]
      Manifold.sectionCoord ℝ (F := E) f ζ (f x) :=
    h.mono fun y hy ↦ (Manifold.sectionCoord_apply (𝕜 := ℝ) (F := E) (f : S → M) ξ (f x) y).trans
      ((congrArg ((trivializationAt E (TangentSpace I) (f x)).continuousLinearMapAt ℝ (f y))
        hy).trans (Manifold.sectionCoord_apply (𝕜 := ℝ) (F := E) (f : S → M) ζ (f x) y).symm)
  have hsym : Tendsto (extChartAt 𝓘(ℝ, ℂ) x).symm (𝓝 (extChartAt 𝓘(ℝ, ℂ) x x)) (𝓝 x) := by
    simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) x).tendsto
  rw [inhomogeneousManifoldCauchyRiemannLinearization_def,
    inhomogeneousManifoldCauchyRiemannLinearization_def,
    (hsec.comp_tendsto hsym).normalizedCauchyRiemannDeriv_eq, hsec.self_of_nhds]

/-- The linearization respects real multiples of the section. -/
@[simp]
theorem inhomogeneousManifoldCauchyRiemannLinearization_smul (ν : Term) (c : ℝ)
    (ξ : ∀ y : S, V y) (x : S) :
    inhomogeneousManifoldCauchyRiemannLinearization f J ν (c • ξ) x =
      c • inhomogeneousManifoldCauchyRiemannLinearization f J ν ξ x := by
  have h : Manifold.sectionCoord ℝ (F := E) f (c • ξ) (f x) =
      c • Manifold.sectionCoord ℝ (F := E) f ξ (f x) :=
    congrFun (map_smul (Manifold.sectionCoord ℝ (F := E) f) c ξ) (f x)
  rw [inhomogeneousManifoldCauchyRiemannLinearization_def,
    inhomogeneousManifoldCauchyRiemannLinearization_def, h, Pi.smul_comp,
    normalizedCauchyRiemannDeriv_smul, Pi.smul_apply, map_smul, ← smul_add, comp_smul]

/-- The linearization at `x` is additive on sections of `f *ᵖ TM` that are differentiable at
`x`. -/
theorem inhomogeneousManifoldCauchyRiemannLinearization_add (ν : Term) {ξ η : ∀ y : S, V y}
    {x : S} (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y)) x)
    (hη : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := V) y (η y)) x) :
    inhomogeneousManifoldCauchyRiemannLinearization f J ν (ξ + η) x =
      inhomogeneousManifoldCauchyRiemannLinearization f J ν ξ x +
        inhomogeneousManifoldCauchyRiemannLinearization f J ν η x := by
  have hd {ζ : ∀ y : S, V y} (hζ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := V) y (ζ y)) x) :
      DifferentiableAt ℝ (Manifold.sectionCoord ℝ (F := E) f ζ (f x) ∘
        (extChartAt 𝓘(ℝ, ℂ) x).symm) (extChartAt 𝓘(ℝ, ℂ) x x) :=
    (Manifold.mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback f.toContinuousMap hζ
      ).differentiableAt_comp_extChartAt_symm
  have h : Manifold.sectionCoord ℝ (F := E) f (ξ + η) (f x) =
      Manifold.sectionCoord ℝ (F := E) f ξ (f x) + Manifold.sectionCoord ℝ (F := E) f η (f x) :=
    congrFun (map_add (Manifold.sectionCoord ℝ (F := E) f) ξ η) (f x)
  rw [inhomogeneousManifoldCauchyRiemannLinearization_def,
    inhomogeneousManifoldCauchyRiemannLinearization_def,
    inhomogeneousManifoldCauchyRiemannLinearization_def, h, Pi.add_comp,
    normalizedCauchyRiemannDeriv_add _ _ _ _ _ _ (hd hξ) (hd hη), Pi.add_apply, map_add,
    ← comp_add, add_add_add_comm]

/-- For `ν = 0`, at a point where `f` is pseudoholomorphic, the linearization is Tau Ceti's
`TauCeti.normalizedManifoldCauchyRiemannLinearization`. -/
theorem inhomogeneousManifoldCauchyRiemannLinearization_zero_eq_normalized
    (ξ : ∀ y : S, V y) {x : S}
    (hfx : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x) :
    inhomogeneousManifoldCauchyRiemannLinearization f J (0 : Term) ξ x =
      normalizedManifoldCauchyRiemannLinearization f J ξ x := by
  have hhol : cauchyRiemannOperator j (J.inChart (f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
      (extChartAt 𝓘(ℝ, ℂ) x x) = 0 := by
    have h := hfx.cauchyRiemannOperator_writtenInExtChartAt_eq_zero
    rw [SmoothAlmostComplexStructure.inChart_ofComplexManifold (mem_extChartAt_target x)] at h
    exact h
  have hE : normalizedCauchyRiemannDeriv j (J.inChart (f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
        (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
        (extChartAt 𝓘(ℝ, ℂ) x x) +
      fderiv ℝ (inhomogeneousTermInChart J (0 : Term) x (f x) (extChartAt 𝓘(ℝ, ℂ) x x))
        (extChartAt I (f x) (f x)) (Manifold.sectionCoord ℝ (F := E) f ξ (f x) x) =
      normalizedCauchyRiemannLinearization j (J.inChart (f x))
        (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
        (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
        (extChartAt 𝓘(ℝ, ℂ) x x) := by
    rw [normalizedCauchyRiemannDeriv_eq_normalizedCauchyRiemannLinearization hhol,
      inhomogeneousTermInChart_zero]
    simp
  ext v
  rw [inhomogeneousManifoldCauchyRiemannLinearization_apply,
    normalizedManifoldCauchyRiemannLinearization_apply, hE]

/-- **Leibniz rule.** For a real function `g` and a section `ξ` of `f *ᵖ TM`, both differentiable
at `x`, the linearization of `y ↦ g y • ξ y` at `x` exceeds `g x` times that of `ξ` by half of `J`
applied to `v ↦ dg (i v) • ξ x - dg v • J ξ x`, as for Tau Ceti's linearization
(`TauCeti.normalizedManifoldCauchyRiemannLinearization_fun_smul`): the term with `dJ` and the
term of `ν` depend on the section only through its value at `x`. -/
theorem inhomogeneousManifoldCauchyRiemannLinearization_fun_smul (ν : Term) {g : S → ℝ}
    {ξ : ∀ y : S, V y} {x : S} (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g x)
    (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y)) x) (v : ℂ) :
    inhomogeneousManifoldCauchyRiemannLinearization f J ν (fun y ↦ g y • ξ y) x v -
        g x • inhomogeneousManifoldCauchyRiemannLinearization f J ν ξ x v =
      (2⁻¹ : ℝ) • (J.toEndomorphism (f x) (mvfderiv 𝓘(ℝ, ℂ) g x (Complex.I * v) • ξ x) -
        J.toEndomorphism (f x) (mvfderiv 𝓘(ℝ, ℂ) g x v • J.toEndomorphism (f x) (ξ x))) := by
  refine Eq.trans ?_ (normalizedManifoldCauchyRiemannLinearization_fun_smul f J hg hξ v)
  have hsec : Manifold.sectionCoord ℝ (F := E) f (fun y ↦ g y • ξ y) (f x) x =
      g x • Manifold.sectionCoord ℝ (F := E) f ξ (f x) x :=
    congrFun (Manifold.sectionCoord_fun_smul (𝕜 := ℝ) (F := E) (f : S → M) ξ g (f x)) x
  rw [inhomogeneousManifoldCauchyRiemannLinearization_apply,
    inhomogeneousManifoldCauchyRiemannLinearization_apply,
    normalizedManifoldCauchyRiemannLinearization_apply,
    normalizedManifoldCauchyRiemannLinearization_apply,
    normalizedCauchyRiemannDeriv_eq_normalizedCauchyRiemannLinearization_add,
    normalizedCauchyRiemannDeriv_eq_normalizedCauchyRiemannLinearization_add]
  simp only [Function.comp_apply, extChartAt_to_inv, hsec, map_smul, add_apply, smul_apply,
    comp_apply]
  -- The values lie in `E` and in the fibre of `f *ᵖ TM`, which agree only by definition, so the
  -- algebra is done in `E`.
  have key (N N' A D : E) (c : ℝ) :
      N' + (2⁻¹ : ℝ) • c • A + c • D - c • (N + (2⁻¹ : ℝ) • A + D) = N' - c • N := by
    module
  exact key _ _ _ _ _

/-- **The inhomogeneous equation in charts.** If `∂bar_J f + ν(·, f)` vanishes at `x`, then, read
in the charts at `x` and `f x`, the chart representative `u` of `f` satisfies
`J(u z) ∘ CR(u) z / 2 + B (u z) = 0` at the chart image `z` of `x`, where `B` is the reading
of `ν(x, ·)` in these charts as a field of one-forms on `ℂ` (`inhomogeneousTermInChart`). -/
theorem inv_two_smul_comp_cauchyRiemannOperator_add_inhomogeneousTermInChart_eq_zero
    (ν : Term) {x : S}
    (hfx : cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x +
      ν.val.tangentHom (x, f x) = 0) :
    (2⁻¹ : ℝ) • (J.inChart (f x)
        (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f (extChartAt 𝓘(ℝ, ℂ) x x))).comp
      (cauchyRiemannOperator j (J.inChart (f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
        (extChartAt 𝓘(ℝ, ℂ) x x)) +
      inhomogeneousTermInChart J ν x (f x) (extChartAt 𝓘(ℝ, ℂ) x x)
        (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f (extChartAt 𝓘(ℝ, ℂ) x x)) = 0 := by
  -- `∂bar_J f`, `ν` and `J` at `(x, f x)`, as maps between the model spaces.
  obtain ⟨ν₀, hν₀⟩ : ∃ L : ℂ →L[ℝ] E, L = ν.val.tangentHom (x, f x) := ⟨_, rfl⟩
  obtain ⟨S₀, hS₀⟩ : ∃ L : ℂ →L[ℝ] E,
      L = cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x :=
    ⟨_, rfl⟩
  obtain ⟨J₀, hJ₀⟩ : ∃ T : E →L[ℝ] E, T = J.toEndomorphism (f x) := ⟨_, rfl⟩
  have hfx' : S₀ + ν₀ = 0 := by
    rw [hS₀, hν₀]
    exact hfx
  have hJc₀ : J.inChart (f x) (extChartAt I (f x) (f x)) = J₀ := by
    rw [hJ₀]
    exact SmoothAlmostComplexStructure.inChart_extChartAt_self J (f x)
  have hwx : writtenInExtChartAt 𝓘(ℝ, ℂ) I x f (extChartAt 𝓘(ℝ, ℂ) x x) =
      extChartAt I (f x) (f x) := writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  have hCR : cauchyRiemannOperator j (J.inChart (f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
      (extChartAt 𝓘(ℝ, ℂ) x x) = (-2 : ℝ) • J₀.comp S₀ := by
    have h := cauchyRiemannOperator_writtenInExtChartAt_eq_neg_two_smul_cauchyRiemannSection
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J
      ((f.contMDiff x).mdifferentiableAt (by simp))
    have hjI : (Complex.I • ContinuousLinearMap.id ℝ ℂ) = j := by ext; simp
    rw [SmoothAlmostComplexStructure.inChart_ofComplexManifold (mem_extChartAt_target x),
      hjI] at h
    rw [hJ₀, hS₀]
    exact h
  have hJJ : J₀ ∘L J₀ = -ContinuousLinearMap.id ℝ E := by
    rw [← hJc₀]
    exact J.inChart_comp_inChart (f x) (mem_extChartAt_target (f x))
  have hB : inhomogeneousTermInChart J ν x (f x) (extChartAt 𝓘(ℝ, ℂ) x x)
      (extChartAt I (f x) (f x)) = ν₀ := by
    rw [inhomogeneousTermInChart_extChartAt J ν (mem_extChartAt_source x)
      (mem_extChartAt_source (f x)), Manifold.inCoordinates_tangentSpace_self, hν₀]
  rw [hCR, hwx, hB, hJc₀, comp_smul, ← comp_assoc,
    hJJ, neg_comp, id_comp, ← hfx']
  module

/-- **At a solution of the inhomogeneous equation the linearization is complex antilinear.** If
`∂bar_J f + ν(·, f)` vanishes at `x`, with `ν` at least `C¹`, then for every section `ξ` of
`f *ᵖ TM` the linearization at `x` anti-intertwines multiplication by `i` and `J` at `f x`. In the
charts at `x` and `f x` this is `isComplexAntilinear_inhomogeneousCauchyRiemannDeriv`; for `ν = 0`
it is Tau Ceti's `TauCeti.isComplexAntilinear_normalizedManifoldCauchyRiemannLinearization`. -/
theorem isComplexAntilinear_inhomogeneousManifoldCauchyRiemannLinearization (hn : 1 ≤ n)
    (ν : Term) (ξ : ∀ y : S, V y) {x : S}
    (hfx : cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x +
      ν.val.tangentHom (x, f x) = 0) :
    IsComplexAntilinear (j : ℂ →L[ℝ] ℂ).toLinearMap (J.toEndomorphism (f x)).toLinearMap
      (inhomogeneousManifoldCauchyRiemannLinearization f J ν ξ x).toLinearMap := by
  have hwx : writtenInExtChartAt 𝓘(ℝ, ℂ) I x f (extChartAt 𝓘(ℝ, ℂ) x x) =
      extChartAt I (f x) (f x) := writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  have hj (v : ℂ) : j (j v) = -v := by simp [← mul_assoc]
  have hD := isComplexAntilinear_inhomogeneousCauchyRiemannDeriv
    (ν := fun _ ↦ inhomogeneousTermInChart J ν x (f x) (extChartAt 𝓘(ℝ, ℂ) x x))
    (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) hj
    (J.eventually_inChart_inChart_writtenInExtChartAt f x)
    (J.differentiableAt_inChart_writtenInExtChartAt f x)
    (by
      rw [hwx]
      exact (contDiffAt_inhomogeneousTermInChart J ν (f x) (mem_extChartAt_target x)
        (mem_extChartAt_target (f x))).differentiableAt
        (by exact_mod_cast (zero_lt_one.trans_le hn).ne'))
    (by
      rw [hwx]
      filter_upwards [extChartAt_target_mem_nhds (f x)] with y hy
      exact (isComplexAntilinear_inhomogeneousTermInChart J ν x (f x) _ hy).apply)
    (inv_two_smul_comp_cauchyRiemannOperator_add_inhomogeneousTermInChart_eq_zero f J ν hfx)
  rw [hwx, SmoothAlmostComplexStructure.inChart_extChartAt_self] at hD
  have key (v : ℂ) : inhomogeneousManifoldCauchyRiemannLinearization f J ν ξ x (j v) =
      -J.toEndomorphism (f x) (inhomogeneousManifoldCauchyRiemannLinearization f J ν ξ x v) := by
    have h := hD.apply v
    simp only [ContinuousLinearMap.coe_coe, inhomogeneousCauchyRiemannDeriv_apply, hwx,
      Function.comp_apply, extChartAt_to_inv] at h
    rw [inhomogeneousManifoldCauchyRiemannLinearization_apply,
      inhomogeneousManifoldCauchyRiemannLinearization_apply]
    exact h
  exact isComplexAntilinear_of_apply key

/-- The value of the linearization at `v` is that of `inhomogeneousCauchyRiemannDeriv` of the
chart representative of `f` in the charts at `x` and `f x`, for `J` and `ν` read in these charts,
in the direction of the coordinate reading of the section, read in the fibre of `f *ᵖ TM` at `x`,
which is `E`. -/
theorem inhomogeneousManifoldCauchyRiemannLinearization_apply_eq_inhomogeneousCauchyRiemannDeriv
    (ν : Term) (ξ : ∀ y : S, V y) (x : S) (v : ℂ) :
    inhomogeneousManifoldCauchyRiemannLinearization f J ν ξ x v =
      (inhomogeneousCauchyRiemannDeriv j (J.inChart (f x)) (inhomogeneousTermInChart J ν x (f x))
          (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
          (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
          (extChartAt 𝓘(ℝ, ℂ) x x) v : V x) := by
  rw [inhomogeneousManifoldCauchyRiemannLinearization_apply, inhomogeneousCauchyRiemannDeriv_def,
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x), Function.comp_apply,
    extChartAt_to_inv]

/-- The change of the target chart in
`inhomogeneousCauchyRiemannDeriv_writtenInExtChartAt_eq_tangentCoordChange_comp`: with the source
chart at `b` fixed, the transition from the chart at `f b` to the chart at `f x` carries the chart
formula in the charts at `b` and `f b`, for a direction `η` differentiable at the chart image `c`
of `x`, to the chart formula in the charts at `b` and `f x`. It holds because the transition
intertwines the readings of `J` and of `ν` in the two charts, and the chart representative of `f`
solves the equation at `c`. -/
private theorem inhomogeneousCauchyRiemannDeriv_extChartAt_comp_writtenInExtChartAt
    (hn : 1 ≤ n) (ν : Term) {η : ℂ → E} {b x : S}
    (hfx : cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x +
      ν.val.tangentHom (x, f x) = 0)
    (hb : x ∈ (extChartAt 𝓘(ℝ, ℂ) b).source) (hfb : f x ∈ (extChartAt I (f b)).source)
    (hdw : DifferentiableAt ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I b f) (extChartAt 𝓘(ℝ, ℂ) b x))
    (hdη : DifferentiableAt ℝ η (extChartAt 𝓘(ℝ, ℂ) b x))
    (hdΦ : ContDiffAt ℝ 2 (extChartAt I (f x) ∘ (extChartAt I (f b)).symm)
      (writtenInExtChartAt 𝓘(ℝ, ℂ) I b f (extChartAt 𝓘(ℝ, ℂ) b x))) :
    inhomogeneousCauchyRiemannDeriv j (J.inChart (f x)) (inhomogeneousTermInChart J ν b (f x))
        ((extChartAt I (f x) ∘ (extChartAt I (f b)).symm) ∘ writtenInExtChartAt 𝓘(ℝ, ℂ) I b f)
        (fun z ↦ fderiv ℝ (extChartAt I (f x) ∘ (extChartAt I (f b)).symm)
          (writtenInExtChartAt 𝓘(ℝ, ℂ) I b f z) (η z))
        (extChartAt 𝓘(ℝ, ℂ) b x) =
      tangentCoordChange I (f b) (f x) (f x) ∘L
        inhomogeneousCauchyRiemannDeriv j (J.inChart (f b))
          (inhomogeneousTermInChart J ν b (f b)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I b f) η
          (extChartAt 𝓘(ℝ, ℂ) b x) := by
  let c := extChartAt 𝓘(ℝ, ℂ) b x
  let Φ := extChartAt I (f x) ∘ (extChartAt I (f b)).symm
  let w := writtenInExtChartAt 𝓘(ℝ, ℂ) I b f
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hn).ne'
  have hct : c ∈ (extChartAt 𝓘(ℝ, ℂ) b).target := (extChartAt 𝓘(ℝ, ℂ) b).map_source hb
  have hwb : w c = extChartAt I (f b) (f x) := writtenInExtChartAt_apply_extChartAt hb
  have hwx : Φ (w c) = extChartAt I (f x) (f x) := by
    simp only [hwb, Φ, Function.comp_apply, (extChartAt I (f b)).left_inv hfb]
  have hDZ : DifferentiableAt ℝ (J.inChart (f b)) (w c) := hwb ▸
    (J.contDiffAt_inChart (f b) ((extChartAt I (f b)).map_source hfb)).differentiableAt (by simp)
  have hDW : DifferentiableAt ℝ (J.inChart (f x)) (Φ (w c)) := hwx ▸
    (J.contDiffAt_inChart (f x) (mem_extChartAt_target (f x))).differentiableAt (by simp)
  have hDB : DifferentiableAt ℝ (inhomogeneousTermInChart J ν b (f b) c) (w c) := hwb ▸
    (contDiffAt_inhomogeneousTermInChart J ν (f b) hct
      ((extChartAt I (f b)).map_source hfb)).differentiableAt hn0
  have hDB' : DifferentiableAt ℝ (inhomogeneousTermInChart J ν b (f x) c) (Φ (w c)) := hwx ▸
    (contDiffAt_inhomogeneousTermInChart J ν (f x) hct
      (mem_extChartAt_target (f x))).differentiableAt hn0
  -- Near `w c` the transition intertwines the chart fields and the readings of `ν`.
  have hcompat : ∀ᶠ z in 𝓝 (w c),
      fderiv ℝ Φ z ∘L J.inChart (f b) z = J.inChart (f x) (Φ z) ∘L fderiv ℝ Φ z := by
    rw [hwb]
    exact J.eventually_fderiv_extChartAt_comp_extChartAt_symm_comp_inChart hfb
      (mem_extChartAt_source (f x))
  have hBB' : ∀ᶠ y in 𝓝 (w c), inhomogeneousTermInChart J ν b (f x) c (Φ y) =
      fderiv ℝ Φ y ∘L inhomogeneousTermInChart J ν b (f b) c y := by
    rw [hwb]
    exact eventually_inhomogeneousTermInChart_comp_extChartAt_symm J ν b c hfb
      (mem_extChartAt_source (f x))
  have hsol := inChart_comp_cauchyRiemannOperator_add_inhomogeneousTermInChart_eq_zero J ν hb hfb
    ((f.contMDiff x).mdifferentiableAt (by simp)) hfx
  have hfD : fderiv ℝ Φ (w c) = tangentCoordChange I (f b) (f x) (f x) := by
    rw [hwb]
    exact fderiv_extChartAt_comp_extChartAt_symm _ _ _
  rw [inhomogeneousCauchyRiemannDeriv_comp j _ _ _ _ w η Φ c hdw hdη hdΦ hDZ hDW hcompat hDB hDB'
    hBB' hsol, hfD]

/-- The change of the source chart in
`inhomogeneousCauchyRiemannDeriv_writtenInExtChartAt_eq_tangentCoordChange_comp`: with the target
chart at `f x` fixed, precomposing a map `u` and a direction `ζ`, differentiable at the image `c`
of `x` in the chart at `b`, with the transition from the chart at `x` to the chart at `b` changes
the chart formula by the tangent coordinate change, provided `u` sends `c` to the chart image of
`f x`. It holds because the transition is complex linear and changes the reading of `ν` by
precomposition with its derivative. -/
private theorem inhomogeneousCauchyRiemannDeriv_comp_extChartAt_comp_extChartAt_symm
    (hn : 1 ≤ n) (ν : Term) {u ζ : ℂ → E} {b x : S} (hb : x ∈ (extChartAt 𝓘(ℝ, ℂ) b).source)
    (hu : DifferentiableAt ℝ u (extChartAt 𝓘(ℝ, ℂ) b x))
    (hζ : DifferentiableAt ℝ ζ (extChartAt 𝓘(ℝ, ℂ) b x))
    (hux : u (extChartAt 𝓘(ℝ, ℂ) b x) = extChartAt I (f x) (f x)) :
    inhomogeneousCauchyRiemannDeriv j (J.inChart (f x)) (inhomogeneousTermInChart J ν x (f x))
        (u ∘ (extChartAt 𝓘(ℝ, ℂ) b ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm))
        (ζ ∘ (extChartAt 𝓘(ℝ, ℂ) b ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)) (extChartAt 𝓘(ℝ, ℂ) x x) =
      inhomogeneousCauchyRiemannDeriv j (J.inChart (f x)) (inhomogeneousTermInChart J ν b (f x))
          u ζ (extChartAt 𝓘(ℝ, ℂ) b x) ∘L
        tangentCoordChange 𝓘(ℝ, ℂ) x b x := by
  let a := extChartAt 𝓘(ℝ, ℂ) x x
  let Ψ := extChartAt 𝓘(ℝ, ℂ) b ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hn).ne'
  have hc : Ψ a = extChartAt 𝓘(ℝ, ℂ) b x := congrArg (extChartAt 𝓘(ℝ, ℂ) b) (extChartAt_to_inv x)
  have hdΨ : fderiv ℝ Ψ a = tangentCoordChange 𝓘(ℝ, ℂ) x b x :=
    fderiv_extChartAt_comp_extChartAt_symm x b x
  have hΨ : fderiv ℝ Ψ a ∘L j = j ∘L fderiv ℝ Ψ a := by
    ext v
    simpa only [hdΨ, ContinuousLinearMap.comp_apply, lsmul_apply] using
      tangentCoordChange_complex_smul
        ⟨mem_chart_source ℂ x, by simpa only [extChartAt_source] using hb⟩ Complex.I v
  have hcdΨ : ContDiffAt ℝ 1 Ψ a := contDiffAt_ext_coord_change_extChartAt
    (by simpa only [extChartAt_source] using hb)
    (by simpa only [extChartAt_source] using mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) x)
  have hAB' : ∀ᶠ y in 𝓝 (u (Ψ a)), inhomogeneousTermInChart J ν x (f x) a y =
      (inhomogeneousTermInChart J ν b (f x) (Ψ a) y).comp (fderiv ℝ Ψ a) := by
    rw [(congrArg u hc).trans hux]
    filter_upwards [extChartAt_target_mem_nhds (f x)] with y hy
    exact inhomogeneousTermInChart_eq_comp_fderiv J ν (f x) (mem_extChartAt_target x)
      (by rw [extChartAt_to_inv]; exact hb) hy
  have hs := inhomogeneousCauchyRiemannDeriv_comp_right j j (J.inChart (f x)) _ _ u ζ Ψ a
    (hc.symm ▸ hu) (hc.symm ▸ hζ) (hcdΨ.differentiableAt one_ne_zero) hΨ
    (by
      rw [hc, hux]
      exact (contDiffAt_inhomogeneousTermInChart J ν (f x) ((extChartAt 𝓘(ℝ, ℂ) b).map_source hb)
        (mem_extChartAt_target (f x))).differentiableAt hn0)
    hAB'
  rwa [hc, hdΨ] at hs

/-- **Independence of the charts at a solution.** Let `ν` be at least `C¹`, let
`∂bar_J f + ν(·, f)` vanish at `x`, and let the section `ξ` of `f *ᵖ TM` be differentiable at
`x`. For `b : S` with `x` in the chart source at `b` and `f x` in the chart source at `f b`, the
chart formula of the linearization in the charts at `x` and `f x` is the chart formula in the
charts at `b` and `f b`, evaluated at the chart image of `x`, with the source tangent coordinates
changed from the chart at `x` to the chart at `b` and the target ones from the chart at `f b` to
the chart at `f x`. -/
theorem inhomogeneousCauchyRiemannDeriv_writtenInExtChartAt_eq_tangentCoordChange_comp
    (hn : 1 ≤ n) (ν : Term) {ξ : ∀ y : S, V y} {b x : S}
    (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y)) x)
    (hfx : cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x +
      ν.val.tangentHom (x, f x) = 0)
    (hb : x ∈ (extChartAt 𝓘(ℝ, ℂ) b).source) (hfb : f x ∈ (extChartAt I (f b)).source) :
    inhomogeneousCauchyRiemannDeriv j (J.inChart (f x)) (inhomogeneousTermInChart J ν x (f x))
        (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
        (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
        (extChartAt 𝓘(ℝ, ℂ) x x) =
      tangentCoordChange I (f b) (f x) (f x) ∘L
        inhomogeneousCauchyRiemannDeriv j (J.inChart (f b))
          (inhomogeneousTermInChart J ν b (f b)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I b f)
          (Manifold.sectionCoord ℝ (F := E) f ξ (f b) ∘ (extChartAt 𝓘(ℝ, ℂ) b).symm)
          (extChartAt 𝓘(ℝ, ℂ) b x) ∘L
        tangentCoordChange 𝓘(ℝ, ℂ) x b x := by
  let a := extChartAt 𝓘(ℝ, ℂ) x x
  let c := extChartAt 𝓘(ℝ, ℂ) b x
  let Ψ := extChartAt 𝓘(ℝ, ℂ) b ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm
  let Φ := extChartAt I (f x) ∘ (extChartAt I (f b)).symm
  let w := writtenInExtChartAt 𝓘(ℝ, ℂ) I b f
  let η := Manifold.sectionCoord ℝ (F := E) f ξ (f b) ∘ (extChartAt 𝓘(ℝ, ℂ) b).symm
  have hwb : w c = extChartAt I (f b) (f x) := writtenInExtChartAt_apply_extChartAt hb
  -- Regularity of the data in the fixed charts at `c`, and of the target transition at `w c`.
  obtain ⟨hU, -, hw, _⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt f.contMDiff b
  have hUmem : c ∈ (extChartAt 𝓘(ℝ, ℂ) b).target ∩
      (extChartAt 𝓘(ℝ, ℂ) b).symm ⁻¹' (f ⁻¹' (extChartAt I (f b)).source) :=
    ⟨(extChartAt 𝓘(ℝ, ℂ) b).map_source hb, by
      simpa only [Set.mem_preimage, c, (extChartAt 𝓘(ℝ, ℂ) b).left_inv hb] using hfb⟩
  have hdw : DifferentiableAt ℝ w c :=
    (hw.contDiffAt (hU.mem_nhds hUmem)).differentiableAt (by simp)
  have hdη : DifferentiableAt ℝ η c := by
    rw [← (extChartAt 𝓘(ℝ, ℂ) b).left_inv hb] at hξ
    refine Manifold.differentiableAt_sectionCoord_comp_extChartAt_symm_of_mdifferentiableAt_pullback
      f hUmem.1 (f.contMDiff.mdifferentiableAt (by simp)) hξ ?_
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
    exact hUmem.2
  have hdΦ : ContDiffAt ℝ 2 Φ (w c) := by
    rw [hwb]
    exact contDiffAt_ext_coord_change_extChartAt
      (by simpa only [extChartAt_source] using mem_extChartAt_source (I := I) (f x))
      (by simpa only [extChartAt_source] using hfb)
  -- Change the source chart from `x` to `b`, then the target chart from `f x` to `f b`.
  have hs := inhomogeneousCauchyRiemannDeriv_comp_extChartAt_comp_extChartAt_symm f J hn ν
    (u := Φ ∘ w) (ζ := fun z ↦ fderiv ℝ Φ (w z) (η z)) hb
    (hdΦ.differentiableAt (by norm_num) |>.comp c hdw)
    (((hdΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp) |>.comp c hdw).clm_apply
      hdη)
    ((congrArg Φ hwb).trans <| by
      simp only [Φ, Function.comp_apply, (extChartAt I (f b)).left_inv hfb])
  rw [inhomogeneousCauchyRiemannDeriv_extChartAt_comp_writtenInExtChartAt f J hn ν hfx hb hfb hdw
    hdη hdΦ] at hs
  -- Matching the germs: near `a` the coordinate expressions at `x` are those at `b`, transported
  -- by the two chart transitions.
  have hew : writtenInExtChartAt 𝓘(ℝ, ℂ) I x f =ᶠ[𝓝 a] (Φ ∘ w) ∘ Ψ :=
    f.contMDiff.continuous.continuousAt.writtenInExtChartAt_eventuallyEq_coordChange hb hfb
  have heη : Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm
      =ᶠ[𝓝 a] (fun z ↦ fderiv ℝ Φ (w z) (η z)) ∘ Ψ :=
    f.contMDiff.continuous.continuousAt.sectionCoord_comp_extChartAt_symm_eventuallyEq_coordChange
      ξ hb hfb
  rw [heη.inhomogeneousCauchyRiemannDeriv_eq, hew.inhomogeneousCauchyRiemannDeriv_eq_of_map,
    ← ContinuousLinearMap.comp_assoc, ← hs]

/-- **The linearization in the charts at any point.** Let `ν` be at least `C¹`, let
`∂bar_J f + ν(·, f)` vanish at `x`, and let the section `ξ` of `f *ᵖ TM` be differentiable at
`x`. For `b : S` with `x` in the chart source at `b` and `f x` in the chart source at `f b`, the
linearization at `x`, read in the trivializations at `b` of the tangent bundle of `S` and of
`f *ᵖ TM`, is the chart formula in the charts at `b` and `f b`, evaluated at the chart image of
`x`. -/
theorem inCoordinates_inhomogeneousManifoldCauchyRiemannLinearization (hn : 1 ≤ n) (ν : Term)
    {ξ : ∀ y : S, V y} {b x : S}
    (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y)) x)
    (hfx : cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x +
      ν.val.tangentHom (x, f x) = 0)
    (hb : x ∈ (extChartAt 𝓘(ℝ, ℂ) b).source) (hfb : f x ∈ (extChartAt I (f b)).source) :
    inCoordinates ℂ (TangentSpace 𝓘(ℝ, ℂ)) E V b x b x
        (inhomogeneousManifoldCauchyRiemannLinearization f J ν ξ x) =
      inhomogeneousCauchyRiemannDeriv j (J.inChart (f b))
        (inhomogeneousTermInChart J ν b (f b)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I b f)
        (Manifold.sectionCoord ℝ (F := E) f ξ (f b) ∘ (extChartAt 𝓘(ℝ, ℂ) b).symm)
        (extChartAt 𝓘(ℝ, ℂ) b x) := by
  have hb' : x ∈ (chartAt ℂ b).source := by simpa only [extChartAt_source] using hb
  -- The preferred pullback trivialization is the tangent chart at `f b` pulled back along `f`.
  have hTarget : (trivializationAt E V b).continuousLinearMapAt ℝ x =
      (tangentCoordChange (E := E) I (f x) (f b) (f x) : V x →L[ℝ] E) := by
    simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
      Trivialization.continuousLinearMapAt_pullback]
    exact TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
      (by simpa only [extChartAt_source] using hfb)
  have hSource : (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) b).symmL ℝ x =
      (tangentCoordChange (E := ℂ) 𝓘(ℝ, ℂ) b x x : ℂ →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x) :=
    TangentBundle.symmL_trivializationAt_eq_core hb'
  ext v
  have h_coord : inCoordinates ℂ (TangentSpace 𝓘(ℝ, ℂ)) E V b x b x
      (inhomogeneousManifoldCauchyRiemannLinearization f J ν ξ x) v =
        tangentCoordChange I (f x) (f b) (f x)
          (inhomogeneousManifoldCauchyRiemannLinearization f J ν ξ x
            (tangentCoordChange 𝓘(ℝ, ℂ) b x x v)) := by
    unfold ContinuousLinearMap.inCoordinates
    rw [hTarget, hSource]
    -- Both sides are the two transitions composed with the linearization, applied to `v`; they
    -- agree by unfolding `ContinuousLinearMap.comp` and the identification of the fibres `V x`
    -- and `TangentSpace 𝓘(ℝ, ℂ) x` with `E` and `ℂ`, which holds by definition only, so
    -- `comp_apply` does not rewrite the unfolded composite.
    rfl
  rw [h_coord,
    inhomogeneousManifoldCauchyRiemannLinearization_apply_eq_inhomogeneousCauchyRiemannDeriv,
    DFunLike.congr_fun
    (inhomogeneousCauchyRiemannDeriv_writtenInExtChartAt_eq_tangentCoordChange_comp
      f J hn ν hξ hfx hb hfb)]
  simp only [ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_tangentCoordChange hfb (mem_extChartAt_source (f x)),
    tangentCoordChange_tangentCoordChange hb (mem_extChartAt_source x)]

/-- The smooth inhomogeneous terms over `S × M` for the complex structure of `S` and the constant
family of `J`. -/
local notation "SmoothTerm" => InhomogeneousTerm (I := I) (M := M) (IP := 𝓘(ℝ, ℂ)) (P := S)
    (SmoothAlmostComplexStructure.toContMDiff
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) ⊤)
    (ContMDiffAlmostComplexStructureFamily.const (SmoothAlmostComplexStructure.toContMDiff J ⊤))

/-- **Smoothness of the chart formula.** For a smooth inhomogeneous term `ν` and a smooth section
`ξ` of `f *ᵖ TM`, the chart formula of the linearization in the fixed charts at `x` and `f x` is
smooth on the points of the chart target at `x` that `f` maps into the chart source at `f x`. No
equation needs to hold. -/
theorem contDiffOn_inhomogeneousCauchyRiemannDeriv_writtenInExtChartAt (ν : SmoothTerm)
    {ξ : ∀ y : S, V y} (hξ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y))) (x : S) :
    ContDiffOn ℝ ∞ (inhomogeneousCauchyRiemannDeriv j (J.inChart (f x))
        (inhomogeneousTermInChart J ν x (f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
        (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm))
      ((extChartAt 𝓘(ℝ, ℂ) x).target ∩
        (f ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) ⁻¹' (extChartAt I (f x)).source) := by
  obtain ⟨hU, -, hw, hwMaps⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt f.contMDiff x
  intro z hz
  have hzU : (extChartAt 𝓘(ℝ, ℂ) x).target ∩
      (f ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) ⁻¹' (extChartAt I (f x)).source ∈ 𝓝 z :=
    hU.mem_nhds hz
  have hη : ContDiffAt ℝ ∞
      (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) z := by
    refine Manifold.contDiffAt_sectionCoord_comp_extChartAt_symm_of_contMDiffAt_pullback f
      hz.1 f.contMDiff.contMDiffAt (hξ _) ?_
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
    exact hz.2
  have hν : ContDiffAt ℝ ∞ (Function.uncurry (inhomogeneousTermInChart J ν x (f x)))
      (z, writtenInExtChartAt 𝓘(ℝ, ℂ) I x f z) :=
    (contDiffOn_uncurry_inhomogeneousTermInChart J ν x (f x)).contDiffAt
      (((isOpen_extChartAt_target x).prod (isOpen_extChartAt_target (f x))).mem_nhds
        ⟨hz.1, hwMaps hz⟩)
  exact ((hw.contDiffAt hzU).contDiffAt_inhomogeneousCauchyRiemannDeriv hη
    (J.contDiffAt_inChart (f x) (hwMaps hz)) hν).contDiffWithinAt

/-- **Smoothness at a solution.** Let `ν` be smooth and let `∂bar_J f + ν(·, f)` vanish on all
of `S`. Then the linearization of a smooth section of `f *ᵖ TM` is a smooth one-form with values
in `f *ᵖ TM`: near each point `b` it is, in the trivializations at `b`, the chart formula in the
charts at `b` and `f b` (`inCoordinates_inhomogeneousManifoldCauchyRiemannLinearization`), which
is smooth (`contDiffOn_inhomogeneousCauchyRiemannDeriv_writtenInExtChartAt`). -/
theorem contMDiff_inhomogeneousManifoldCauchyRiemannLinearization (ν : SmoothTerm)
    (hf : ∀ x, cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x +
      ν.val.tangentHom (x, f x) = 0)
    {ξ : ∀ y : S, V y} (hξ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y))) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] E) (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x
        (inhomogeneousManifoldCauchyRiemannLinearization f J ν ξ x)) := by
  intro b
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  obtain ⟨hU, hbU, _, _⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt f.contMDiff b
  have hg := (contDiffOn_inhomogeneousCauchyRiemannDeriv_writtenInExtChartAt f J ν hξ b
    ).contDiffAt (hU.mem_nhds hbU)
  refine (hg.contMDiffAt.comp b contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, ℂ)) b,
    f.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := I) (f b))] with x hx hfx
  exact inCoordinates_inhomogeneousManifoldCauchyRiemannLinearization f J (mod_cast le_top) ν
    (hξ.mdifferentiableAt (by simp)) (hf x) hx hfx

local notation "Jf" => (SmoothAlmostComplexStructure.pullbackComplexStructure J f)

/-- **The linearized operator of the inhomogeneous Cauchy–Riemann equation** `∂bar_J f + ν(·, f)`
at a smooth map `f`, on the sections of the complex bundle `f^*(TM, J)`. At `x` it sends `ξ` to
`inhomogeneousManifoldCauchyRiemannLinearization` of `f` in the direction of `ξ` read as a
section of `f *ᵖ TM` (`fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_apply`), carried
to the fibre of `f^*(TM, J)` as Tau Ceti's `TauCeti.linearizedCauchyRiemannOperator` is. Away
from solutions of the equation its value depends on the charts at `x` and `f x` that the formula
uses. -/
def inhomogeneousLinearizedCauchyRiemannOperator (ν : Term) :
    (Π x : S, (Jf).Fiber x) → Π x : S, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] (Jf).Fiber x :=
  fun ξ x ↦ (((Jf).fiberEquiv x).symm : V x →L[ℝ] (Jf).Fiber x).comp
    (inhomogeneousManifoldCauchyRiemannLinearization f J ν (fun y ↦ (Jf).fiberEquiv y (ξ y)) x)

/-- The definition of `inhomogeneousLinearizedCauchyRiemannOperator`. -/
theorem inhomogeneousLinearizedCauchyRiemannOperator_def (ν : Term) (ξ : Π x : S, (Jf).Fiber x)
    (x : S) :
    inhomogeneousLinearizedCauchyRiemannOperator f J ν ξ x =
      (((Jf).fiberEquiv x).symm : V x →L[ℝ] (Jf).Fiber x).comp
        (inhomogeneousManifoldCauchyRiemannLinearization f J ν
          (fun y ↦ (Jf).fiberEquiv y (ξ y)) x) :=
  (rfl)

/-- The operator read in the real bundle `f *ᵖ TM`: the linearization in charts of `f` in the
direction of the section. -/
@[simp]
theorem fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_apply (ν : Term)
    (ξ : Π x : S, (Jf).Fiber x) (x : S) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    (Jf).fiberEquiv x (inhomogeneousLinearizedCauchyRiemannOperator f J ν ξ x v) =
      inhomogeneousManifoldCauchyRiemannLinearization f J ν
        (fun y ↦ (Jf).fiberEquiv y (ξ y)) x v :=
  ((Jf).fiberEquiv x).apply_symm_apply _

/-- The operator at `x` depends only on the germ of the section at `x`. -/
theorem _root_.Filter.EventuallyEq.inhomogeneousLinearizedCauchyRiemannOperator_eq (ν : Term)
    {ξ ζ : Π x : S, (Jf).Fiber x} {x : S} (h : ξ =ᶠ[𝓝 x] ζ) :
    inhomogeneousLinearizedCauchyRiemannOperator f J ν ξ x =
      inhomogeneousLinearizedCauchyRiemannOperator f J ν ζ x := by
  have h' : (fun y ↦ (Jf).fiberEquiv y (ξ y)) =ᶠ[𝓝 x] fun y ↦ (Jf).fiberEquiv y (ζ y) :=
    h.mono fun y hy ↦ congrArg ((Jf).fiberEquiv y) hy
  rw [inhomogeneousLinearizedCauchyRiemannOperator_def,
    inhomogeneousLinearizedCauchyRiemannOperator_def,
    h'.inhomogeneousManifoldCauchyRiemannLinearization_eq]

/-- The operator respects real multiples of the section. -/
@[simp]
theorem inhomogeneousLinearizedCauchyRiemannOperator_smul (ν : Term) (c : ℝ)
    (ξ : Π x : S, (Jf).Fiber x) (x : S) :
    inhomogeneousLinearizedCauchyRiemannOperator f J ν (c • ξ) x =
      c • inhomogeneousLinearizedCauchyRiemannOperator f J ν ξ x := by
  have h : (fun y ↦ (Jf).fiberEquiv y ((c • ξ) y)) = c • fun y ↦ (Jf).fiberEquiv y (ξ y) :=
    funext fun y ↦ by rw [Pi.smul_apply, Pi.smul_apply, map_smul]
  refine ContinuousLinearMap.ext fun v ↦ ((Jf).fiberEquiv x).injective ?_
  rw [smul_apply, map_smul, fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_apply,
    fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_apply, h,
    inhomogeneousManifoldCauchyRiemannLinearization_smul]
  -- `v` lies in `TangentSpace 𝓘(ℝ, ℂ) x`, which is `ℂ` only by definition, so `rw [smul_apply]`
  -- does not match it; the term `smul_apply` elaborates against the definition.
  exact smul_apply _ c v

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)] [FiniteDimensional ℝ E]

variable (G) in
/-- The operator at `x` is additive on sections of `f^*(TM, J)` that are differentiable at `x`
in the charts of the complex bundle. -/
theorem inhomogeneousLinearizedCauchyRiemannOperator_add (ν : Term)
    {ξ ξ' : Π x : S, (Jf).Fiber x} {x : S}
    (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G))
      (fun y ↦ TotalSpace.mk' G y (ξ y)) x)
    (hξ' : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G))
      (fun y ↦ TotalSpace.mk' G y (ξ' y)) x) :
    inhomogeneousLinearizedCauchyRiemannOperator f J ν (ξ + ξ') x =
      inhomogeneousLinearizedCauchyRiemannOperator f J ν ξ x +
        inhomogeneousLinearizedCauchyRiemannOperator f J ν ξ' x := by
  rw [inhomogeneousLinearizedCauchyRiemannOperator_def,
    inhomogeneousLinearizedCauchyRiemannOperator_def,
    inhomogeneousLinearizedCauchyRiemannOperator_def]
  exact J.pullback_fiberEquiv_symm_comp_add G ((f.contMDiff x).of_le (by simp)) _
    (inhomogeneousManifoldCauchyRiemannLinearization_add f J ν) hξ hξ'

omit [FiniteDimensional ℂ G] [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  [FiniteDimensional ℝ E] in
/-- For `ν = 0`, at a point where `f` is pseudoholomorphic, the operator is Tau Ceti's
linearized Cauchy–Riemann operator `TauCeti.linearizedCauchyRiemannOperator`. -/
theorem inhomogeneousLinearizedCauchyRiemannOperator_zero_eq_linearizedCauchyRiemannOperator
    (ξ : Π x : S, (Jf).Fiber x) {x : S}
    (hfx : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x) :
    inhomogeneousLinearizedCauchyRiemannOperator f J (0 : Term) ξ x =
      linearizedCauchyRiemannOperator f J ξ x := by
  refine ContinuousLinearMap.ext fun v ↦ ((Jf).fiberEquiv x).injective ?_
  rw [fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_apply,
    fiberEquiv_linearizedCauchyRiemannOperator_apply,
    inhomogeneousManifoldCauchyRiemannLinearization_zero_eq_normalized
      f J _ hfx]

variable (G) in
/-- **At a solution of the inhomogeneous equation the linearized operator is a real
Cauchy–Riemann operator** (McDuff–Salamon, Proposition 3.1.1 and Definition C.1.5). Let `ν` be at
least `C¹`, and let `∂bar_J f + ν(·, f)` vanish on all of `S`. Then the operator
`inhomogeneousLinearizedCauchyRiemannOperator f J ν` on the sections of `f^*(TM, J)` takes values
in `(0,1)`-forms, is additive on sections differentiable at a point, and satisfies the Leibniz
rule `D (g • ξ) = g • D ξ + (∂bar g) ⊗ ξ` for real functions `g` differentiable at that point.
McDuff–Salamon's proposition is the case of a pseudoholomorphic curve, `ν = 0`, which is Tau
Ceti's `TauCeti.isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator`; here `f` solves the
inhomogeneous equation and the operator has the extra term of `ν`. -/
theorem isRealCauchyRiemannOperator_inhomogeneousLinearizedCauchyRiemannOperator (hn : 1 ≤ n)
    (ν : Term)
    (hf : ∀ x, cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x +
      ν.val.tangentHom (x, f x) = 0) :
    IsRealCauchyRiemannOperator G (SmoothAlmostComplexStructure.ofComplexManifold ℂ S)
      (inhomogeneousLinearizedCauchyRiemannOperator f J ν) := by
  have hD : inhomogeneousLinearizedCauchyRiemannOperator f J ν = fun ξ x ↦
      (((Jf).fiberEquiv x).symm : V x →L[ℝ] (Jf).Fiber x).comp
        (inhomogeneousManifoldCauchyRiemannLinearization f J ν
          (fun y ↦ (Jf).fiberEquiv y (ξ y)) x) :=
    funext fun ξ ↦ funext (inhomogeneousLinearizedCauchyRiemannOperator_def f J ν ξ)
  rw [hD]
  refine J.isRealCauchyRiemannOperator_pullback_fiberEquiv_symm_comp G _
    (f.contMDiff.of_le (by simp)) _ (fun ξ x ↦ ?_)
    (inhomogeneousManifoldCauchyRiemannLinearization_add f J ν) fun hg hξ v ↦ ?_
  · -- The structure of the Riemann surface is multiplication by `i`.
    have h := isComplexAntilinear_inhomogeneousManifoldCauchyRiemannLinearization f J hn ν ξ (hf x)
    refine isComplexAntilinear_of_apply fun v ↦ ?_
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
      SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold_apply (E := ℂ) x v]
    exact h.apply v
  · rw [SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace]
    exact inhomogeneousManifoldCauchyRiemannLinearization_fun_smul f J ν hg hξ v

/-- `f^*(TM, J)` as a real vector bundle, by restriction of scalars. -/
local instance : VectorBundle ℝ G (Jf).Fiber := VectorBundle.restrictScalars ℝ ℂ G (Jf).Fiber

variable (G) in
/-- **At a solution of the inhomogeneous equation the linearized operator is smooth**
(McDuff–Salamon, Proposition 3.1.1). Let `ν` be smooth, and let `∂bar_J f + ν(·, f)` vanish on
all of `S`. Then `inhomogeneousLinearizedCauchyRiemannOperator f J ν` sends smooth sections of
`f^*(TM, J)`, a real vector bundle by restriction of scalars, to smooth `f^*(TM, J)`-valued
one-forms. McDuff–Salamon's proposition is the case of a pseudoholomorphic curve, `ν = 0`, which
is Tau Ceti's `TauCeti.contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator`; here `f`
solves the inhomogeneous equation and the operator has the extra term of `ν`. -/
theorem contMDiffCovariantDerivativeOn_inhomogeneousLinearizedCauchyRiemannOperator
    (ν : SmoothTerm)
    (hf : ∀ x, cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x +
      ν.val.tangentHom (x, f x) = 0) :
    ContMDiffCovariantDerivativeOn G ∞ (inhomogeneousLinearizedCauchyRiemannOperator f J ν)
      Set.univ where
  contMDiff {ξ} hξ := by
    have hJ (x : S) := J.contMDiffAt_pullbackComplexStructure (f.contMDiff x)
    -- Read in `f *ᵖ TM`, the section `ξ` is smooth, hence so is its linearization.
    have hL := contMDiff_inhomogeneousManifoldCauchyRiemannLinearization f J ν hf
      ((Jf).contMDiff_section_fiberEquiv G hJ
        ((contMDiffOn_univ.1 hξ).of_le (mod_cast le_self_add)))
    -- The identity of the fibres `f *ᵖ TM → f^*(TM, J)` is a smooth bundle map, so composing
    -- with it reads the linearization in the complex bundle without losing smoothness.
    have hI := (Jf).contMDiff_hom_fiberEquiv_symm G hJ
    simp only [inhomogeneousLinearizedCauchyRiemannOperator_def]
    exact fun x _ ↦ ((hI x).clm_bundle_comp (V₁ := TangentSpace 𝓘(ℝ, ℂ)) (hL x)).contMDiffWithinAt

end SymplecticGeometry

end
