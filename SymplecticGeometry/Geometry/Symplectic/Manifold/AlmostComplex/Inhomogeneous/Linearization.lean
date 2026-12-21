/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.AntilinearOneForm
public import SymplecticGeometry.Geometry.Symplectic.JHolomorphic.Linearization
public import TauCeti.Geometry.Manifold.ExtChartAt.ExtendTrans
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Chart
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
import SymplecticGeometry.Geometry.Symplectic.Manifold.CauchyRiemann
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
  `i` to `-J` of that value (`SymplecticGeometry.antilinearOneForm`).

The derivative of `∂bar_J` is taken with `normalizedCauchyRiemannDeriv`, not with Tau Ceti's
`TauCeti.normalizedCauchyRiemannLinearization`: the two differ by `½ dJ(ξ) ∘ CR(f)`, which
vanishes only where `f` is pseudoholomorphic, and at a solution of the inhomogeneous equation
with `ν ≠ 0` this term is needed. For `ν = 0`, at a point where `f` is pseudoholomorphic, the
operator is Tau Ceti's `TauCeti.linearizedCauchyRiemannOperator`
(`inhomogeneousLinearizedCauchyRiemannOperator_zero_eq_linearizedCauchyRiemannOperator`).
Away from solutions its value depends on the charts. Where `∂bar_J f + ν(·, f)` vanishes on all
of `S`, the operator is a real Cauchy–Riemann operator
(`isRealCauchyRiemannOperator_inhomogeneousLinearizedCauchyRiemannOperator`): at such a point the
complex linear parts of the term with `dJ(ξ)` and of the derivative of `ν(x, ·)` cancel.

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
* `inhomogeneousLinearizedCauchyRiemannOperator_add` and
  `isRealCauchyRiemannOperator_inhomogeneousLinearizedCauchyRiemannOperator` adapt
  `TauCeti.isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator`, the former its
  additivity step;
* `inhomogeneousManifoldCauchyRiemannLinearization_fun_smul` adapts
  `TauCeti.normalizedManifoldCauchyRiemannLinearization_fun_smul`;
* `isComplexAntilinear_inhomogeneousManifoldCauchyRiemannLinearization` adapts
  `TauCeti.isComplexAntilinear_normalizedManifoldCauchyRiemannLinearization`, from which the
  reading of the coordinate Cauchy–Riemann operator at a pseudoholomorphic point is also taken.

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
one-forms on `ℂ`, where `η` is Tau Ceti's `InhomogeneousTerm.chartTerm`. This sum, with values
in the model space `E`, is carried to the fibre of `f *ᵖ TM` at `x` by the inverse of the
preferred trivialization at `x`, which is the identity of `E`
(`inhomogeneousManifoldCauchyRiemannLinearization_apply`). -/
def inhomogeneousManifoldCauchyRiemannLinearization (ν : Term) (ξ : ∀ y : S, V y) (x : S) :
    ℂ →L[ℝ] V x :=
  (trivializationAt E V x).symmL ℝ x ∘L
    (normalizedCauchyRiemannDeriv j (J.inChart (f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
        (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
        (extChartAt 𝓘(ℝ, ℂ) x x) +
      fderiv ℝ (fun y ↦ antilinearOneForm (J.inChart (f x) y) ((2⁻¹ : ℝ) •
          ν.chartTerm (chartAt ℂ x) ((chartAt H (f x)).extendTrans I (Homeomorph.refl E))
            (extChartAt 𝓘(ℝ, ℂ) x x) y))
        (extChartAt I (f x) (f x)) (Manifold.sectionCoord ℝ (F := E) f ξ (f x) x))

/-- The definition of `inhomogeneousManifoldCauchyRiemannLinearization`. -/
theorem inhomogeneousManifoldCauchyRiemannLinearization_def (ν : Term) (ξ : ∀ y : S, V y)
    (x : S) :
    inhomogeneousManifoldCauchyRiemannLinearization f J ν ξ x =
      (trivializationAt E V x).symmL ℝ x ∘L
        (normalizedCauchyRiemannDeriv j (J.inChart (f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
            (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
            (extChartAt 𝓘(ℝ, ℂ) x x) +
          fderiv ℝ (fun y ↦ antilinearOneForm (J.inChart (f x) y) ((2⁻¹ : ℝ) •
              ν.chartTerm (chartAt ℂ x) ((chartAt H (f x)).extendTrans I (Homeomorph.refl E))
                (extChartAt 𝓘(ℝ, ℂ) x x) y))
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
          fderiv ℝ (fun y ↦ antilinearOneForm (J.inChart (f x) y) ((2⁻¹ : ℝ) •
              ν.chartTerm (chartAt ℂ x) ((chartAt H (f x)).extendTrans I (Homeomorph.refl E))
                (extChartAt 𝓘(ℝ, ℂ) x x) y))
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
      fderiv ℝ (fun y ↦ antilinearOneForm (J.inChart (f x) y) ((2⁻¹ : ℝ) •
          (0 : Term).chartTerm (chartAt ℂ x)
            ((chartAt H (f x)).extendTrans I (Homeomorph.refl E)) (extChartAt 𝓘(ℝ, ℂ) x x) y))
        (extChartAt I (f x) (f x)) (Manifold.sectionCoord ℝ (F := E) f ξ (f x) x) =
      normalizedCauchyRiemannLinearization j (J.inChart (f x))
        (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
        (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
        (extChartAt 𝓘(ℝ, ℂ) x x) := by
    rw [normalizedCauchyRiemannDeriv_eq_normalizedCauchyRiemannLinearization hhol,
      InhomogeneousTerm.chartTerm_zero]
    simp
  ext v
  rw [inhomogeneousManifoldCauchyRiemannLinearization_apply,
    normalizedManifoldCauchyRiemannLinearization_apply, hE]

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
  have hf : ContMDiffAt 𝓘(ℝ, ℂ) I 1 f x := (f.contMDiff x).of_le (by simp)
  have hsum : (fun y ↦ (Jf).fiberEquiv y ((ξ + ξ') y)) =
      (fun y ↦ (Jf).fiberEquiv y (ξ y)) + fun y ↦ (Jf).fiberEquiv y (ξ' y) :=
    funext fun y ↦ map_add _ _ _
  refine ContinuousLinearMap.ext fun v ↦ ((Jf).fiberEquiv x).injective ?_
  rw [add_apply, map_add, fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_apply,
    fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_apply,
    fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_apply, hsum,
    inhomogeneousManifoldCauchyRiemannLinearization_add f J ν
      (J.mdifferentiableAt_pullbackComplexStructure_section_fiberEquiv G hf hξ)
      (J.mdifferentiableAt_pullbackComplexStructure_section_fiberEquiv G hf hξ')]
  -- `v` lies in `TangentSpace 𝓘(ℝ, ℂ) x`, which is `ℂ` only by definition, so `rw [add_apply]`
  -- does not match it; the term `add_apply` elaborates against the definition.
  exact add_apply _ _ v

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


omit [FiniteDimensional ℝ E] in
/-- **Leibniz rule.** For a real function `g` and a section `ξ` of `f *ᵖ TM`, both differentiable
at `x`, the linearization of `y ↦ g y • ξ y` at `x` exceeds `g x` times that of `ξ` by half of `J`
applied to `v ↦ dg (i v) • ξ x - dg v • J ξ x`, as for Tau Ceti's linearization
(`TauCeti.normalizedManifoldCauchyRiemannLinearization_fun_smul`): the term of `ν` depends on the
section only through its value at `x`. -/
theorem inhomogeneousManifoldCauchyRiemannLinearization_fun_smul (ν : Term) {g : S → ℝ}
    {ξ : ∀ y : S, V y} {x : S} (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g x)
    (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y)) x) (v : ℂ) :
    inhomogeneousManifoldCauchyRiemannLinearization f J ν (fun y ↦ g y • ξ y) x v -
        g x • inhomogeneousManifoldCauchyRiemannLinearization f J ν ξ x v =
      (2⁻¹ : ℝ) • (J.toEndomorphism (f x) (mvfderiv 𝓘(ℝ, ℂ) g x (Complex.I * v) • ξ x) -
        J.toEndomorphism (f x) (mvfderiv 𝓘(ℝ, ℂ) g x v • J.toEndomorphism (f x) (ξ x))) := by
  have hdξ : DifferentiableAt ℝ (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘
      (extChartAt 𝓘(ℝ, ℂ) x).symm) (extChartAt 𝓘(ℝ, ℂ) x x) :=
    (Manifold.mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback f.toContinuousMap hξ
      ).differentiableAt_comp_extChartAt_symm
  have hsec : Manifold.sectionCoord ℝ (F := E) f (fun y ↦ g y • ξ y) (f x) =
      fun y ↦ g y • Manifold.sectionCoord ℝ (F := E) f ξ (f x) y :=
    funext fun y ↦ congrFun (Manifold.sectionCoord_fun_smul (𝕜 := ℝ) (F := E) (f : S → M) ξ g
      (f x)) y
  have hsec' : Manifold.sectionCoord ℝ (F := E) f (fun y ↦ g y • ξ y) (f x) ∘
      (extChartAt 𝓘(ℝ, ℂ) x).symm = fun z ↦ (g ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) z •
        (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) z := by
    rw [hsec]
    rfl
  have hξx : Manifold.sectionCoord ℝ (F := E) f ξ (f x) x = ξ x :=
    (Manifold.sectionCoord_apply (𝕜 := ℝ) (F := E) (f : S → M) ξ (f x) x).trans
      (Manifold.continuousLinearMapAt_trivializationAt_self (f x) (ξ x))
  have hwx : writtenInExtChartAt 𝓘(ℝ, ℂ) I x f (extChartAt 𝓘(ℝ, ℂ) x x) =
      extChartAt I (f x) (f x) := writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  rw [inhomogeneousManifoldCauchyRiemannLinearization_apply,
    inhomogeneousManifoldCauchyRiemannLinearization_apply, hsec', hsec, add_apply, add_apply,
    normalizedCauchyRiemannDeriv_fun_smul _ _ _ _ _ _ _ hg.differentiableAt_comp_extChartAt_symm
      hdξ, ← mvfderiv_eq_fderiv_comp_extChartAt_symm]
  simp only [Function.comp_apply, extChartAt_to_inv, lsmul_apply, smul_eq_mul, map_smul,
    smul_apply]
  rw [hwx, SmoothAlmostComplexStructure.inChart_extChartAt_self, hξx]
  -- The values lie in `E`, in the fibre of `f *ᵖ TM` and in the tangent space at `f x`, which
  -- agree only by definition, so the algebra is done in one type.
  have key (T : E →L[ℝ] E) (N D p q : E) (c a b : ℝ) :
      c • N + (2⁻¹ : ℝ) • T (a • p - b • q) + c • D - c • (N + D) =
        (2⁻¹ : ℝ) • (T (a • p) - b • T q) := by
    rw [map_sub, map_smul, map_smul]
    module
  exact key _ _ _ _ _ _ _ _

omit [FiniteDimensional ℝ E] in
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
  set z₀ := extChartAt 𝓘(ℝ, ℂ) x x with hz₀
  set y₀ := extChartAt I (f x) (f x)
  set η : E → E := fun y ↦ ν.chartTerm (chartAt ℂ x)
    ((chartAt H (f x)).extendTrans I (Homeomorph.refl E)) z₀ y with hη
  set B : E → ℂ →L[ℝ] E := fun y ↦ antilinearOneForm (J.inChart (f x) y) ((2⁻¹ : ℝ) • η y)
    with hB
  have hwx : writtenInExtChartAt 𝓘(ℝ, ℂ) I x f z₀ = y₀ :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  have hj (v : ℂ) : j (j v) = -v := by simp [← mul_assoc]
  have htgt : (extChartAt I (f x)).target ∈ 𝓝 y₀ := extChartAt_target_mem_nhds (f x)
  have hJ : ∀ᶠ y in 𝓝 y₀, ∀ v, J.inChart (f x) y (J.inChart (f x) y v) = -v :=
    Filter.mem_of_superset htgt fun y hy v ↦ J.inChart_inChart (f x) hy v
  have hJd : DifferentiableAt ℝ (J.inChart (f x)) y₀ :=
    (J.contDiffAt_inChart (f x) (mem_extChartAt_target (f x))).differentiableAt (by simp)
  have hz₀t : z₀ ∈ (chartAt ℂ x).target := by simp [hz₀]
  have hηc : ContDiffAt ℝ 1 η y₀ :=
    (((ν.contDiffOn_chartTerm_chartAt x (f x)).comp (contDiffOn_const.prodMk contDiffOn_id)
      fun y hy ↦ ⟨hz₀t, hy⟩).contDiffAt htgt).of_le (mod_cast hn)
  have hBd : DifferentiableAt ℝ B y₀ := by
    have he := hηc.const_smul (2⁻¹ : ℝ)
    have hJ1 : ContDiffAt ℝ 1 (J.inChart (f x)) y₀ :=
      (J.contDiffAt_inChart (f x) (mem_extChartAt_target (f x))).of_le (by simp)
    refine (((contDiffAt_const (c := Complex.reCLM)).smulRight he).sub
      ((contDiffAt_const (c := Complex.imCLM)).smulRight (hJ1.clm_apply he))).differentiableAt
      one_ne_zero |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    exact antilinearOneForm_def _ _
  have hBa : ∀ᶠ y in 𝓝 y₀, ∀ v, B y (j v) = -J.inChart (f x) y (B y v) :=
    Filter.mem_of_superset htgt fun y hy v ↦
      (isComplexAntilinear_antilinearOneForm (J.inChart_comp_inChart (f x) hy)
        ((2⁻¹ : ℝ) • η y)).apply v
  -- `∂bar_J f`, `ν` and `J` at `(x, f x)`, as maps between the model spaces.
  obtain ⟨ν₀, hν₀⟩ : ∃ L : ℂ →L[ℝ] E, L = ν.val.tangentHom (x, f x) := ⟨_, rfl⟩
  obtain ⟨S₀, hS₀⟩ : ∃ L : ℂ →L[ℝ] E,
      L = cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x :=
    ⟨_, rfl⟩
  obtain ⟨J₀, hJ₀⟩ : ∃ T : E →L[ℝ] E, T = J.toEndomorphism (f x) := ⟨_, rfl⟩
  have hfx' : S₀ + ν₀ = 0 := by
    rw [hS₀, hν₀]
    exact hfx
  have hJc₀ : J.inChart (f x) y₀ = J₀ := by
    rw [hJ₀]
    exact SmoothAlmostComplexStructure.inChart_extChartAt_self J (f x)
  have hBν : B y₀ = ν₀ := by
    have hx : (chartAt ℂ x).symm z₀ = x := by simp [hz₀]
    have hy : (extChartAt I (f x)).symm y₀ = f x := extChartAt_to_inv (f x)
    have h := ν.chartTerm_chartAt x (f x) hz₀t (mem_extChartAt_target (f x))
    rw [hx, hy] at h
    have h2 : (2⁻¹ : ℝ) • η y₀ = ν₀ 1 := by
      rw [hη]
      beta_reduce
      rw [h, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, hν₀]
      exact (congrArg (fun L ↦ L 1) (Manifold.inCoordinates_tangentSpace_self (I := 𝓘(ℝ, ℂ))
        x (f x) (ν.val (x, f x)))).trans (DomainDependentHomSection.tangentHom_apply _ _ _).symm
    have ha : IsComplexAntilinear (j : ℂ →L[ℝ] ℂ).toLinearMap J₀.toLinearMap ν₀.toLinearMap := by
      have h := ν.tangentHom_isComplexAntilinear (x, f x)
      simp only [SmoothAlmostComplexStructure.toContMDiff_almostComplexStructureAt,
        ContMDiffAlmostComplexStructureFamily.freeze_const] at h
      refine isComplexAntilinear_of_apply fun w ↦ ?_
      have hw := h.apply w
      simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
        ContinuousLinearMap.coe_coe,
        SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold_apply] at hw
      simp only [hν₀, hJ₀, ContinuousLinearMap.coe_coe, lsmul_apply, smul_eq_mul]
      exact hw
    rw [hB]
    beta_reduce
    rw [h2, hJc₀]
    exact (eq_antilinearOneForm ha).symm
  have hu : (2⁻¹ : ℝ) • (J.inChart (f x) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f z₀)).comp
      (cauchyRiemannOperator j (J.inChart (f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f) z₀) +
      B (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f z₀) = 0 := by
    have hCR : cauchyRiemannOperator j (J.inChart (f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f) z₀ =
        (-2 : ℝ) • J₀.comp S₀ := by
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
    rw [hCR, hwx, hBν, hJc₀, comp_smul, ← comp_assoc, hJJ, neg_comp, id_comp, ← hfx']
    module
  have hD := isComplexAntilinear_inhomogeneousCauchyRiemannDeriv (ν := fun _ ↦ B)
    (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) hj
    (by rwa [hwx]) (by rwa [hwx]) (by rwa [hwx]) (by rwa [hwx]) hu
  rw [hwx, SmoothAlmostComplexStructure.inChart_extChartAt_self] at hD
  have hsx : (extChartAt 𝓘(ℝ, ℂ) x).symm z₀ = x := extChartAt_to_inv x
  have key (v : ℂ) : inhomogeneousManifoldCauchyRiemannLinearization f J ν ξ x (j v) =
      -J.toEndomorphism (f x) (inhomogeneousManifoldCauchyRiemannLinearization f J ν ξ x v) := by
    have h := hD.apply v
    simp only [ContinuousLinearMap.coe_coe, inhomogeneousCauchyRiemannDeriv_apply, hwx,
      Function.comp_apply, hsx] at h
    rw [inhomogeneousManifoldCauchyRiemannLinearization_apply,
      inhomogeneousManifoldCauchyRiemannLinearization_apply]
    exact h
  exact isComplexAntilinear_of_apply key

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
  -- A section of `f^*(TM, J)` differentiable in its complex charts is differentiable in `f *ᵖ TM`.
  have hdiff {ξ : Π x : S, (Jf).Fiber x} {x : S}
      (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G))
        (fun y ↦ TotalSpace.mk' G y (ξ y)) x) :=
    J.mdifferentiableAt_pullbackComplexStructure_section_fiberEquiv G
      ((f.contMDiff x).of_le (by simp)) hξ
  refine ⟨fun ξ x ↦ ?_, fun {ξ ξ' x} hξ hξ' ↦
    inhomogeneousLinearizedCauchyRiemannOperator_add f J G ν hξ hξ', fun {ξ g x} hξ hg ↦ ?_⟩
  · -- `D ξ (i v) = -J (D ξ v)` is the antilinearity of the linearization at `x`.
    rw [SmoothAlmostComplexStructure.isZeroOneForm_iff]
    intro v
    have h (w : ℂ) := (isComplexAntilinear_inhomogeneousManifoldCauchyRiemannLinearization f J hn
      ν (fun y ↦ (Jf).fiberEquiv y (ξ y)) (hf x)).apply w
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h
    apply ((Jf).fiberEquiv x).injective
    rw [map_neg, (Jf).fiberEquiv_I_smul,
      fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_apply,
      fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_apply]
    simp only [SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace,
      SmoothAlmostComplexStructure.pullbackComplexStructure_apply]
    exact h v
  · -- Both sides are `g x • D ξ v + ½ (dg v • ξ x + dg (i v) • J ξ x)`, since `J² = -1`.
    have hsmul : (fun y ↦ (Jf).fiberEquiv y ((g • ξ) y)) =
        fun y ↦ g y • (Jf).fiberEquiv y (ξ y) :=
      funext fun y ↦ by rw [Pi.smul_apply', map_smul]
    refine ContinuousLinearMap.ext fun v ↦ ((Jf).fiberEquiv x).injective ?_
    have hL := inhomogeneousManifoldCauchyRiemannLinearization_fun_smul f J ν hg (hdiff hξ) v
    rw [← SmoothAlmostComplexStructure.pullbackComplexStructure_apply J f x] at hL
    simp only [add_apply, smul_apply, map_add, map_smul,
      fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_apply,
      Bundle.ContinuousComplexStructure.fiberEquiv_dbarSMulRight_apply, hsmul,
      SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace]
    rw [← sub_eq_iff_eq_add', hL]
    -- With `T = J (f x)` acting on the fibre of `f *ᵖ TM`, the two sides are
    -- `½ (T (b • u) - T (a • T u))` and `½ (a • u + b • T u)`, which agree since `T² = -1`.
    have key (T : V x →L[ℝ] V x) (hT : ∀ u, T (T u) = -u) (a b : ℝ) (u : V x) :
        (2⁻¹ : ℝ) • (T (b • u) - T (a • T u)) = (2⁻¹ : ℝ) • (a • u + b • T u) := by
      rw [map_smul, map_smul, hT]
      module
    exact key _ ((Jf).apply_apply x) _ _ _

end SymplecticGeometry

end
