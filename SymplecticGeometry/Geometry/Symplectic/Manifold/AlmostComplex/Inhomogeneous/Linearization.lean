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
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback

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
Away from solutions its value depends on the charts.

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
* `inhomogeneousLinearizedCauchyRiemannOperator_add` adapts the additivity step of
  `TauCeti.isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator`;
* the vanishing of the coordinate Cauchy–Riemann operator at a pseudoholomorphic point is read off
  as in `TauCeti.isComplexAntilinear_normalizedManifoldCauchyRiemannLinearization`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Proposition 3.1.1 and Section 8.1.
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

end SymplecticGeometry

end
