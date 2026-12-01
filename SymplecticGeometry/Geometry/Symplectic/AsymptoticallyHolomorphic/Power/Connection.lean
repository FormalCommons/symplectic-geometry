/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.CircleConnection
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Basic
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.LocalSection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative
import all TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative
public import TauCeti.Geometry.Manifold.FiberBundle.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import SymplecticGeometry.Topology.FiberBundle.Associated.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.MomentMap
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.Complexification
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.OfLocal
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic

/-!
# The connection on the powers of a principal circle bundle

Let `P → B` be a smooth principal `Circle`-bundle and `α` a real `1`-form on its total space, in
practice a connection form (`SymplecticGeometry.IsCircleConnectionForm α`, which takes the value
`1` on the fundamental field of `circleLieGenerator`). For an integer `k`, this file defines the
connection `D_k = d + i k α` on the complex line bundle `PowerBundle P k = P ×_{Circle} ℂ` of
weight `k` (`Power/Basic.lean`), as a Mathlib `CovariantDerivative` on its underlying real vector
bundle.

The connection `D_k` is Tau Ceti's covariant derivative
`TauCeti.AssociatedBundle.covariantDerivative A` on the associated bundle, for the form
`A = α ξ₀` with values in the Lie algebra of `Circle`, where `ξ₀ = circleLieGenerator`
(`SymplecticGeometry.powerConnection_def`). Tau Ceti builds it point by point. For a point `x` of
the base, write `σ_x = TauCeti.PrincipalBundle.localSection Circle P x` for the preferred local
section of `P` at `x`: `σ_x y` is the point of `P y` with fibre coordinate `1` in the preferred
trivialization of `P` at `x`. Forms are pulled back along Tau Ceti's
`TauCeti.PrincipalBundle.preferredSection Circle P x`, which is `σ_x` read in the charted total
space over the base set of that trivialization. At `x`, Tau Ceti's covariant derivative is the
flat derivative of the preferred frame of `PowerBundle P k` at `x`
(`TauCeti.Manifold.frameCovariantDerivative`, for a real basis of the model fibre) plus the
infinitesimal action of `(σ_x^* A)_x` on the fibre. The infinitesimal action of `r ξ₀` on the
model fibre of weight `k` is multiplication by `i k r`
(`SymplecticGeometry.PowerModel.fundamentalLinearMap_smul_circleLieGenerator`), so that term is
the endomorphism-valued one-form `SymplecticGeometry.powerConnectionForm`,
`v ↦ (i k (σ_x^* α) v) • ·` (`SymplecticGeometry.powerConnection_apply`). This reads Tau Ceti's
definition, which only its private lemmas `TauCeti.AssociatedBundle.covariantDerivative_apply`,
`TauCeti.AssociatedBundle.connectionTerm_apply_apply` and
`TauCeti.AssociatedBundle.localPotential_apply` state, so the file imports all of Tau Ceti's
file. None of this uses a property of `α`.

By `TauCeti.AssociatedBundle.trivializationAt_mk_localSection` the preferred trivialization of
`PowerBundle P k` at `x` reads `[σ_x y, z]` as `z`. So on a section that reads `[σ_x, f]` near
`x`, with `f` differentiable at `x`, `D_k` is given at `x` by the local formula in the preferred
frame (`SymplecticGeometry.powerConnection_apply_trivializationAt`), for every `α`. When `α` is a
connection form, so is `A` (`SymplecticGeometry.isConnectionForm_mapCoeff_iff`), and Tau Ceti's
`TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk` gives the formula
`[σ x, df + i k (σ^* α) f]` along every local section `σ` of `P`
(`SymplecticGeometry.powerConnection_apply_frame`).

For a connection form `α`, `D_k` is smooth
(`SymplecticGeometry.contMDiffCovariantDerivative_powerConnection`). Its value at `x` is read in
the frame at `x`, so smoothness near `x` needs the formula in other frames: by the formula in
every local section, at each point of the base set of the preferred trivialization at `b`, `D_k`
agrees on differentiable sections with the flat derivative of the frame at `b` plus
`powerConnectionForm α k b`
(`SymplecticGeometry.powerConnection_eq_frameCovariantDerivative_add`).
That operator is smooth there: Tau Ceti's flat derivative of a frame is
(`TauCeti.Manifold.contMDiffCovariantDerivativeOn_frameCovariantDerivative`), and so is the
one-form `powerConnectionForm α k b` (`SymplecticGeometry.contMDiffOn_powerConnectionForm`),
the flip of `v ↦ k (σ_b^* α)(v) • i`, which is the product of a smooth form and
the smooth field of multiplication by `i` (`ContMDiffWithinAt.clm_bundle_smulRight`,
`TauCeti.contMDiff_smulIEquiv_bundle`), as in the proof of Tau Ceti's
`CovariantDerivative.contMDiffCovariantDerivative_addOneForm_smulRightOneForm`. Their sum is
smooth by `ContMDiffCovariantDerivativeOn.add_one_form`, and `D_k` agrees with it on that set,
so `CovariantDerivative.contMDiffCovariantDerivative_of_forall_mem_nhds` gives the smoothness of
`D_k`.

Near a point `x`, every section of `PowerBundle P k` reads `[σ_x, f]`, with `f` its coordinate in
the preferred trivialization at `x`
(`TauCeti.AssociatedBundle.eventually_eq_mk_localSection_trivializationAt`), so the local formula
in the preferred frame gives the two properties of `D_k` that the Cauchy–Riemann theory uses. It
commutes with multiplication by complex constants, as `i ⋅ (i k a) = (i k a) ⋅ i`. It preserves
the real part of the Hermitian metric, since `[σ_x, f]` and `[σ_x, g]` have inner product
`⟪f, g⟫` (`TauCeti.AssociatedBundle.inner_mk`) and `i k (σ_x^* α)` is skew-Hermitian. The proof of
metric compatibility follows Tau Ceti's
`TauCeti.isMetricCompatible_exactPrequantumConnection`, the same statement for the connection
`d + i θ / ℏ` on the trivial line bundle, read in the preferred frame.

The curvature of `D_k`, with Tau Ceti's `CovariantDerivative.curvatureOperator`
(`R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]`), is computed in a local section `σ` of `P`: by the
local formula, `D_k` on sections `[σ, f]` is `d + i k A` with `A = σ^* α`, so the second
derivatives of `f` cancel against `df [X, Y]` (`TauCeti.mvfderiv_mlieBracket`), the terms in
`A ∧ A` cancel since `A` is scalar, and `i k d A` remains (`TauCeti.mextDeriv_apply_one`). Near any
point, `d A` is the curvature `F_α` of `α`
(`SymplecticGeometry.IsCircleConnectionForm.curvature_apply_eq_mextDeriv_mpullback`), so the
curvature of `D_k` is multiplication by `i k F_α`.

No statement here takes `[∀ b, Nonempty (P b)]` as a hypothesis: the fibres of a principal
`Circle`-bundle are nonempty, as `Circle` is (`TauCeti.nonempty_fiber_of_nonempty Circle P`), and
the proofs that need the instance, for instance to use `localSection`, get it from there. The
statements that mention `localSection` give it the instance with
`haveI := TauCeti.nonempty_fiber_of_nonempty Circle P`; a caller that has its own instance can still
use them, since any two proofs of `Nonempty (P b)` are equal.

## Main definitions

* `SymplecticGeometry.powerConnectionForm α k b`: the one-form `v ↦ (i k (σ_b^* α) v) • ·`.
* `SymplecticGeometry.powerConnection α k`: the connection `D_k` on `PowerBundle P k`, Tau Ceti's
  covariant derivative induced by `α ξ₀`.

## Main results

* `SymplecticGeometry.powerConnection_apply`: at `x`, `D_k` is the flat derivative of the
  preferred frame at `x` plus `powerConnectionForm α k x`.
* `SymplecticGeometry.powerConnection_apply_trivializationAt`: if a section reads `[σ_x, f]` near
  `x`, with `f` differentiable at `x`, its derivative at `x` is
  `[σ_x x, df_x + i k (σ_x^* α)_x f(x)]`.
* `SymplecticGeometry.powerConnection_apply_of_mdifferentiableAt`: the same formula for a section
  differentiable at `x`, with `f` its coordinate in the preferred trivialization at `x`.
* `SymplecticGeometry.powerConnection_neg`: `D_k (-s) = -D_k s`, for every section `s`.
* `SymplecticGeometry.christoffelForm_powerConnection`: the Christoffel form of `D_k` in the
  preferred trivialization at `x` is `powerConnectionForm α k x x`.
* `SymplecticGeometry.contMDiffOn_powerConnectionForm`: the one-form `powerConnectionForm α k b`
  is smooth over the base set of the preferred trivialization of `P` at `b`.
* `SymplecticGeometry.contMDiffCovariantDerivative_powerConnection`: for a connection form `α`,
  `D_k` sends smooth sections to smooth one-forms.
* `SymplecticGeometry.powerConnection_apply_frame`: for a connection form `α` and a local section
  `σ` of `P` differentiable at `x`, the derivative at `x` of a section reading `[σ, f]` near `x`,
  with `f` differentiable at `x`, is `[σ x, df_x + i k (σ^* α)_x f(x)]`.
* `SymplecticGeometry.powerConnection_const_smul`,
  `SymplecticGeometry.isComplexLinearOperator_powerConnection`: `D_k` is complex linear, in the
  form of Tau Ceti's `TauCeti.IsComplexLinearOperator` and of the hypothesis of
  `IsCovariantDerivativeOn.isComplexLinearOperator_zeroOnePart`.
* `SymplecticGeometry.isMetricCompatible_powerConnection`: `D_k` is compatible with the metric of
  `PowerBundle P k` (Mathlib's `CovariantDerivative.IsMetricCompatible`).
* `SymplecticGeometry.curvatureOperator_powerConnection_of_frame`: in a local section `σ` of `P`,
  smooth on an open set, the curvature of `D_k` is multiplication by `i k d (σ^* α)`.
* `SymplecticGeometry.curvatureOperator_powerConnection`: the curvature of `D_k` is
  multiplication by `i k F_α`, where `F_α = hα.curvature`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
  (the connections on the powers of the prequantum line bundle).
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, volume I, Chapter II, §7
  (covariant differentiation in associated vector bundles).
-/

public section

noncomputable section

open Bundle Manifold TauCeti TauCeti.Manifold TauCeti.PrincipalBundle
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]

variable (α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1) (k : ℤ)

/-- The one-form `v ↦ (i k (σ_b^* α)_x v) • ·` with values in the endomorphisms of the fibre
of `PowerBundle P k` at `x`, where `σ_b = localSection Circle P b` is the preferred local section
of `P` at `b`, the point of fibre coordinate `1` in the preferred trivialization of `P` at `b`. -/
def powerConnectionForm (b x : B) :
    PowerBundle P k x →L[ℝ] TangentSpace IB x →L[ℝ] PowerBundle P k x :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℂ (TangentSpace IB x) (PowerBundle P k x)
    ((Complex.I * k) • Complex.ofRealCLM.comp
      ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace IB x) ℝ (0 : Fin 1)).symm
        (TauCeti.mpullback IB (IB.prod (𝓡 1)) (preferredSection Circle P b) α.val x)))

/-- `powerConnectionForm α k b x w` sends `v` to `(i k (σ_b^* α)_x v) • w`. -/
@[simp]
theorem powerConnectionForm_apply (b x : B) (w : PowerBundle P k x) (v : TangentSpace IB x) :
    powerConnectionForm α k b x w v =
      (Complex.I * k * (TauCeti.mpullback IB (IB.prod (𝓡 1))
        (preferredSection Circle P b) α.val x ![v] : ℝ)) • w := by
  simp [powerConnectionForm]

/-- The covariant derivative `D_k` on `PowerBundle P k` defined by a real `1`-form `α`: Tau Ceti's
covariant derivative `TauCeti.AssociatedBundle.covariantDerivative` on the associated bundle, for
the form `α ξ₀` with values in the Lie algebra of `Circle`, where `ξ₀ = circleLieGenerator`. For
every `α`, at each point `x` it is the operator `d + i k σ_x^* α` read in the preferred frame at
`x`, where `σ_x` is the preferred local section of `P` at `x`
(`SymplecticGeometry.powerConnection_apply_trivializationAt`). When `α` is a connection form, it
has this form in every local section of `P` (`SymplecticGeometry.powerConnection_apply_frame`). -/
def powerConnection : CovariantDerivative IB (PowerModel k) (PowerBundle P k) :=
  AssociatedBundle.covariantDerivative
    (SmoothForm.mapCoeff (ContinuousLinearMap.toSpanSingleton ℝ
      (M₁ := EuclideanSpace ℝ (Fin 1)) circleLieGenerator) α)

/-- `D_k` is Tau Ceti's covariant derivative on the associated bundle for the form `α ξ₀`, where
`ξ₀ = circleLieGenerator`. -/
theorem powerConnection_def :
    powerConnection α k = AssociatedBundle.covariantDerivative
      (SmoothForm.mapCoeff (ContinuousLinearMap.toSpanSingleton ℝ
        (M₁ := EuclideanSpace ℝ (Fin 1)) circleLieGenerator) α) :=
  (rfl)

/-- At `x`, `D_k` is the flat derivative of the preferred frame of `PowerBundle P k` at `x` plus
`powerConnectionForm α k x`. -/
theorem powerConnection_apply (s : Π x, PowerBundle P k x) (x : B) :
    powerConnection α k s x =
      frameCovariantDerivative IB (Module.finBasis ℝ (PowerModel k))
          (trivializationAt (PowerModel k) (PowerBundle P k) x) s x +
        powerConnectionForm α k x x (s x) := by
  -- The fibres of `P` are nonempty, as `Circle` is; the frame computation below uses it.
  have := nonempty_fiber_of_nonempty Circle P
  set e := trivializationAt (PowerModel k) (PowerBundle P k) x
  have hx := mem_baseSet_trivializationAt Circle P x
  have hxe : x ∈ e.baseSet := by rwa [AssociatedBundle.baseSet_trivializationAt]
  rw [powerConnection_def, AssociatedBundle.covariantDerivative_apply]
  congr 1
  ext v
  rw [AssociatedBundle.connectionTerm_apply_apply, AssociatedBundle.localPotential_apply,
    SmoothForm.coe_mapCoeff, TauCeti.mpullback_mapCoeff,
    RoughForm.mapCoeff_apply, toSpanSingleton_circleLieGenerator_apply,
    PowerModel.fundamentalLinearMap_smul_circleLieGenerator, powerConnectionForm_apply]
  -- At `x`, `e` reads `[σ_x x, z]` as `z`, so it commutes with complex scalars.
  rw [Trivialization.symmL_apply _ hxe, Trivialization.continuousLinearMapAt_apply,
    Trivialization.coe_linearMapAt_of_mem _ hxe, AssociatedBundle.trivializationAt_symm_eq_mk hx,
    AssociatedBundle.mk_smul_scalar, ← AssociatedBundle.trivializationAt_symm_eq_mk hx,
    e.symm_apply_apply_mk hxe]

/-- `D_k` commutes with negation, on every section: the flat derivative of the preferred frame
negates the derivatives of the coefficients, which needs no differentiability. -/
@[simp]
theorem powerConnection_neg (s : Π x, PowerBundle P k x) (x : B) :
    powerConnection α k (-s) x = -powerConnection α k s x := by
  ext v
  simp only [powerConnection_apply, add_apply, neg_apply,
    frameCovariantDerivative_apply, powerConnectionForm_apply, Pi.neg_apply, map_neg,
    mvfderiv_neg, neg_smul, Finset.sum_neg_distrib, neg_add]

/-- **The connection of the frame at `b`.** Let `x` lie in the base set of the preferred
trivialization of `P` at `b`. If a section `s` of `PowerBundle P k` reads `[σ_b, f]` near `x`,
where `σ_b` is the preferred local section of `P` at `b`, and `f` is differentiable at `x`, then
the flat derivative of the preferred frame of `PowerBundle P k` at `b`, plus
`powerConnectionForm α k b`, sends `s` at `x` to `[σ_b x, df_x + i k (σ_b^* α)_x f(x)]`. -/
theorem frameCovariantDerivative_add_powerConnectionForm_apply_of_eventuallyEq_mk {b x : B}
    (hx : x ∈ (trivializationAt Circle P b).baseSet) {s : Π x, PowerBundle P k x}
    {f : B → PowerModel k} (hf : MDifferentiableAt IB 𝓘(ℝ, PowerModel k) f x)
    (hs : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ᶠ y in 𝓝 x, s y = AssociatedBundle.mk Circle (localSection Circle P b y) (f y))
    (v : TangentSpace IB x) :
    (frameCovariantDerivative IB (Module.finBasis ℝ (PowerModel k))
        (trivializationAt (PowerModel k) (PowerBundle P k) b) s x +
      powerConnectionForm α k b x (s x)) v =
      haveI := nonempty_fiber_of_nonempty Circle P
      AssociatedBundle.mk Circle (localSection Circle P b x)
        (mvfderiv IB f x v +
          (Complex.I * k * (TauCeti.mpullback IB (IB.prod (𝓡 1))
            (preferredSection Circle P b) α.val x ![v] : ℝ)) • f x) := by
  have := nonempty_fiber_of_nonempty Circle P
  have hxe : x ∈ (trivializationAt (PowerModel k) (PowerBundle P k) b).baseSet := by
    rwa [AssociatedBundle.baseSet_trivializationAt]
  -- `mvfderiv` is `mfderiv` read in the model space `PowerModel k`.
  have hframe : frameCovariantDerivative IB (Module.finBasis ℝ (PowerModel k))
      (trivializationAt (PowerModel k) (PowerBundle P k) b) s x =
      ((trivializationAt (PowerModel k) (PowerBundle P k) b).symmL ℝ x).comp
        (mvfderiv IB f x) := by
    refine frameCovariantDerivative_eq_symmL_comp _ hf.hasMFDerivAt (fun i ↦ ?_) hxe
    filter_upwards [hs, (trivializationAt Circle P b).open_baseSet.mem_nhds hx] with y hy hyU
    rw [Trivialization.localFrameCoeff_eq_coeff _
      (hxe := by rwa [AssociatedBundle.baseSet_trivializationAt])]
    simp only [hy, AssociatedBundle.trivializationAt_mk_localSection hyU, Module.Basis.coord_apply]
  rw [add_apply, hframe,
    ContinuousLinearMap.comp_apply, Trivialization.symmL_apply _ hxe,
    AssociatedBundle.trivializationAt_symm_eq_mk hx, powerConnectionForm_apply, hs.self_of_nhds,
    ← AssociatedBundle.mk_smul_scalar, AssociatedBundle.mk_add]

/-- **The connection in the preferred frame.** If a section `s` of `PowerBundle P k` reads
`[σ_x, f]` near `x`, where `σ_x` is the preferred local section of `P` at `x`, and `f` is
differentiable at `x`, then `D_k s` at `x` is `[σ_x x, df_x + i k (σ_x^* α)_x f(x)]`. -/
theorem powerConnection_apply_trivializationAt {s : Π x, PowerBundle P k x}
    {f : B → PowerModel k} {x : B} (hf : MDifferentiableAt IB 𝓘(ℝ, PowerModel k) f x)
    (hs : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ᶠ y in 𝓝 x, s y = AssociatedBundle.mk Circle (localSection Circle P x y) (f y))
    (v : TangentSpace IB x) :
    powerConnection α k s x v =
      haveI := nonempty_fiber_of_nonempty Circle P
      AssociatedBundle.mk Circle (localSection Circle P x x)
        (mvfderiv IB f x v +
          (Complex.I * k * (TauCeti.mpullback IB (IB.prod (𝓡 1))
            (preferredSection Circle P x) α.val x ![v] : ℝ)) • f x) := by
  rw [powerConnection_apply]
  exact frameCovariantDerivative_add_powerConnectionForm_apply_of_eventuallyEq_mk α k
    (mem_baseSet_trivializationAt Circle P x) hf hs v

/-- **The connection on a differentiable section.** If a section `s` of `PowerBundle P k` is
differentiable at `x`, and `f` is its coordinate in the preferred trivialization at `x`, then
`D_k s` at `x` is `[σ_x x, df_x + i k (σ_x^* α)_x f(x)]`, where `σ_x` is the preferred local
section of `P` at `x`. -/
theorem powerConnection_apply_of_mdifferentiableAt {s : Π x, PowerBundle P k x} {x : B}
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x)
    (v : TangentSpace IB x) :
    powerConnection α k s x v =
      haveI := nonempty_fiber_of_nonempty Circle P
      AssociatedBundle.mk Circle (localSection Circle P x x)
        (mvfderiv IB (fun y ↦ (trivializationAt (PowerModel k) (PowerBundle P k) x
            ⟨y, s y⟩).2) x v +
          (Complex.I * k * (TauCeti.mpullback IB (IB.prod (𝓡 1))
            (preferredSection Circle P x) α.val x ![v] : ℝ)) •
            (trivializationAt (PowerModel k) (PowerBundle P k) x ⟨x, s x⟩).2) := by
  have := nonempty_fiber_of_nonempty Circle P
  exact powerConnection_apply_trivializationAt α k ((mdifferentiableAt_section _ _).1 hs)
    (AssociatedBundle.eventually_eq_mk_localSection_trivializationAt s x) v

/-- **The Christoffel form of `D_k`.** In the preferred trivialization of `PowerBundle P k` at
`x`, with the real basis `Module.finBasis ℝ (PowerModel k)` of the model fibre, the Christoffel
form of `D_k` at `x` is `powerConnectionForm α k x x`, that is
`w ↦ (v ↦ (i k (σ_x^* α)_x v) • w)`. -/
theorem christoffelForm_powerConnection (x : B) (w : PowerBundle P k x)
    (v : TangentSpace IB x) :
    christoffelForm (Module.finBasis ℝ (PowerModel k))
        ((powerConnection α k).isCovariantDerivativeOn
          (s := (trivializationAt (PowerModel k) (PowerBundle P k) x).baseSet)) x w v =
      powerConnectionForm α k x x w v := by
  set e := trivializationAt (PowerModel k) (PowerBundle P k) x
  have hxe : x ∈ e.baseSet := by
    rw [AssociatedBundle.baseSet_trivializationAt]; exact mem_baseSet_trivializationAt Circle P x
  -- Write `w` as the value at `x` of the section with constant coordinate.
  have hw : w = e.symm x (e ⟨x, w⟩).2 := (e.symm_apply_apply_mk hxe w).symm
  rw [hw, ← covariantDerivative_symm_eq_christoffelForm _ _ hxe, powerConnection_apply,
    frameCovariantDerivative_symm_const, zero_add]

/-- **The connection in a local section.** Let `α` be a connection form and `σ` a local section of
`P` differentiable at `x`. If a section `s` of `PowerBundle P k` reads `[σ, f]` near `x`, and `f`
is differentiable at `x`, then `D_k s` at `x` is `[σ x, df_x + i k (σ^* α)_x f(x)]`. This is Tau
Ceti's `TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk` for the connection
form `α ξ₀` (`SymplecticGeometry.isConnectionForm_mapCoeff_iff`). -/
theorem powerConnection_apply_frame (hα : IsCircleConnectionForm α) {σ : ∀ b, P b}
    {s : Π x, PowerBundle P k x} {f : B → PowerModel k} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod (𝓡 1))
      (fun y ↦ ManifoldTotalSpace.homeomorph Circle P ⟨y, σ y⟩) x)
    (hf : MDifferentiableAt IB 𝓘(ℝ, PowerModel k) f x)
    (hs : ∀ᶠ y in 𝓝 x, s y = AssociatedBundle.mk Circle (σ y) (f y)) (v : TangentSpace IB x) :
    powerConnection α k s x v =
      AssociatedBundle.mk Circle (σ x)
        (mvfderiv IB f x v +
          (Complex.I * k * (TauCeti.mpullback IB (IB.prod (𝓡 1))
            (fun y ↦ ManifoldTotalSpace.homeomorph Circle P ⟨y, σ y⟩) α.val x ![v] : ℝ)) •
            f x) := by
  rw [powerConnection_def, AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk
      (isConnectionForm_mapCoeff_iff.2 hα) hσ hf hs v,
    SmoothForm.coe_mapCoeff, TauCeti.mpullback_mapCoeff, RoughForm.mapCoeff_apply,
    toSpanSingleton_circleLieGenerator_apply,
    PowerModel.fundamentalLinearMap_smul_circleLieGenerator]

/-! ### Smoothness -/

/-- For a connection form `α`, `D_k` agrees at each point `x` of the base set of the preferred
trivialization of `P` at `b` with the flat derivative of the preferred frame of `PowerBundle P k`
at `b` plus `powerConnectionForm α k b`, on sections differentiable at `x`. -/
theorem powerConnection_eq_frameCovariantDerivative_add (hα : IsCircleConnectionForm α) {b x : B}
    (hx : x ∈ (trivializationAt Circle P b).baseSet) {s : Π x, PowerBundle P k x}
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x) :
    powerConnection α k s x =
      frameCovariantDerivative IB (Module.finBasis ℝ (PowerModel k))
          (trivializationAt (PowerModel k) (PowerBundle P k) b) s x +
        powerConnectionForm α k b x (s x) := by
  have := nonempty_fiber_of_nonempty Circle P
  set e := trivializationAt (PowerModel k) (PowerBundle P k) b
  set f : B → PowerModel k := fun y ↦ (e ⟨y, s y⟩).2
  have hxe : x ∈ e.baseSet := by rwa [AssociatedBundle.baseSet_trivializationAt]
  have hf : MDifferentiableAt IB 𝓘(ℝ, PowerModel k) f x :=
    (e.mdifferentiableAt_section_iff IB s hxe).1 hs
  have hsf : ∀ᶠ y in 𝓝 x, s y = AssociatedBundle.mk Circle (localSection Circle P b y) (f y) := by
    filter_upwards [(trivializationAt Circle P b).open_baseSet.mem_nhds hx] with y hy
    exact (AssociatedBundle.mk_localSection_trivializationAt hy (s y)).symm
  have hσ : MDifferentiableAt IB (IB.prod (𝓡 1))
      (fun y ↦ ManifoldTotalSpace.homeomorph Circle P ⟨y, localSection Circle P b y⟩) x :=
    ((PrincipalBundle.contMDiffOn_homeomorph_mk_localSection ∞ IB (𝓡 1) b).contMDiffAt
      ((trivializationAt Circle P b).open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  ext v
  rw [powerConnection_apply_frame α k hα hσ hf hsf v,
    frameCovariantDerivative_add_powerConnectionForm_apply_of_eventuallyEq_mk α k hx hf hsf v,
    (PrincipalBundle.preferredSection_eventuallyEq hx).mpullback_eq]

/-- The one-form `powerConnectionForm α k b` is smooth over the base set of the preferred
trivialization of `P` at `b`, as a section of the bundle of linear maps from `PowerBundle P k`
to its one-forms. -/
theorem contMDiffOn_powerConnectionForm (b : B) :
    ContMDiffOn IB (IB.prod 𝓘(ℝ, PowerModel k →L[ℝ] EB →L[ℝ] PowerModel k)) ∞
      (fun x ↦ TotalSpace.mk' (PowerModel k →L[ℝ] EB →L[ℝ] PowerModel k)
        (E := fun y ↦ PowerBundle P k y →L[ℝ] TangentSpace IB y →L[ℝ] PowerBundle P k y) x
        (powerConnectionForm α k b x))
      (trivializationAt Circle P b).baseSet := by
  have hU := (trivializationAt Circle P b).open_baseSet
  -- The scalar form `k σ_b^* α` is smooth there.
  have hθ : ContMDiffOn IB (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (EB →L[ℝ] ℝ)
      (E := fun y : B ↦ TangentSpace IB y →L[ℝ] ℝ) x
      ((k : ℝ) • (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace IB x) ℝ
        (0 : Fin 1)).symm (TauCeti.mpullback IB (IB.prod (𝓡 1))
          (preferredSection Circle P b) α.val x)))
      (trivializationAt Circle P b).baseSet := by
    intro x hx
    refine (ContMDiffAt.const_smul_section ?_).contMDiffWithinAt
    refine contMDiffAt_ofSubsingleton_iff.1 ?_
    simpa using ContMDiffAt.mpullback_form (α.contMDiff _)
      ((PrincipalBundle.contMDiffOn_preferredSection ∞ IB (𝓡 1) b).contMDiffAt
        (hU.mem_nhds hx)) (by simp)
  -- The form is the flip of `v ↦ (k σ_b^* α)(v) • i`.
  have hA : ∀ x, powerConnectionForm α k b x =
      (((k : ℝ) • (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace IB x) ℝ
        (0 : Fin 1)).symm (TauCeti.mpullback IB (IB.prod (𝓡 1))
          (preferredSection Circle P b) α.val x)).smulRight
        (Complex.smulIEquiv (PowerBundle P k x) :
          PowerBundle P k x →L[ℝ] PowerBundle P k x)).flip := fun x ↦ by
    ext w v
    simp only [powerConnectionForm_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearEquiv.coe_coe,
      Complex.smulIEquiv_apply, smul_apply, smul_eq_mul]
    refine Eq.trans ?_ (Complex.coe_smul _ (Complex.I • w))
    rw [smul_smul]
    congr 1
    simp
    ring
  simp only [hA]
  exact fun x hx ↦ ContMDiffWithinAt.clm_bundle_flip (V₁ := fun y : B ↦ TangentSpace IB y)
    (V₂ := PowerBundle P k) (V₃ := PowerBundle P k)
    ((hθ x hx).clm_bundle_smulRight (contMDiff_smulIEquiv_bundle (IB := IB) (n := ∞)
      (G := PowerModel k) (W := PowerBundle P k) x).contMDiffWithinAt)

/-- **`D_k` is smooth.** For a connection form `α`, the connection `D_k` on `PowerBundle P k`
sends smooth sections to smooth one-forms. -/
theorem contMDiffCovariantDerivative_powerConnection [FiniteDimensional ℝ EB]
    (hα : IsCircleConnectionForm α) :
    (powerConnection α k).ContMDiffCovariantDerivative ∞ :=
  -- Near `b`, `D_k` is the flat derivative of the frame at `b` plus `powerConnectionForm α k b`,
  -- which is smooth on the base set at `b`.
  CovariantDerivative.contMDiffCovariantDerivative_of_forall_mem_nhds _
    (D := fun b σ x ↦ frameCovariantDerivative IB (Module.finBasis ℝ (PowerModel k))
        (trivializationAt (PowerModel k) (PowerBundle P k) b) σ x +
      powerConnectionForm α k b x (σ x))
    (fun b ↦ (trivializationAt Circle P b).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt Circle P b))
    (fun b ↦ by
      have h := (contMDiffCovariantDerivativeOn_frameCovariantDerivative (I := IB)
        (Module.finBasis ℝ (PowerModel k))
        (e := trivializationAt (PowerModel k) (PowerBundle P k) b)
        (m := ∞) (k := ∞) (n := ∞) le_rfl le_rfl).add_one_form
          (A := powerConnectionForm α k b) (by
            rw [AssociatedBundle.baseSet_trivializationAt]
            exact contMDiffOn_powerConnectionForm α k b)
      rwa [AssociatedBundle.baseSet_trivializationAt] at h)
    fun _ _ hx _ hs ↦ powerConnection_eq_frameCovariantDerivative_add α k hα hx hs

/-! ### Complex linearity and metric compatibility -/

/-- `D_k` commutes with multiplication by a complex constant `c` on sections differentiable at
`x`. -/
theorem powerConnection_const_smul (c : ℂ) {s : Π x, PowerBundle P k x} {x : B}
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x) :
    powerConnection α k (c • s) x = c • powerConnection α k s x := by
  have := nonempty_fiber_of_nonempty Circle P
  set f : B → PowerModel k := fun y ↦ (trivializationAt (PowerModel k) (PowerBundle P k) x
    ⟨y, s y⟩).2
  have hf : MDifferentiableAt IB 𝓘(ℝ, PowerModel k) f x := (mdifferentiableAt_section _ _).1 hs
  have hs' : ∀ᶠ y in 𝓝 x, s y = AssociatedBundle.mk Circle (localSection Circle P x y) (f y) :=
    AssociatedBundle.eventually_eq_mk_localSection_trivializationAt s x
  have hcs : ∀ᶠ y in 𝓝 x,
      (c • s) y = AssociatedBundle.mk Circle (localSection Circle P x y) (c • f y) := by
    filter_upwards [hs'] with y hy
    rw [Pi.smul_apply, AssociatedBundle.mk_smul_scalar, ← hy]
  have hcf : MDifferentiableAt IB 𝓘(ℝ, PowerModel k) (fun y ↦ c • f y) x :=
    mdifferentiableAt_const.fun_smul_algebra hf
  ext v
  rw [powerConnection_apply_trivializationAt α k hcf hcs v, smul_apply,
    powerConnection_apply_of_mdifferentiableAt α k hs v, ← AssociatedBundle.mk_smul_scalar,
    mvfderiv_const_smul hf c, smul_apply, smul_add, smul_smul, smul_smul, mul_comm]

/-- `D_k` is complex linear: on sections differentiable at a point it is additive and commutes
with real constants and with multiplication by `i`. -/
theorem isComplexLinearOperator_powerConnection :
    IsComplexLinearOperator (PowerModel k) (powerConnection α k) where
  add hσ hσ' := (powerConnection α k).isCovariantDerivativeOnUniv.add hσ hσ'
  smul_const a _ _ hσ := (powerConnection α k).isCovariantDerivativeOnUniv.smul_const a hσ
  complex_I_smul hσ := powerConnection_const_smul α k Complex.I hσ

/-- `D_k` is compatible with the metric of `PowerBundle P k`: for sections `s` and `t`, the
derivative of `⟪s, t⟫` is `⟪D_k s, t⟫ + ⟪s, D_k t⟫`, for the real inner product of the fibres,
the real part of their Hermitian one. -/
theorem isMetricCompatible_powerConnection : (powerConnection α k).IsMetricCompatible := by
  have := nonempty_fiber_of_nonempty Circle P
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro x X s t _ hs ht
  set f : B → PowerModel k := fun y ↦ (trivializationAt (PowerModel k) (PowerBundle P k) x
    ⟨y, s y⟩).2
  set g : B → PowerModel k := fun y ↦ (trivializationAt (PowerModel k) (PowerBundle P k) x
    ⟨y, t y⟩).2
  have hf : MDifferentiableAt IB 𝓘(ℝ, PowerModel k) f x := (mdifferentiableAt_section _ _).1 hs
  have hg : MDifferentiableAt IB 𝓘(ℝ, PowerModel k) g x := (mdifferentiableAt_section _ _).1 ht
  have hs' : ∀ᶠ y in 𝓝 x, s y = AssociatedBundle.mk Circle (localSection Circle P x y) (f y) :=
    AssociatedBundle.eventually_eq_mk_localSection_trivializationAt s x
  have ht' : ∀ᶠ y in 𝓝 x, t y = AssociatedBundle.mk Circle (localSection Circle P x y) (g y) :=
    AssociatedBundle.eventually_eq_mk_localSection_trivializationAt t x
  have hin : (fun y ↦ inner ℝ (s y) (t y)) =ᶠ[𝓝 x] fun y ↦ inner ℝ (f y) (g y) := by
    filter_upwards [hs', ht'] with y hys hyt
    rw [hys, hyt, AssociatedBundle.inner_mk]
  beta_reduce
  have hx := mem_baseSet_trivializationAt Circle P x
  rw [hin.mvfderiv_eq, mvfderiv_inner_apply hf hg,
    powerConnection_apply_of_mdifferentiableAt α k hs,
    powerConnection_apply_of_mdifferentiableAt α k ht, hs'.self_of_nhds, ht'.self_of_nhds,
    AssociatedBundle.trivializationAt_mk_localSection hx,
    AssociatedBundle.trivializationAt_mk_localSection hx,
    AssociatedBundle.inner_mk, AssociatedBundle.inner_mk]
  -- The connection form `i k (σ_x^* α)` is skew-Hermitian, so its terms cancel.
  generalize TauCeti.mpullback IB (IB.prod (𝓡 1)) (preferredSection Circle P x) α.val x
    ![X x] = a
  rw [inner_add_left, inner_add_right, add_add_add_comm, left_eq_add]
  simp only [PowerModel.real_inner_eq_re_inner, inner_smul_left, inner_smul_right,
    ← Complex.add_re, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, neg_mul,
    neg_add_cancel, Complex.zero_re]

/-! ### The curvature of `D_k` -/

/-- **The curvature in a local section.** Let `α` be a connection form and `σ` a section of `P`
that is smooth on an open set `U`, with `A = σ^* α`. If a section `s` of `PowerBundle P k` reads
`[σ, f]` on `U`, with `f` of class `C²` at `x ∈ U`, then at `x` the curvature of `D_k` on vector
fields `X`, `Y` differentiable at `x` is `R(X, Y) s = (i k (d A)_x (X x, Y x)) • s x`. -/
theorem curvatureOperator_powerConnection_of_frame [CompleteSpace EB]
    (hα : IsCircleConnectionForm α) {σ : ∀ b, P b} {U : Set B} (hU : IsOpen U)
    (hσ : ContMDiffOn IB (IB.prod (𝓡 1)) ∞
      (fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, σ b⟩) U)
    {s : Π x, PowerBundle P k x} {f : B → PowerModel k} {x : B} (hx : x ∈ U)
    (hf : ContMDiffAt IB 𝓘(ℝ, PowerModel k) 2 f x)
    (hs : ∀ y ∈ U, s y = AssociatedBundle.mk Circle (σ y) (f y))
    {X Y : Π x : B, TangentSpace IB x} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    (powerConnection α k).curvatureOperator X Y s x =
      (Complex.I * k * (TauCeti.mextDeriv (TauCeti.mpullback IB (IB.prod (𝓡 1))
        (fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, σ b⟩) α.val) x ![X x, Y x] : ℂ)) •
        s x := by
  -- Shrink `U` to an open neighbourhood `U'` of `x` on which `f` is `C²`.
  obtain ⟨U', hU'sub, hU', hxU'⟩ := mem_nhds_iff.1
    (((contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).1 hf).and (hU.mem_nhds hx))
  replace hσ := hσ.mono fun y hy ↦ (hU'sub hy).2
  replace hs : ∀ y ∈ U', s y = AssociatedBundle.mk Circle (σ y) (f y) :=
    fun y hy ↦ hs y (hU'sub hy).2
  have hf' : ∀ y ∈ U', ContMDiffAt IB 𝓘(ℝ, PowerModel k) 2 f y := fun y hy ↦ (hU'sub hy).1
  set A := TauCeti.mpullback IB (IB.prod (𝓡 1))
    (fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, σ b⟩) α.val with hAdef
  have hfx : ContMDiffAt IB 𝓘(ℝ, PowerModel k) 2 f x := hf
  have hfd : MDifferentiableAt IB 𝓘(ℝ, PowerModel k) f x := hfx.mdifferentiableAt (by norm_num)
  have hkf : MDifferentiableAt IB 𝓘(ℝ, PowerModel k) (fun y ↦ (Complex.I * k) • f y) x :=
    (((Complex.I * k) • ContinuousLinearMap.id ℝ (PowerModel k)).mdifferentiableAt).comp x hfd
  -- `A` is differentiable at `x`, and so are its values on vector fields differentiable there.
  have hA : ContMDiffAt IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (EB [⋀^Fin 1]→L[ℝ] ℝ) y (A y)) x :=
    ContMDiffAt.mpullback_form ((α.contMDiff _).of_le (by simp))
      (hσ.contMDiffAt (hU'.mem_nhds hxU')) (by simp)
  have hAZ {Z : Π y : B, TangentSpace IB y} (hZ : MDiffAt (T% Z) x) :
      MDifferentiableAt IB 𝓘(ℝ, ℝ) (fun y ↦ A y ![Z y]) x :=
    RoughForm.mdifferentiableAt_apply_one (hA.mdifferentiableAt one_ne_zero) hZ
  -- On `U'`, `D_k s` along a field `Z` reads `[σ, g Z]`, with `g Z = df(Z) + A(Z) • (i k f)`.
  set g : (Π y : B, TangentSpace IB y) → B → PowerModel k := fun Z ↦
    (fun y ↦ mvfderiv IB f y (Z y)) +
      (fun y ↦ A y ![Z y]) • fun y ↦ (Complex.I * k) • f y with hgdef
  have hconv (r : ℝ) (w : PowerModel k) :
      (Complex.I * k * (r : ℂ)) • w = r • ((Complex.I * k) • w) := by
    rw [mul_comm, mul_smul, Complex.coe_smul]
  have hσd {y : B} (hy : y ∈ U') : MDifferentiableAt IB (IB.prod (𝓡 1))
      (fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, σ b⟩) y :=
    (hσ.contMDiffAt (hU'.mem_nhds hy)).mdifferentiableAt (by simp)
  have hD (Z : Π y : B, TangentSpace IB y) {y : B} (hy : y ∈ U') :
      powerConnection α k s y (Z y) = AssociatedBundle.mk Circle (σ y) (g Z y) := by
    rw [powerConnection_apply_frame α k hα (hσd hy)
      ((hf' y hy).mdifferentiableAt (by norm_num)) (Filter.eventually_of_mem (hU'.mem_nhds hy) hs),
      hconv]
    simp only [hgdef, hAdef, Pi.add_apply, Pi.smul_apply']
  have hg1 {Z : Π y : B, TangentSpace IB y} (hZ : MDiffAt (T% Z) x) :
      MDifferentiableAt IB 𝓘(ℝ, PowerModel k) (fun y ↦ mvfderiv IB f y (Z y)) x :=
    mdifferentiableAt_mvfderiv_apply hfx (by norm_num) hZ
  -- The outer derivatives, by the local formula applied to `[σ, g W]`.
  have hout {Z W : Π y : B, TangentSpace IB y} (hW : MDiffAt (T% W) x) :
      powerConnection α k (fun y ↦ powerConnection α k s y (W y)) x (Z x) =
        AssociatedBundle.mk Circle (σ x) (mvfderiv IB (g W) x (Z x) +
          A x ![Z x] • ((Complex.I * k) • g W x)) := by
    rw [powerConnection_apply_frame α k hα (hσd hxU') ((hg1 hW).add ((hAZ hW).smul hkf))
      (Filter.eventually_of_mem (hU'.mem_nhds hxU') fun y hy ↦ hD W hy), hconv]
  have hd {Z W : Π y : B, TangentSpace IB y} (hW : MDiffAt (T% W) x) :
      mvfderiv IB (g W) x (Z x) = mvfderiv IB (fun y ↦ mvfderiv IB f y (W y)) x (Z x) +
        A x ![W x] • ((Complex.I * k) • mvfderiv IB f x (Z x)) +
        mvfderiv IB (fun y ↦ A y ![W y]) x (Z x) • ((Complex.I * k) • f x) := by
    rw [hgdef, mvfderiv_add (hg1 hW) ((hAZ hW).smul hkf), mvfderiv_smul (hAZ hW) hkf,
      mvfderiv_const_smul hfd (Complex.I * k)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, add_assoc]
  -- The second derivatives of `f` cancel against `df [X, Y]`, and `d A (X, Y)` remains.
  have : IsManifold IB (minSmoothness ℝ 2) B := IsManifold.of_le (n := ∞) (by simp)
  have h2 := mvfderiv_mlieBracket hfx (by simp) hX hY
  rw [CovariantDerivative.curvatureOperator_apply, hout hY, hout hX, hD _ hxU', hd hY, hd hX,
    hs x hxU', TauCeti.mextDeriv_apply_one (hA.mdifferentiableAt one_ne_zero) hX hY,
    ← AssociatedBundle.mk_sub, ← AssociatedBundle.mk_sub, ← AssociatedBundle.mk_smul_scalar,
    hconv]
  congr 1
  simp only [hgdef, Pi.add_apply, Pi.smul_apply', h2]
  module

/-- **The curvature of `D_k`.** For a connection form `α` with curvature `F_α`
(`IsCircleConnectionForm.curvature`), the curvature of `D_k` acts on each fibre of
`PowerBundle P k` as multiplication by `i k F_α`: for vector fields `X`, `Y` differentiable at `x`
and a section `s` of class `C²` at `x`, `R(X, Y) s = (i k F_α(X x, Y x)) • s x` at `x`. -/
theorem curvatureOperator_powerConnection [CompleteSpace EB] [IB.Boundaryless]
    (hα : IsCircleConnectionForm α) {X Y : Π x : B, TangentSpace IB x}
    {s : Π x, PowerBundle P k x} {x : B} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hs : ContMDiffAt IB (IB.prod 𝓘(ℝ, PowerModel k)) 2
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x) :
    (powerConnection α k).curvatureOperator X Y s x =
      (Complex.I * k * (hα.curvature.val x ![X x, Y x] : ℂ)) • s x := by
  have := nonempty_fiber_of_nonempty Circle P
  -- Read `s` in the preferred frame `τ` at `x`, over the base set of its trivialization.
  set τ : ∀ y, P y := localSection Circle P x
  set e := trivializationAt (PowerModel k) (PowerBundle P k) x
  set f : B → PowerModel k := fun y ↦ (e ⟨y, s y⟩).2
  have hxU := mem_baseSet_trivializationAt Circle P x
  have heU : e.baseSet = (trivializationAt Circle P x).baseSet :=
    AssociatedBundle.baseSet_trivializationAt x
  have hsf (y : B) (hy : y ∈ (trivializationAt Circle P x).baseSet) :
      s y = AssociatedBundle.mk Circle (τ y) (f y) := by
    rw [← AssociatedBundle.trivializationAt_symm_eq_mk hy]
    exact (e.symm_apply_apply_mk (heU ▸ hy) (s y)).symm
  have hτ : ContMDiffOn IB (IB.prod (𝓡 1)) ∞
      (fun y ↦ ManifoldTotalSpace.homeomorph Circle P ⟨y, τ y⟩)
      (trivializationAt Circle P x).baseSet := by
    exact contMDiffOn_homeomorph_mk_localSection ∞ IB (𝓡 1) x
  have hU := (trivializationAt Circle P x).open_baseSet
  rw [curvatureOperator_powerConnection_of_frame α k hα hU hτ hxU
      ((contMDiffAt_section_iff x).1 hs) hsf hX hY,
    hα.curvature_apply_eq_mextDeriv_mpullback (hτ.contMDiffAt (hU.mem_nhds hxU))]

end SymplecticGeometry

end
