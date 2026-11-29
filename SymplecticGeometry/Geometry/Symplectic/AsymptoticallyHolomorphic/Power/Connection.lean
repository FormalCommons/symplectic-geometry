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
public import TauCeti.Geometry.Manifold.FiberBundle.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.OfLocal
import SymplecticGeometry.Topology.FiberBundle.Associated.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Basic
import SymplecticGeometry.Geometry.Manifold.DeRham.Circle
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField

/-!
# The connection on the powers of a principal circle bundle

Let `P → B` be a smooth principal `Circle`-bundle and `α` a real `1`-form on its total space, in
practice a connection form (`SymplecticGeometry.IsCircleConnectionForm α`, which takes the value
`1` on the fundamental field of `circleLieGenerator`). For an integer `k`, this file defines the
connection `D_k = d + i k α` on the complex line bundle `PowerBundle P k = P ×_{Circle} ℂ` of
weight `k` (`Power/Basic.lean`), as a Mathlib `CovariantDerivative` on its underlying real vector
bundle.

For a point `b` of the base, write `σ_b = TauCeti.PrincipalBundle.localSection Circle P b` for the
preferred local section of `P` at `b`: `σ_b y` is the point of `P y` with fibre coordinate `1` in
the preferred trivialization of `P` at `b`. Forms are pulled back along it read in the charted
total space, as `TauCeti.PrincipalBundle.manifoldLocalSection Circle P b`. By
`TauCeti.AssociatedBundle.trivializationAt_mk_localSection` the preferred trivialization of
`PowerBundle P k` at `b` reads `[σ_b y, z]` as `z`. Over its base set,
`SymplecticGeometry.powerConnectionAt α k b` is Tau Ceti's flat derivative of that frame
(`TauCeti.Manifold.frameCovariantDerivative`, for a real basis of the model fibre) plus the
endomorphism-valued one-form `SymplecticGeometry.powerConnectionForm`,
`v ↦ (i k (σ_b^* α) v) • ·` (Mathlib's `IsCovariantDerivativeOn.add_one_form`). The connection
`D_k` takes at `x` the value of the operator for `b = x`. Both conditions of a covariant
derivative are conditions at one point, so this is a covariant derivative on all of `B`
(`CovariantDerivative.ofIsCovariantDerivativeOnOfMem`), and no comparison of frames is needed
to define it. On a section that reads `[σ_x, f]` near `x`, with
`f` differentiable at `x`, `D_k` is given at `x` by the local formula in the preferred frame
(`SymplecticGeometry.powerConnection_apply_trivializationAt`). The definition uses no property
of `α`; that the formula holds in every local section of `P` uses that `α` is a connection form
(`SymplecticGeometry.powerConnection_apply_frame`). To prove it for a local section `σ`, write
the preferred section `σ_x` as `σ · g`; a section `[σ, f]` is then `[σ_x, g ^ (-k) f]`, and the
change-of-section formula `σ_x^* α = σ^* α + g^* dθ`
(`SymplecticGeometry.IsCircleConnectionForm.mpullback_apply_eq_mpullback_division_add`) cancels
the derivative of `g ^ (-k)`, which is `-i k g ^ (-k) g^* dθ` (`TauCeti.mvfderiv_coe_circle_apply`,
Tau Ceti's `TauCeti.mpullback_zpow_circleAngularForm_apply`).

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

The statements take `[∀ b, Nonempty (P b)]`, since `localSection`, through Mathlib's
`Bundle.Trivialization.symm`, asks for it; a caller supplies it with
`FiberBundle.nonempty_fiber Circle P`, as `Circle` is nonempty.

## Main definitions

* `SymplecticGeometry.powerConnectionForm α k b`: the one-form `v ↦ (i k (σ_b^* α) v) • ·`.
* `SymplecticGeometry.powerConnectionAt α k b`: the connection `d + i k σ_b^* α` in the preferred
  frame at `b`, a covariant derivative over the base set of the preferred trivialization at `b`
  (`SymplecticGeometry.isCovariantDerivativeOn_powerConnectionAt`).
* `SymplecticGeometry.powerConnection α k`: a covariant derivative on `PowerBundle P k`, the
  connection `D_k` when `α` is a connection form.

## Main results

* `SymplecticGeometry.powerConnection_apply_trivializationAt`: if a section reads `[σ_x, f]` near
  `x`, with `f` differentiable at `x`, its derivative at `x` is
  `[σ_x x, df_x + i k (σ_x^* α)_x f(x)]`.
* `SymplecticGeometry.powerConnection_apply_of_mdifferentiableAt`: the same formula for a section
  differentiable at `x`, with `f` its coordinate in the preferred trivialization at `x`.
* `SymplecticGeometry.powerConnection_apply_frame`: for a connection form `α` and a local section
  `σ` of `P`, smooth on an open set `U`, the derivative of a section reading `[σ, f]` on `U` is
  `[σ x, df_x + i k (σ^* α)_x f(x)]` at a point `x ∈ U` where `f` is differentiable.
* `SymplecticGeometry.powerConnection_fun_smul`: the Leibniz rule for complex functions.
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
  [FiberBundle Circle P] [∀ b, Nonempty (P b)] [∀ b, MulAction Circleᵐᵒᵖ (P b)]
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
        (TauCeti.mpullback IB (IB.prod (𝓡 1)) (manifoldLocalSection Circle P b) α.val x)))

/-- `powerConnectionForm α k b x w` sends `v` to `(i k (σ_b^* α)_x v) • w`. -/
@[simp]
theorem powerConnectionForm_apply (b x : B) (w : PowerBundle P k x) (v : TangentSpace IB x) :
    powerConnectionForm α k b x w v =
      (Complex.I * k * (TauCeti.mpullback IB (IB.prod (𝓡 1))
        (manifoldLocalSection Circle P b) α.val x ![v] : ℝ)) • w := by
  simp [powerConnectionForm]

/-- The connection `d + i k σ_b^* α` of `PowerBundle P k` over the base set of the preferred
trivialization of `P` at `b`, read in the preferred frame at `b`. -/
def powerConnectionAt (b : B) (s : Π x, PowerBundle P k x) (x : B) :
    TangentSpace IB x →L[ℝ] PowerBundle P k x :=
  frameCovariantDerivative IB (Module.finBasis ℝ (PowerModel k))
      (trivializationAt (PowerModel k) (PowerBundle P k) b) s x +
    powerConnectionForm α k b x (s x)

/-- `powerConnectionAt α k b` is the flat derivative of the preferred frame of `PowerBundle P k`
at `b` plus `powerConnectionForm α k b`. -/
theorem powerConnectionAt_def (b : B) (s : Π x, PowerBundle P k x) (x : B) :
    powerConnectionAt α k b s x =
      frameCovariantDerivative IB (Module.finBasis ℝ (PowerModel k))
          (trivializationAt (PowerModel k) (PowerBundle P k) b) s x +
        powerConnectionForm α k b x (s x) :=
  (rfl)

/-- `powerConnectionAt α k b` is a covariant derivative over the base set of the preferred
trivialization of `P` at `b`. -/
theorem isCovariantDerivativeOn_powerConnectionAt (b : B) :
    IsCovariantDerivativeOn (PowerModel k) (powerConnectionAt α k b)
      (trivializationAt Circle P b).baseSet := by
  have h := (isCovariantDerivativeOn_frameCovariantDerivative (I := IB)
    (Module.finBasis ℝ (PowerModel k))
    (e := trivializationAt (PowerModel k) (PowerBundle P k) b)).add_one_form
      (powerConnectionForm α k b)
  rwa [AssociatedBundle.baseSet_trivializationAt] at h

/-- The covariant derivative on `PowerBundle P k` defined by a real `1`-form `α`: at each point
`x`, the operator `d + i k σ_x^* α` read in the preferred frame at `x`, where `σ_x` is the
preferred local section of `P` at `x` (`SymplecticGeometry.powerConnection_apply_trivializationAt`).
It is a covariant derivative for every `α`. When `α` is a connection form, it is the connection
`D_k`, which has this form in every local section of `P`
(`SymplecticGeometry.powerConnection_apply_frame`). -/
def powerConnection : CovariantDerivative IB (PowerModel k) (PowerBundle P k) :=
  .ofIsCovariantDerivativeOnOfMem (isCovariantDerivativeOn_powerConnectionAt α k)
    (mem_baseSet_trivializationAt Circle P)

/-- At `x`, `D_k` is the connection `powerConnectionAt α k x` of the preferred frame at `x`. -/
theorem powerConnection_apply (s : Π x, PowerBundle P k x) (x : B) :
    powerConnection α k s x = powerConnectionAt α k x s x :=
  CovariantDerivative.ofIsCovariantDerivativeOnOfMem_apply _ _ s x

/-- **The connection in the preferred frame.** If a section `s` of `PowerBundle P k` reads
`[σ_x, f]` near `x`, where `σ_x` is the preferred local section of `P` at `x`, and `f` is
differentiable at `x`, then `D_k s` at `x` is `[σ_x x, df_x + i k (σ_x^* α)_x f(x)]`. -/
theorem powerConnection_apply_trivializationAt {s : Π x, PowerBundle P k x}
    {f : B → PowerModel k} {x : B} (hf : MDifferentiableAt IB 𝓘(ℝ, PowerModel k) f x)
    (hs : ∀ᶠ y in 𝓝 x, s y = AssociatedBundle.mk Circle (localSection Circle P x y) (f y))
    (v : TangentSpace IB x) :
    powerConnection α k s x v =
      AssociatedBundle.mk Circle (localSection Circle P x x)
        (mvfderiv IB f x v +
          (Complex.I * k * (TauCeti.mpullback IB (IB.prod (𝓡 1))
            (manifoldLocalSection Circle P x) α.val x ![v] : ℝ)) • f x) := by
  have hx := mem_baseSet_trivializationAt Circle P x
  have hxe : x ∈ (trivializationAt (PowerModel k) (PowerBundle P k) x).baseSet := by
    rwa [AssociatedBundle.baseSet_trivializationAt]
  -- `mvfderiv` is `mfderiv` read in the model space `PowerModel k`.
  have hframe : frameCovariantDerivative IB (Module.finBasis ℝ (PowerModel k))
      (trivializationAt (PowerModel k) (PowerBundle P k) x) s x =
      ((trivializationAt (PowerModel k) (PowerBundle P k) x).symmL ℝ x).comp
        (mvfderiv IB f x) := by
    refine frameCovariantDerivative_eq_symmL_comp _ hf.hasMFDerivAt (fun i ↦ ?_) hxe
    filter_upwards [hs, (trivializationAt Circle P x).open_baseSet.mem_nhds hx] with y hy hyU
    rw [Trivialization.localFrameCoeff_eq_coeff _
      (hxe := by rwa [AssociatedBundle.baseSet_trivializationAt])]
    simp only [hy, AssociatedBundle.trivializationAt_mk_localSection hyU, Module.Basis.coord_apply]
  rw [powerConnection_apply, powerConnectionAt_def, add_apply, hframe,
    ContinuousLinearMap.comp_apply, Trivialization.symmL_apply _ hxe,
    AssociatedBundle.trivializationAt_symm_eq_mk hx, powerConnectionForm_apply, hs.self_of_nhds,
    ← AssociatedBundle.mk_smul_scalar, AssociatedBundle.mk_add]

/-- **The connection on a differentiable section.** If a section `s` of `PowerBundle P k` is
differentiable at `x`, and `f` is its coordinate in the preferred trivialization at `x`, then
`D_k s` at `x` is `[σ_x x, df_x + i k (σ_x^* α)_x f(x)]`, where `σ_x` is the preferred local
section of `P` at `x`. -/
theorem powerConnection_apply_of_mdifferentiableAt {s : Π x, PowerBundle P k x} {x : B}
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x)
    (v : TangentSpace IB x) :
    powerConnection α k s x v =
      AssociatedBundle.mk Circle (localSection Circle P x x)
        (mvfderiv IB (fun y ↦ (trivializationAt (PowerModel k) (PowerBundle P k) x
            ⟨y, s y⟩).2) x v +
          (Complex.I * k * (TauCeti.mpullback IB (IB.prod (𝓡 1))
            (manifoldLocalSection Circle P x) α.val x ![v] : ℝ)) •
            (trivializationAt (PowerModel k) (PowerBundle P k) x ⟨x, s x⟩).2) :=
  powerConnection_apply_trivializationAt α k ((mdifferentiableAt_section _ _).1 hs)
    (AssociatedBundle.eventually_eq_mk_localSection_trivializationAt s x) v

attribute [local instance] finrank_real_complex_fact'

/-- **The connection in a local section.** Let `α` be a connection form and `σ` a section of `P`
that is smooth on an open set `U` of the base. If a section `s` of `PowerBundle P k` reads
`[σ, f]` on `U`, and `f` is differentiable at `x ∈ U`, then `D_k s` at `x` is
`[σ x, df_x + i k (σ^* α)_x f(x)]`. -/
theorem powerConnection_apply_frame (hα : IsCircleConnectionForm α) {σ : ∀ b, P b} {U : Set B}
    (hU : IsOpen U)
    (hσ : ContMDiffOn IB (IB.prod (𝓡 1)) ∞
      (fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, σ b⟩) U)
    {s : Π x, PowerBundle P k x} {f : B → PowerModel k} {x : B} (hx : x ∈ U)
    (hf : MDifferentiableAt IB 𝓘(ℝ, PowerModel k) f x)
    (hs : ∀ y ∈ U, s y = AssociatedBundle.mk Circle (σ y) (f y)) (v : TangentSpace IB x) :
    powerConnection α k s x v =
      AssociatedBundle.mk Circle (σ x)
        (mvfderiv IB f x v +
          (Complex.I * k * (TauCeti.mpullback IB (IB.prod (𝓡 1))
            (fun y ↦ ManifoldTotalSpace.homeomorph Circle P ⟨y, σ y⟩) α.val x ![v] : ℝ)) •
            f x) := by
  -- Compare with the preferred section `τ` at `x`, through the transition `g` with `τ = σ · g`.
  set τ : ∀ y, P y := localSection Circle P x
  set g : B → Circle := fun y ↦ PrincipalBundle.division Circle (σ y) (τ y)
  -- In the frame `τ`, the section `s` reads `[τ, c • f]`, with `c = g ^ (-k)`.
  set c : B → ℂ := fun y ↦ ((g y ^ (-k) : Circle) : ℂ) with hcdef
  have hτ' : ContMDiffAt IB (IB.prod (𝓡 1)) ∞
      (fun y ↦ ManifoldTotalSpace.homeomorph Circle P ⟨y, τ y⟩) x := by
    rw [← funext (PrincipalBundle.manifoldLocalSection_def Circle P x)]
    exact PrincipalBundle.contMDiffAt_manifoldLocalSection (IB := IB) (IG := 𝓡 1) (n := ∞) x
  have hτ : MDifferentiableAt IB (IB.prod (𝓡 1))
      (fun y ↦ ManifoldTotalSpace.homeomorph Circle P ⟨y, τ y⟩) x :=
    hτ'.mdifferentiableAt (by simp)
  have hg : MDifferentiableAt IB (𝓡 1) g x :=
    ((hσ.contMDiffAt (hU.mem_nhds hx)).division hτ').mdifferentiableAt (by simp)
  have hgk : MDifferentiableAt IB (𝓡 1) (fun y ↦ g y ^ (-k)) x :=
    ((contMDiff_zpow (I := 𝓡 1) (G := Circle) (-k)).mdifferentiableAt (n := 1) one_ne_zero).comp
      x hg
  have hc : MDifferentiableAt IB 𝓘(ℝ, ℂ) c x :=
    ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero).comp x hgk
  have hcf : MDifferentiableAt IB 𝓘(ℝ, PowerModel k) (c • f) x := hc.smul_algebra hf
  have hgc (y : B) : ((g y : ℂ) ^ k) * c y = 1 := by
    simp only [hcdef]
    rw [Circle.coe_zpow, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (Circle.coe_ne_zero _))]
  have hmk (y : B) (w : PowerModel k) :
      (AssociatedBundle.mk Circle (τ y) w : PowerBundle P k y) =
        AssociatedBundle.mk Circle (σ y) (((g y : ℂ) ^ k) • w) := by
    rw [← PrincipalBundle.smul_division (G := Circle) (σ y) (τ y), PowerBundle.mk_op_smul,
      AssociatedBundle.mk_smul_scalar]
  have hs' : ∀ᶠ y in 𝓝 x, s y = AssociatedBundle.mk Circle (τ y) ((c • f) y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [hs y hy, hmk, Pi.smul_apply', smul_smul, hgc, one_smul]
  -- The pull-backs of `α` along `τ` and `σ` differ by the pull-back of `dθ` along `g`.
  have hA := congrArg (· ![v]) (hα.mpullback_apply_eq_mpullback_division_add hU hσ hx hτ)
  simp only [ContinuousAlternatingMap.add_apply] at hA
  -- The derivative of `c • f`, where `dc = c · (-i k g^* dθ)`.
  have hdc : mvfderiv IB c x v = c x * (Complex.I *
      (TauCeti.mpullback IB (𝓡 1) (fun y ↦ g y ^ (-k)) circleAngularForm x ![v] : ℝ)) :=
    mvfderiv_coe_circle_apply hgk v
  rw [mpullback_fun_zpow_circleAngularForm_apply hg (-k)] at hdc
  have hd := congrArg (· v) (mvfderiv_smul_algebra hc hf)
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hdc] at hd
  rw [powerConnection_apply_trivializationAt α k hcf hs' v, hd, hmk,
    funext (PrincipalBundle.manifoldLocalSection_def Circle P x), hA, Pi.smul_apply']
  congr 1
  simp only [smul_add, smul_smul, hgc, one_smul]
  match_scalars
  · simp
  · simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    push_cast
    linear_combination (Complex.I * k * TauCeti.mpullback IB (IB.prod (𝓡 1))
      (fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, σ b⟩) α.val x ![v]) * hgc x

/-! ### Complex linearity and metric compatibility -/

/-- `D_k` commutes with multiplication by a complex constant `c` on sections differentiable at
`x`. -/
theorem powerConnection_const_smul (c : ℂ) {s : Π x, PowerBundle P k x} {x : B}
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x) :
    powerConnection α k (c • s) x = c • powerConnection α k s x := by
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

/-- **Leibniz rule for complex functions.** For a complex function `g` and a section `s` of
`PowerBundle P k`, both differentiable at `x`, `D_k (g • s) = g x • D_k s + dg_x ⊗ s x` at `x`.
The proof follows that of Tau Ceti's `TauCeti.IsRealCauchyRiemannOperator.leibniz_complex`:
split `g` into its real and imaginary parts and use the real Leibniz rule and the complex
linearity `SymplecticGeometry.powerConnection_const_smul`. -/
theorem powerConnection_fun_smul {g : B → ℂ} {s : Π x, PowerBundle P k x} {x : B}
    (hg : MDifferentiableAt IB 𝓘(ℝ, ℂ) g x)
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x) :
    powerConnection α k (g • s) x =
      g x • powerConnection α k s x + (mvfderiv IB g x).smulRight (s x) := by
  set a : B → ℝ := Complex.reCLM ∘ g
  set b : B → ℝ := Complex.imCLM ∘ g
  have ha : MDifferentiableAt IB 𝓘(ℝ, ℝ) a x :=
    Complex.reCLM.differentiableAt.comp_mdifferentiableAt hg
  have hb : MDifferentiableAt IB 𝓘(ℝ, ℝ) b x :=
    Complex.imCLM.differentiableAt.comp_mdifferentiableAt hg
  have hda (v : TangentSpace IB x) : mvfderiv IB a x v = (mvfderiv IB g x v).re :=
    Complex.reCLM.mvfderiv_comp_apply hg v
  have hdb (v : TangentSpace IB x) : mvfderiv IB b x v = (mvfderiv IB g x v).im :=
    Complex.imCLM.mvfderiv_comp_apply hg v
  have hIs := hs.const_smul_section Complex.I
  have hsplit : g • s = a • s + b • (Complex.I • s) := by
    ext y
    simp only [Pi.smul_apply', Pi.add_apply, Pi.smul_apply, a, b, Function.comp_apply,
      Complex.reCLM_apply, Complex.imCLM_apply]
    conv_lhs => rw [← Complex.re_add_im (g y)]
    rw [add_smul, mul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.real_smul_eq_coe_smul (K := ℂ) (g y).im]
    rfl
  have hcov := (powerConnection α k).isCovariantDerivativeOnUniv
  ext v
  rw [hsplit, hcov.add (ha.smul_section hs) (hb.smul_section hIs) (Set.mem_univ x),
    add_apply, hcov.leibniz_apply hs ha, hcov.leibniz_apply hIs hb,
    powerConnection_const_smul α k Complex.I hs]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hda, hdb, Pi.smul_apply]
  conv_rhs => rw [← Complex.re_add_im (g x), ← Complex.re_add_im (mvfderiv IB g x v)]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ) (E := PowerBundle P k x), a, b,
    Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  module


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
  generalize TauCeti.mpullback IB (IB.prod (𝓡 1)) (manifoldLocalSection Circle P x) α.val x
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
  have hD (Z : Π y : B, TangentSpace IB y) {y : B} (hy : y ∈ U') :
      powerConnection α k s y (Z y) = AssociatedBundle.mk Circle (σ y) (g Z y) := by
    rw [powerConnection_apply_frame α k hα hU' hσ hy ((hf' y hy).mdifferentiableAt (by norm_num))
      hs, hconv]
    simp only [hgdef, hAdef, Pi.add_apply, Pi.smul_apply']
  have hg1 {Z : Π y : B, TangentSpace IB y} (hZ : MDiffAt (T% Z) x) :
      MDifferentiableAt IB 𝓘(ℝ, PowerModel k) (fun y ↦ mvfderiv IB f y (Z y)) x :=
    mdifferentiableAt_mvfderiv_apply hfx (by norm_num) hZ
  -- The outer derivatives, by the local formula applied to `[σ, g W]`.
  have hout {Z W : Π y : B, TangentSpace IB y} (hW : MDiffAt (T% W) x) :
      powerConnection α k (fun y ↦ powerConnection α k s y (W y)) x (Z x) =
        AssociatedBundle.mk Circle (σ x) (mvfderiv IB (g W) x (Z x) +
          A x ![Z x] • ((Complex.I * k) • g W x)) := by
    rw [powerConnection_apply_frame α k hα hU' hσ hxU' ((hg1 hW).add ((hAZ hW).smul hkf))
      (fun y hy ↦ hD W hy), hconv]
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
    rw [← funext (PrincipalBundle.manifoldLocalSection_def Circle P x)]
    exact PrincipalBundle.contMDiffOn_manifoldLocalSection (IB := IB) (IG := 𝓡 1) (n := ∞) x
  have hU := (trivializationAt Circle P x).open_baseSet
  rw [curvatureOperator_powerConnection_of_frame α k hα hU hτ hxU
      ((contMDiffAt_section_iff x).1 hs) hsf hX hY,
    hα.curvature_apply_eq_mextDeriv_mpullback (hτ.contMDiffAt (hU.mem_nhds hxU))]

end SymplecticGeometry

end
