/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Connection
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection
import SymplecticGeometry.Analysis.InnerProductSpace.Basic
import SymplecticGeometry.Analysis.Normed.Module.InvNormSMul
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.ScalarOneForm
import SymplecticGeometry.Topology.FiberBundle.Associated.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Norm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Complexification

/-!
# Unit sections of the powers of a principal circle bundle

Let `P → B` be a smooth principal `Circle`-bundle, `α` a real one-form on its total space and
`k` an integer. This file treats sections of norm one of the complex line bundle
`PowerBundle P k`, and the connection `D_k = powerConnection α k` on them.

A smooth section `s` with no zero gives the smooth section `‖s‖⁻¹ • s` of norm one, for the
real scalar `‖s‖⁻¹` (`SymplecticGeometry.contMDiff_inv_norm_smul_and_norm_eq_one`). This needs
nothing of `PowerBundle P k` beyond its smooth metric: the library's
`ContMDiff.inv_norm_smul_bundle` (`Geometry/Manifold/VectorBundle/Riemannian/Norm.lean`) gives
the smoothness for every Riemannian bundle, and Mathlib's `norm_smul_inv_norm` the norm.

On a smooth section `u` of norm one, `D_k u = i β ⊗ u` for a smooth real one-form `β`
(`SymplecticGeometry.exists_powerConnection_eq_smul_of_norm_eq_one`), when `α` is a connection
form. The one-form is `β = ⟪i u, D_k u⟫` for the real inner product, that is
`Im ⟪u, D_k u⟫_ℂ`; at a point `y` and for any section `u`, the covector
`v ↦ ⟪i u y, D_k u y v⟫` is Tau Ceti's phase form `CovariantDerivative.phaseForm` of `u` for
`D_k` and the field `J = fun _ ↦ Complex.I • .id ℝ _` of multiplication by `i`. At each point,
`D_k u v` is orthogonal to `u`, since `D_k` is metric
(`isMetricCompatible_powerConnection`) and `⟪u, u⟫ = 1` near the point; in a complex line
this makes it the multiple `(i β(v)) • u`
(`SymplecticGeometry.powerConnection_eq_I_mul_phaseForm_smul`).
For smoothness, write `u = [σ, f]` in a local section `σ` of `P`. The local formula
`powerConnection_apply_frame` gives `β = ⟪i f, df⟫ + k σ^* α` there
(`SymplecticGeometry.phaseForm_powerConnection_apply_eq_frame`); with `σ` the preferred local
section at a point, the second term is smooth near it, and the first is of class `C^n` where `f`
is of class `C^(n+1)`. Only the values of `u` near the point enter, so the form is of class
`C^n` at every point where `u` is of class `C^(n+1)` and near which `u` has norm one
(`SymplecticGeometry.contMDiffAt_phaseForm_powerConnection`), as on the complement of
the zeros of a section. For a smooth section on the whole base, of any norm, the form is
smooth (`SymplecticGeometry.isSmoothForm_phaseForm_powerConnection`): `D_k` is a smooth connection
(`SymplecticGeometry.contMDiffCovariantDerivative_powerConnection`) and multiplication by `i` a
smooth field of endomorphisms (`TauCeti.contMDiff_smulIEquiv_bundle`), so Tau Ceti's
`CovariantDerivative.exists_smoothForm_eq_phaseForm` applies.

The curvature of `D_k` then gives `dβ = k F_α`, for `F_α` the curvature of `α`, at each point
near which `D_k u = (i β) • u`. There `D_k u = β ⊗ J u` for the multiplication `J` by `i`,
which commutes with `D_k` (`powerConnection_const_smul`), so the library's
`CovariantDerivative.curvatureOperator_eq_mextDeriv_smul_of_eventually_eq_smul` gives
`R(X, Y) u = (i dβ(X, Y)) • u` at the point, for a one-form `β` that need only be differentiable
there. Comparing with `curvatureOperator_powerConnection`, where `u`
has no zero, gives `dβ = k F_α` on vector fields, and so at the point, since Mathlib's
`FiberBundle.extend` extends every tangent vector to a vector field differentiable at its base
point. Hence a smooth section of `PowerBundle P k` with no zero makes `k F_α` exact.

For a section `s` that is differentiable and nonzero at `x`, with `ρ = ‖s‖` and `u = ‖s‖⁻¹ • s`,
the section `u` has norm one near `x`, so `D_k u x v = (i β_x v) • u x` for
`β_x` the phase form of `u` at `x`, and the Leibniz rule for `s = ρ • u`, which holds at
every point, gives `D_k s x v = (dρ_x v + i ρ(x) β_x v) • u x`
(`SymplecticGeometry.powerConnection_eq_smul_inv_norm_smul`).

## Main results

* `SymplecticGeometry.contMDiff_inv_norm_smul_and_norm_eq_one`: a smooth section `s` with no
  zero gives the smooth section `‖s‖⁻¹ • s` of norm one.
* `SymplecticGeometry.phaseForm_powerConnection_neg`: `u` and `-u` have the same phase form.
* `SymplecticGeometry.phaseForm_powerConnection_smul_of_eventuallyEq_one_or_neg_one`: `u` and
  `c • u` have the same phase form, for a real function `c` that is `1` near the point, or
  `-1` near it.
* `SymplecticGeometry.powerConnection_eq_I_mul_phaseForm_smul`: on a section `u` of
  norm one near `y`, `D_k u y v = (i β_y v) • u y` for the phase form `β_y` of `u` at `y`.
* `SymplecticGeometry.phaseForm_powerConnection_apply_eq_frame`: the form `⟪i s, D_k s⟫` in a
  local frame of `P`.
* `SymplecticGeometry.powerConnection_eq_I_mul_ofSubsingleton_smul`: the same identity, written
  with the phase form seen as an alternating map on one vector.
* `SymplecticGeometry.contMDiffAt_phaseForm_powerConnection`: for a connection form `α`
  and a section `u` of class `C^(n+1)` at `x` and of norm one near `x`, `⟪i u, D_k u⟫` is of
  class `C^n` at `x`.
* `SymplecticGeometry.isSmoothForm_phaseForm_powerConnection`: for a connection form `α`
  and a smooth section `u`, `⟪i u, D_k u⟫` is a smooth one-form.
* `SymplecticGeometry.exists_powerConnection_eq_smul_of_norm_eq_one`: for a connection form `α`
  and a smooth section `u` of norm one, there is a smooth real one-form `β` with
  `D_k u = (i β) • u`.
* `SymplecticGeometry.powerConnection_eq_smul_inv_norm_smul`: the local form of `D_k s` at a
  point where `s ≠ 0`, through the unit section `‖s‖⁻¹ • s`.
* `SymplecticGeometry.curvatureOperator_powerConnection_of_eq_smul`: if `D_k u = (i β) • u` near
  `x`, for `u` and `β` differentiable at `x`, then `R(X, Y) u = (i dβ(X, Y)) • u` at `x`.
* `SymplecticGeometry.mextDeriv_apply_eq_smul_curvature_of_powerConnection_eq_smul`: for a
  connection form `α`, `u` of class `C²` at `x` with `u x ≠ 0` and `β` differentiable at `x`, with
  `D_k u = (i β) • u` near `x`: `(dβ)_x = k (F_α)_x`.
* `SymplecticGeometry.mextDeriv_phaseForm_powerConnection_apply`: for `u` of class `C²`
  at `x` and of norm one near `x`, the form `β = ⟪i u, D_k u⟫` has `(dβ)_x = k (F_α)_x`.
* `SymplecticGeometry.mextDeriv_eq_smul_curvature_of_powerConnection_eq_smul`: for a connection
  form `α` and a `C²` section `u` with no zero and `D_k u = (i β) • u`, `dβ = k F_α`.
* `SymplecticGeometry.smul_curvature_mem_exactForms_of_ne_zero`: if `PowerBundle P k` has a
  smooth section with no zero, then `k F_α` is exact.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4.
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
-/

public section

noncomputable section

open Bundle Manifold TauCeti TauCeti.Manifold TauCeti.PrincipalBundle
open scoped Manifold ContDiff Topology InnerProductSpace

namespace SymplecticGeometry

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]

attribute [local instance] finrank_real_complex_fact'

variable (α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1) (k : ℤ)

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)] in
/-- A smooth section of `PowerBundle P k` with no zero, divided by its norm, is a smooth section
of norm one. -/
theorem contMDiff_inv_norm_smul_and_norm_eq_one {s : Π y, PowerBundle P k y}
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    (h0 : ∀ y, s y ≠ 0) :
    ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
        (fun y ↦ TotalSpace.mk' (PowerModel k) y (‖s y‖⁻¹ • s y)) ∧
      ∀ y, ‖‖s y‖⁻¹ • s y‖ = 1 :=
  ⟨hs.inv_norm_smul_bundle h0, fun y ↦ norm_smul_inv_norm (h0 y)⟩

variable [∀ b, Nonempty (P b)]

/-- The phase form for `D_k` and multiplication by `i` vanishes at a zero of the section. -/
theorem phaseForm_powerConnection_of_eq_zero {u : Π y, PowerBundle P k y} {y : B} (hy : u y = 0) :
    (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u y = 0 := by
  ext v
  simp [hy]

/-- The phase form for `D_k` and multiplication by `i` is even in the section: `u` and `-u` have
the same phase form. -/
@[simp]
theorem phaseForm_powerConnection_neg (u : Π y, PowerBundle P k y) (y : B) :
    (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) (-u) y =
      (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u y := by
  ext v
  simp

/-- The phase form at `y`, for `D_k` and multiplication by `i`, of a section differentiable at
`y` depends only on the germ of the section at `y`. -/
theorem phaseForm_powerConnection_congr_of_eventuallyEq {u u' : Π y, PowerBundle P k y} {y : B}
    (hu : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun z ↦ TotalSpace.mk' (PowerModel k) z (u z)) y)
    (h : u =ᶠ[𝓝 y] u') :
    (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u y =
      (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u' y := by
  have hu' : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun z ↦ TotalSpace.mk' (PowerModel k) z (u' z)) y :=
    hu.congr_of_eventuallyEq <| h.mono fun z hz ↦
      congrArg (TotalSpace.mk' (PowerModel k) z) hz.symm
  ext v
  rw [CovariantDerivative.phaseForm_apply, CovariantDerivative.phaseForm_apply, h.eq_of_nhds,
    (powerConnection α k).isCovariantDerivativeOn.congr_of_eventuallyEq hu hu' Filter.univ_mem h]

/-- Multiplying a section differentiable at `y` by a real function that is `1` near `y`, or `-1`
near `y`, does not change its phase form for `D_k` and multiplication by `i` at `y`. -/
theorem phaseForm_powerConnection_smul_of_eventuallyEq_one_or_neg_one
    {u : Π y, PowerBundle P k y} {c : B → ℝ} {y : B}
    (hu : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun z ↦ TotalSpace.mk' (PowerModel k) z (u z)) y)
    (hc : (∀ᶠ z in 𝓝 y, c z = 1) ∨ ∀ᶠ z in 𝓝 y, c z = -1) :
    (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) (fun z ↦ c z • u z) y =
      (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u y := by
  refine Eq.symm ?_
  rcases hc with hc | hc
  · have h (z : B) (hz : c z = 1) : u z = c z • u z := by rw [hz, one_smul]
    exact phaseForm_powerConnection_congr_of_eventuallyEq α k hu (hc.mono h)
  · have h (z : B) (hz : c z = -1) : u z = -(c z • u z) := by rw [hz, neg_one_smul, neg_neg]
    rw [← phaseForm_powerConnection_neg α k (fun z ↦ c z • u z)]
    exact phaseForm_powerConnection_congr_of_eventuallyEq α k hu (hc.mono h)

/-- On a section `u` of `PowerBundle P k` that is differentiable at `y` and has norm one near
`y`, the connection `D_k` acts at `y` by an imaginary multiple of `u y`:
`D_k u y v = (i β_y v) • u y`, for the phase form `β_y v = ⟪i u y, D_k u y v⟫`. -/
theorem powerConnection_eq_I_mul_phaseForm_smul {u : Π y, PowerBundle P k y} {y : B}
    (hu : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (u y)) y)
    (hnorm : ∀ᶠ z in 𝓝 y, ‖u z‖ = 1) (v : TangentSpace IB y) :
    powerConnection α k u y v =
      (Complex.I * ((powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u y v : ℂ)) •
        u y := by
  rw [CovariantDerivative.phaseForm_apply, smul_apply,
    ContinuousLinearMap.id_apply]
  refine eq_I_mul_real_inner_smul_of_real_inner_eq_zero (PowerBundle.finrank_eq_one P k y)
    hnorm.self_of_nhds ?_
  -- `D_k` is metric and `⟪u, u⟫ = 1` near `y`, so `D_k u y v` is orthogonal to `u y`.
  refine (isMetricCompatible_powerConnection α k
    ).inner_apply_self_eq_zero_of_eventuallyEq_const (c := 1) hu ?_ v
  filter_upwards [hnorm] with z hz
  rw [real_inner_self_eq_norm_sq, hz, one_pow]

/-- On a section `u` of `PowerBundle P k` that is differentiable at `y` and has norm one near
`y`, `D_k u y v = (i β_y(v)) • u y` for the phase form `β_y = ⟪i u y, D_k u y ·⟫`
at `y`, seen as an alternating map on one vector. -/
theorem powerConnection_eq_I_mul_ofSubsingleton_smul {u : Π y, PowerBundle P k y} {y : B}
    (hu : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (u y)) y)
    (hnorm : ∀ᶠ z in 𝓝 y, ‖u z‖ = 1) (v : TangentSpace IB y) :
    powerConnection α k u y v =
      (Complex.I * (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace IB y) ℝ (0 : Fin 1)
        ((powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u y) ![v] : ℂ)) • u y := by
  rw [powerConnection_eq_I_mul_phaseForm_smul α k hu hnorm v,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero]

/-- Let `σ` be a smooth section of `P` over an open set `U`, and `s = [σ, f]` on `U`, with `f`
differentiable at `x ∈ U` and `‖f x‖ = 1`. For a connection form `α`, the phase form
`v ↦ ⟪i s x, D_k s x v⟫` of `s` at `x` is `⟪i f x, df_x v⟫ + k (σ^* α)_x v`. -/
theorem phaseForm_powerConnection_apply_eq_frame (hα : IsCircleConnectionForm α)
    {σ : ∀ b, P b} {U : Set B} (hU : IsOpen U)
    (hσ : ContMDiffOn IB (IB.prod (𝓡 1)) ∞
      (fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, σ b⟩) U)
    {s : Π x, PowerBundle P k x} {f : B → PowerModel k} {x : B} (hx : x ∈ U)
    (hf : MDifferentiableAt IB 𝓘(ℝ, PowerModel k) f x)
    (hs : ∀ y ∈ U, s y = AssociatedBundle.mk Circle (σ y) (f y)) (hfn : ‖f x‖ = 1)
    (v : TangentSpace IB x) :
    (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) s x v =
      ⟪Complex.I • f x, mvfderiv IB f x v⟫_ℝ + k * TauCeti.mpullback IB (IB.prod (𝓡 1))
        (fun y ↦ ManifoldTotalSpace.homeomorph Circle P ⟨y, σ y⟩) α.val x ![v] := by
  rw [CovariantDerivative.phaseForm_apply, smul_apply,
    ContinuousLinearMap.id_apply, powerConnection_apply_frame α k hα
      ((hσ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) hf
      (Filter.eventually_of_mem (hU.mem_nhds hx) hs), hs x hx,
    ← AssociatedBundle.mk_smul_scalar, AssociatedBundle.inner_mk, inner_add_right,
    PowerModel.real_inner_eq_re_inner (_ • f x) (_ • f x), inner_smul_left, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hfn]
  simp

/-- For a connection form `α`, `n ≤ ∞`, and a section `u` of `PowerBundle P k` that is of class
`C^(n+1)` at `x` and has norm one near `x`, the real one-form `y ↦ ⟪i u y, D_k u y ·⟫` on the
base is of class `C^n` at `x`. -/
theorem contMDiffAt_phaseForm_powerConnection (hα : IsCircleConnectionForm α)
    {n : WithTop ℕ∞} (hn : n ≤ ∞) {u : Π y, PowerBundle P k y} {x : B}
    (hu : ContMDiffAt IB (IB.prod 𝓘(ℝ, PowerModel k)) (n + 1)
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (u y)) x)
    (hnorm : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 1]→L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (EB [⋀^Fin 1]→L[ℝ] ℝ)
        (E := fun y : B ↦ TangentSpace IB y [⋀^Fin 1]→L[ℝ] Trivial B ℝ y) y
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace IB y) ℝ (0 : Fin 1)
          ((powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u y))) x := by
  -- Near `x`, write `u = [τ, f]` in the preferred local section `τ` of `P` at `x`.
  set τ : ∀ y, P y := localSection Circle P x
  set e := trivializationAt (PowerModel k) (PowerBundle P k) x
  set f : B → PowerModel k := fun y ↦ (e ⟨y, u y⟩).2
  set U := (trivializationAt Circle P x).baseSet
  set A := TauCeti.mpullback IB (IB.prod (𝓡 1))
    (fun y ↦ ManifoldTotalSpace.homeomorph Circle P ⟨y, τ y⟩) α.val with hAdef
  have hxU : x ∈ U := mem_baseSet_trivializationAt Circle P x
  have hU : IsOpen U := (trivializationAt Circle P x).open_baseSet
  have heU : e.baseSet = U := AssociatedBundle.baseSet_trivializationAt x
  have hsf (y : B) (hy : y ∈ U) : u y = AssociatedBundle.mk Circle (τ y) (f y) := by
    rw [← AssociatedBundle.trivializationAt_symm_eq_mk hy]
    exact (e.symm_apply_apply_mk (heU ▸ hy) (u y)).symm
  have hτ : ContMDiffOn IB (IB.prod (𝓡 1)) ∞
      (fun y ↦ ManifoldTotalSpace.homeomorph Circle P ⟨y, τ y⟩) U := by
    rw [← funext (PrincipalBundle.manifoldLocalSection_def Circle P x)]
    exact PrincipalBundle.contMDiffOn_manifoldLocalSection (IB := IB) (IG := 𝓡 1) (n := ∞) x
  have hf : ContMDiffAt IB 𝓘(ℝ, PowerModel k) (n + 1) f x := (contMDiffAt_section_iff x).1 hu
  -- The two terms `⟪i f, df⟫` and `k τ^* α` of the local formula are of class `C^n`.
  have hA : ContMDiffAt IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 1]→L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (EB [⋀^Fin 1]→L[ℝ] ℝ) y (A y)) x :=
    (ContMDiffAt.mpullback_form (α.contMDiff _) (hτ.contMDiffAt (hU.mem_nhds hxU))
      (by simp)).of_le hn
  have hdf : ContMDiffAt IB (IB.prod 𝓘(ℝ, EB →L[ℝ] PowerModel k)) n
      (fun y ↦ TotalSpace.mk' (EB →L[ℝ] PowerModel k)
        (E := fun y : B ↦ TangentSpace IB y →L[ℝ] PowerModel k) y (mvfderiv IB f y)) x :=
    hf.contMDiffAt_totalSpaceMk_mvfderiv
  have hL : ContMDiffAt IB 𝓘(ℝ, PowerModel k →L[ℝ] ℝ) n
      (fun y ↦ innerSL ℝ (Complex.I • f y)) x :=
    ((innerSL ℝ).contMDiff.comp ((Complex.I • ContinuousLinearMap.id ℝ (PowerModel k)).contMDiff)
      ).contMDiffAt.comp x (hf.of_le le_self_add)
  have hLdf : ContMDiffAt IB (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (EB →L[ℝ] ℝ) (E := fun y : B ↦ TangentSpace IB y →L[ℝ] ℝ) y
        ((innerSL ℝ (Complex.I • f y)).comp (mvfderiv IB f y))) x := by
    rw [contMDiffAt_hom_bundle] at hdf ⊢
    refine ⟨hdf.1, (hL.clm_comp hdf.2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)⟩
    simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_assoc]
  refine ((contMDiffAt_ofSubsingleton_iff.2 hLdf).add_section
    (hA.const_smul_section (a := (k : ℝ)))).congr_of_eventuallyEq ?_
  -- Near `x`, the local formula in the frame `τ` computes the form.
  filter_upwards [hU.mem_nhds hxU, hnorm,
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hf.of_le le_add_self))]
    with y hy hny hfy
  have hfn : ‖f y‖ = 1 := by rw [← hny, hsf y hy, AssociatedBundle.norm_mk]
  simp only [TotalSpace.mk_inj]
  refine ContinuousAlternatingMap.ext_fin_one fun w ↦ ?_
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
    phaseForm_powerConnection_apply_eq_frame α k hα hU hτ hy (hfy.mdifferentiableAt one_ne_zero)
      hsf hfn, hAdef]

/-- For a connection form `α` and a smooth section `u` of `PowerBundle P k`, the real one-form
`v ↦ ⟪i u y, D_k u y v⟫` on the base is smooth. -/
theorem isSmoothForm_phaseForm_powerConnection [FiniteDimensional ℝ EB]
    (hα : IsCircleConnectionForm α) {u : Π y, PowerBundle P k y}
    (hu : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (u y))) :
    IsSmoothForm IB ∞ (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace IB y) ℝ
      (0 : Fin 1) ((powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u y)) := by
  have := contMDiffCovariantDerivative_powerConnection α k hα
  -- Multiplication by `i` is a smooth field of endomorphisms.
  have hJ : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k →L[ℝ] PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k →L[ℝ] PowerModel k)
        (E := fun z ↦ PowerBundle P k z →L[ℝ] PowerBundle P k z) y
        (Complex.I • .id ℝ (PowerBundle P k y))) := by
    convert contMDiff_smulIEquiv_bundle (IB := IB) (n := ∞) (G := PowerModel k)
      (W := PowerBundle P k) using 3 with y
    ext
    simp
  obtain ⟨θ, hθ⟩ := (powerConnection α k).exists_smoothForm_eq_phaseForm _ u hJ hu
  have hθ' : (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace IB y) ℝ (0 : Fin 1)
      ((powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u y)) = θ.val :=
    funext fun y ↦ ContinuousAlternatingMap.ext_fin_one fun v ↦ by
      rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero, hθ]
  exact hθ' ▸ θ.isSmoothForm

/-- **The connection one-form of a unit section.** Let `α` be a connection form and `u` a smooth
section of `PowerBundle P k` of norm one. Then there is a smooth real one-form `β` on the base
with `D_k u = (i β) • u`, that is `powerConnection α k u y v = (i β_y(v)) • u y`. -/
theorem exists_powerConnection_eq_smul_of_norm_eq_one (hα : IsCircleConnectionForm α)
    {u : Π y, PowerBundle P k y}
    (hu : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (u y)))
    (hnorm : ∀ y, ‖u y‖ = 1) :
    ∃ β : SmoothForm IB B ℝ 1, ∀ y (v : TangentSpace IB y),
      powerConnection α k u y v = (Complex.I * (β.val y ![v] : ℝ)) • u y := by
  -- `u` has norm one, so the pointwise lemma gives the smoothness of the form.
  refine ⟨⟨_, ((isSmoothForm_def _ _).2 fun x ↦ contMDiffAt_phaseForm_powerConnection α k hα
    le_rfl (hu x) (.of_forall hnorm)).mem_smoothBundleForms⟩, fun y v ↦ ?_⟩
  exact powerConnection_eq_I_mul_ofSubsingleton_smul α k ((hu y).mdifferentiableAt (by simp))
    (.of_forall hnorm) v

/-! ### The local form of `D_k s` where `s ≠ 0` -/

/-- **The local form of `D_k s` at a point where `s ≠ 0`.** Let `s` be a section of
`PowerBundle P k` that is differentiable at `x`, with `s x ≠ 0`. Write `ρ = ‖s‖` and let
`u = ‖s‖⁻¹ • s`, a section of norm one near `x`. Then `D_k s x v = (dρ_x v + i ρ(x) β_x v) • u x`,
where `β_x v = ⟪i u x, D_k u x v⟫` is the phase form of `u` for `D_k`. Only the
differentiability of `s` at `x` is assumed: `s` may vanish at other points. -/
theorem powerConnection_eq_smul_inv_norm_smul {s : Π y, PowerBundle P k y} {x : B}
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x)
    (hx : s x ≠ 0) (v : TangentSpace IB x) :
    powerConnection α k s x v =
      ((mvfderiv IB (fun y ↦ ‖s y‖) x v : ℝ) + Complex.I *
        ((‖s x‖ * (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
          (fun y ↦ ‖s y‖⁻¹ • s y) x v : ℝ) : ℂ)) •
          (‖s x‖⁻¹ • s x) := by
  set ρ : B → ℝ := fun y ↦ ‖s y‖
  set u : Π y, PowerBundle P k y := fun y ↦ ‖s y‖⁻¹ • s y
  have hρ : MDifferentiableAt IB 𝓘(ℝ) ρ x := hs.norm_bundle hx
  have hu : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (u y)) x :=
    hs.inv_norm_smul_bundle hx
  have hDu := powerConnection_eq_I_mul_phaseForm_smul α k hu
    (hρ.continuousAt.eventually_norm_inv_norm_smul_eq_one hx) v
  -- `s = ρ • u` everywhere: both sides vanish where `s` does.
  have hsu : s = ρ • u := by
    funext y
    by_cases h : s y = 0
    · simp [u, h]
    · simp [ρ, u, smul_inv_smul₀ (norm_ne_zero_iff.2 h)]
  set β := (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u x v
  -- The Leibniz rule for `s = ρ • u`.
  conv_lhs => rw [hsu]
  rw [(powerConnection α k).isCovariantDerivativeOnUniv.leibniz_apply hu hρ v, hDu, add_smul,
    add_comm, Complex.coe_smul]
  congr 1
  simp only [Complex.ofReal_mul, mul_smul, Complex.coe_smul]
  exact smul_comm (ρ x) Complex.I (β • u x)

/-! ### The curvature in a unit frame -/

/-- Let `u` be a section of `PowerBundle P k` and `β` a real one-form, both differentiable at `x`,
such that `D_k u = (i β) • u` near `x`. Then at `x` the curvature of `D_k` on `u`, along vector
fields `X`, `Y` differentiable at `x`, is `R(X, Y) u = (i (dβ)_x (X x, Y x)) • u x`. -/
theorem curvatureOperator_powerConnection_of_eq_smul {u : Π y, PowerBundle P k y} {x : B}
    (hu : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (u y)) x) {β : RoughForm IB B ℝ 1}
    (hβd : MDifferentiableAt IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (EB [⋀^Fin 1]→L[ℝ] ℝ) y (β y)) x)
    (hβ : ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace IB y,
      powerConnection α k u y v = (Complex.I * (β y ![v] : ℝ)) • u y)
    {X Y : Π y : B, TangentSpace IB y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    (powerConnection α k).curvatureOperator X Y u x =
      (Complex.I * (TauCeti.mextDeriv β x ![X x, Y x] : ℂ)) • u x := by
  -- The multiplication by `i` commutes with `D_k`, and `D_k u = β ⊗ (i u)` near `x`.
  have h := (powerConnection α k).curvatureOperator_eq_mextDeriv_smul_of_eventually_eq_smul
    (fun y ↦ Complex.I • ContinuousLinearMap.id ℝ (PowerBundle P k y)) hβd
    (by simpa using hu.const_smul_section Complex.I)
    (fun v ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply]
      exact congrArg (· v) (powerConnection_const_smul α k Complex.I hu))
    (hβ.mono fun y hy v ↦ by
      rw [hy, smul_apply, ContinuousLinearMap.id_apply, mul_comm, mul_smul, Complex.coe_smul]
      -- The values of `β` lie in `Trivial B ℝ y`, whose scalar action is that of `ℝ`.
      rfl) hX hY
  rw [h, smul_apply, ContinuousLinearMap.id_apply, mul_comm, mul_smul]
  -- The values of `mextDeriv β` lie in `Trivial B ℝ x`, whose scalar action is that of `ℝ`.
  exact (Complex.coe_smul _ _).symm

/-- **The curvature in a unit frame, at a point.** Let `α` be a connection form with curvature
`F_α`, `u` a section of `PowerBundle P k` of class `C²` at `x` with `u x ≠ 0`, and `β` a real
one-form, differentiable at `x`, with `D_k u = (i β) • u` near `x`. Then `(dβ)_x = k (F_α)_x`. -/
theorem mextDeriv_apply_eq_smul_curvature_of_powerConnection_eq_smul [CompleteSpace EB]
    [IB.Boundaryless] (hα : IsCircleConnectionForm α) {u : Π y, PowerBundle P k y} {x : B}
    (hu : ContMDiffAt IB (IB.prod 𝓘(ℝ, PowerModel k)) 2
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (u y)) x)
    (h0 : u x ≠ 0) {β : RoughForm IB B ℝ 1}
    (hβd : MDifferentiableAt IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (EB [⋀^Fin 1]→L[ℝ] ℝ) y (β y)) x)
    (hβ : ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace IB y,
      powerConnection α k u y v = (Complex.I * (β y ![v] : ℝ)) • u y) :
    TauCeti.mextDeriv β x = (k : ℝ) • hα.curvature.val x := by
  ext w
  -- Extend `w 0` and `w 1` to vector fields differentiable at `x`, and compare the two formulas
  -- for the curvature of `D_k` on `u`.
  set X : Π y : B, TangentSpace IB y := FiberBundle.extend EB (w 0)
  set Y : Π y : B, TangentSpace IB y := FiberBundle.extend EB (w 1)
  have hX : MDiffAt (T% X) x := FiberBundle.mdifferentiableAt_extend IB EB (w 0)
  have hY : MDiffAt (T% Y) x := FiberBundle.mdifferentiableAt_extend IB EB (w 1)
  have h := (curvatureOperator_powerConnection_of_eq_smul α k
    (hu.mdifferentiableAt two_ne_zero) hβd hβ hX hY).symm.trans
    (curvatureOperator_powerConnection α k hα hX hY hu)
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at h
  have hw : w = ![X x, Y x] := by
    ext i
    fin_cases i <;> simp [X, Y]
  rw [hw, ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← Complex.ofReal_inj,
    ← mul_right_inj' Complex.I_ne_zero, (h.resolve_right h0)]
  push_cast
  ring

/-- **The curvature in a unit frame.** Let `α` be a connection form with curvature `F_α`, and `u`
a section of `PowerBundle P k` of class `C²` with no zero, on which `D_k u = (i β) • u` for a
smooth real one-form `β`. Then `dβ = k F_α`. -/
theorem mextDeriv_eq_smul_curvature_of_powerConnection_eq_smul [CompleteSpace EB]
    [IB.Boundaryless] (hα : IsCircleConnectionForm α) {u : Π y, PowerBundle P k y}
    (hu : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) 2
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (u y)))
    (h0 : ∀ y, u y ≠ 0) {β : SmoothForm IB B ℝ 1}
    (hβ : ∀ y (v : TangentSpace IB y),
      powerConnection α k u y v = (Complex.I * (β.val y ![v] : ℝ)) • u y) :
    TauCeti.mextDeriv β.val = (k : ℝ) • hα.curvature.val :=
  funext fun x ↦ mextDeriv_apply_eq_smul_curvature_of_powerConnection_eq_smul α k hα (hu x) (h0 x)
    (β.mdifferentiableAt x) (.of_forall hβ)

/-- For a connection form `α` with curvature `F_α` and a section `u` of `PowerBundle P k` that is
of class `C²` at `x` and has norm one near `x`, the real one-form `β = ⟪i u, D_k u⟫` has
`(dβ)_x = k (F_α)_x`. -/
theorem mextDeriv_phaseForm_powerConnection_apply [CompleteSpace EB] [IB.Boundaryless]
    (hα : IsCircleConnectionForm α) {u : Π y, PowerBundle P k y} {x : B}
    (hu : ContMDiffAt IB (IB.prod 𝓘(ℝ, PowerModel k)) 2
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (u y)) x)
    (hnorm : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1) :
    TauCeti.mextDeriv (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace IB y) ℝ
      (0 : Fin 1) ((powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u y) :
        RoughForm IB B ℝ 1) x =
      (k : ℝ) • hα.curvature.val x := by
  refine mextDeriv_apply_eq_smul_curvature_of_powerConnection_eq_smul α k hα hu
    (fun h ↦ by simpa [h] using hnorm.self_of_nhds)
    ((contMDiffAt_phaseForm_powerConnection α k hα (n := 1) (by simp)
      (by rwa [one_add_one_eq_two]) hnorm).mdifferentiableAt one_ne_zero) ?_
  -- Near `x`, `u` is differentiable and has norm one near each point.
  filter_upwards [hnorm.eventually_nhds,
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hu.of_le (by simp))]
    with y hny huy v
  exact powerConnection_eq_I_mul_ofSubsingleton_smul α k (huy.mdifferentiableAt one_ne_zero) hny v

/-- If `PowerBundle P k` has a smooth section with no zero, then `k F_α` is exact, for a
connection form `α` with curvature `F_α`. -/
theorem smul_curvature_mem_exactForms_of_ne_zero [CompleteSpace EB] [IB.Boundaryless]
    (hα : IsCircleConnectionForm α) {s : Π y, PowerBundle P k y}
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    (h0 : ∀ y, s y ≠ 0) :
    (k : ℝ) • hα.curvature ∈ exactForms IB B 2 := by
  -- Divide `s` by its norm, and take the one-form `β` of the unit section.
  obtain ⟨hu, hnorm⟩ := contMDiff_inv_norm_smul_and_norm_eq_one k hs h0
  obtain ⟨β, hβ⟩ := exists_powerConnection_eq_smul_of_norm_eq_one α k hα hu hnorm
  rw [exactForms_succ, LinearMap.mem_range]
  refine ⟨β, Subtype.ext ?_⟩
  rw [mextDerivₗ_apply, mextDeriv_eq_smul_curvature_of_powerConnection_eq_smul α k hα
    (hu.of_le (by simp)) (fun y ↦ norm_ne_zero_iff.1 (by simp [hnorm y])) hβ,
    Submodule.coe_smul]
end SymplecticGeometry

end
