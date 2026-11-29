/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Connection
public import TauCeti.Geometry.Manifold.DeRham.Basic
import SymplecticGeometry.Analysis.InnerProductSpace.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Basic
import SymplecticGeometry.Topology.FiberBundle.Associated.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Norm
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic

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
`v ↦ ⟪i u y, D_k u y v⟫` is `SymplecticGeometry.connectionCovector α k u y`. At each point,
`D_k u v` is orthogonal to `u`, since `D_k` is metric
(`isMetricCompatible_powerConnection`) and `⟪u, u⟫ = 1` near the point; in a complex line
this makes it the multiple `(i β(v)) • u`
(`SymplecticGeometry.powerConnection_eq_I_mul_real_inner_smul`).
For smoothness, write `u = [σ, f]` in a local section `σ` of `P`. The local formula
`powerConnection_apply_frame` gives `β = ⟪i f, df⟫ + k σ^* α` there
(`SymplecticGeometry.real_inner_I_smul_powerConnection_eq_frame`); with `σ` the preferred local
section at a point, the second term is smooth near it, and the first is of class `C^n` where `f`
is of class `C^(n+1)`. Only the values of `u` near the point enter, so the form is of class
`C^n` at every point where `u` is of class `C^(n+1)` and near which `u` has norm one
(`SymplecticGeometry.contMDiffAt_real_inner_I_smul_powerConnection`), as on the complement of
the zeros of a section; for a smooth unit section on the whole base it is a smooth form
(`SymplecticGeometry.isSmoothForm_real_inner_I_smul_powerConnection`).

The curvature of `D_k` then gives `dβ = k F_α`, for `F_α` the curvature of `α`, at each point
near which `D_k u = (i β) • u`. There `D_k u` along a vector field `Z` is the section
`β(Z) • (i u)`. The Leibniz rule of `D_k`, together with `powerConnection_const_smul` for the
factor `i`, computes `D_X (β(Y) • (i u)) = (X β(Y)) • (i u) - β(X) β(Y) • u` at the point, so
`R(X, Y) u = (i (X β(Y) - Y β(X) - β([X, Y]))) • u = (i dβ(X, Y)) • u` by Tau Ceti's
`TauCeti.mextDeriv_apply_one`. This is the computation of Tau Ceti's
`CovariantDerivative.curvatureOperator_addOneForm_smulRightOneForm`, done here for a one-form
`β` that need only be differentiable at the point, since that lemma asks for a smooth form on
the whole base. Comparing with `curvatureOperator_powerConnection`, where `u`
has no zero, gives `dβ = k F_α` on vector fields, and so at the point, since Mathlib's
`FiberBundle.extend` extends every tangent vector to a vector field differentiable at its base
point. Hence a smooth section of `PowerBundle P k` with no zero makes `k F_α` exact.

For a section `s` that is differentiable and nonzero at `x`, with `ρ = ‖s‖` and `u = ‖s‖⁻¹ • s`,
the section `u` has norm one near `x`, so `D_k u x v = (i β_x v) • u x` for
`β_x = connectionCovector α k u x`, and the Leibniz rule for `s = ρ • u`, which holds at every
point, gives `D_k s x v = (dρ_x v + i ρ(x) β_x v) • u x`
(`SymplecticGeometry.powerConnection_eq_smul_inv_norm_smul`).

## Main definitions

* `SymplecticGeometry.connectionCovector`: the real covector `v ↦ ⟪i u y, D_k u y v⟫` of a
  section `u` at a point `y`.

## Main results

* `SymplecticGeometry.contMDiff_inv_norm_smul_and_norm_eq_one`: a smooth section `s` with no
  zero gives the smooth section `‖s‖⁻¹ • s` of norm one.
* `SymplecticGeometry.powerConnection_eq_I_mul_real_inner_smul`: on a section `u` of norm one
  near `y`, `D_k u y v = (i β_y v) • u y` for `β_y = connectionCovector α k u y`.
* `SymplecticGeometry.real_inner_I_smul_powerConnection_eq_frame`: the form `⟪i s, D_k s⟫` in a
  local frame of `P`.
* `SymplecticGeometry.powerConnection_eq_I_mul_ofSubsingleton_smul`: the same identity, written
  with the connection covector seen as an alternating map on one vector.
* `SymplecticGeometry.contMDiffAt_real_inner_I_smul_powerConnection`: for a connection form `α`
  and a section `u` of class `C^(n+1)` at `x` and of norm one near `x`, `⟪i u, D_k u⟫` is of
  class `C^n` at `x`.
* `SymplecticGeometry.isSmoothForm_real_inner_I_smul_powerConnection`: for a connection form `α`
  and a smooth section `u` of norm one, `⟪i u, D_k u⟫` is a smooth one-form.
* `SymplecticGeometry.exists_powerConnection_eq_smul_of_norm_eq_one`: for a connection form `α`
  and a smooth section `u` of norm one, there is a smooth real one-form `β` with
  `D_k u = (i β) • u`.
* `SymplecticGeometry.powerConnection_inv_norm_smul_eq_I_mul_connectionCovector_smul`,
  `SymplecticGeometry.powerConnection_eq_smul_inv_norm_smul`: the local form of `D_k s` at a
  point where `s ≠ 0`, through the unit section `‖s‖⁻¹ • s`.
* `SymplecticGeometry.curvatureOperator_powerConnection_of_eq_smul`: if `D_k u = (i β) • u` near
  `x`, for `u` and `β` differentiable at `x`, then `R(X, Y) u = (i dβ(X, Y)) • u` at `x`.
* `SymplecticGeometry.mextDeriv_apply_eq_smul_curvature_of_powerConnection_eq_smul`: for a
  connection form `α`, `u` of class `C²` at `x` with `u x ≠ 0` and `β` differentiable at `x`, with
  `D_k u = (i β) • u` near `x`: `(dβ)_x = k (F_α)_x`.
* `SymplecticGeometry.mextDeriv_real_inner_I_smul_powerConnection_apply`: for `u` of class `C²`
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

/-- The **connection covector** of a section `u` of `PowerBundle P k` at a point `y`: the real
covector `v ↦ ⟪i u y, D_k u y v⟫` on the tangent space at `y`, for `D_k = powerConnection α k`
and the real inner product of the fibre. Where `u` is differentiable at `y` and has norm one
near `y`, it gives `D_k u y v = (i β_y v) • u y` for `β_y = connectionCovector α k u y`
(`powerConnection_eq_I_mul_real_inner_smul`). -/
def connectionCovector (u : Π y, PowerBundle P k y) (y : B) : TangentSpace IB y →L[ℝ] ℝ :=
  innerSL ℝ (Complex.I • u y) ∘L powerConnection α k u y

theorem connectionCovector_def (u : Π y, PowerBundle P k y) (y : B) :
    connectionCovector α k u y = innerSL ℝ (Complex.I • u y) ∘L powerConnection α k u y :=
  (rfl)

theorem connectionCovector_apply (u : Π y, PowerBundle P k y) (y : B) (v : TangentSpace IB y) :
    connectionCovector α k u y v = ⟪Complex.I • u y, powerConnection α k u y v⟫_ℝ := by
  rw [connectionCovector_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply]

/-- The connection covector vanishes at a zero of the section. -/
theorem connectionCovector_of_eq_zero {u : Π y, PowerBundle P k y} {y : B} (hy : u y = 0) :
    connectionCovector α k u y = 0 := by
  ext v
  simp [connectionCovector_apply, hy]

/-- On a section `u` of `PowerBundle P k` that is differentiable at `y` and has norm one near
`y`, the connection `D_k` acts at `y` by an imaginary multiple of `u y`:
`D_k u y v = (i β_y v) • u y`, for the connection covector `β_y v = ⟪i u y, D_k u y v⟫`. -/
theorem powerConnection_eq_I_mul_real_inner_smul {u : Π y, PowerBundle P k y} {y : B}
    (hu : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (u y)) y)
    (hnorm : ∀ᶠ z in 𝓝 y, ‖u z‖ = 1) (v : TangentSpace IB y) :
    powerConnection α k u y v =
      (Complex.I * (connectionCovector α k u y v : ℂ)) • u y := by
  rw [connectionCovector_apply]
  refine eq_I_mul_real_inner_smul_of_real_inner_eq_zero (PowerBundle.finrank_eq_one P k y)
    hnorm.self_of_nhds ?_
  -- `D_k` is metric and `⟪u, u⟫ = 1` near `y`, so `D_k u y v` is orthogonal to `u y`.
  refine (isMetricCompatible_powerConnection α k
    ).inner_apply_self_eq_zero_of_eventuallyEq_const (c := 1) hu ?_ v
  filter_upwards [hnorm] with z hz
  rw [real_inner_self_eq_norm_sq, hz, one_pow]

/-- On a section `u` of `PowerBundle P k` that is differentiable at `y` and has norm one near
`y`, `D_k u y v = (i β_y(v)) • u y` for the connection covector `β_y = ⟪i u y, D_k u y ·⟫`
at `y`, seen as an alternating map on one vector. -/
theorem powerConnection_eq_I_mul_ofSubsingleton_smul {u : Π y, PowerBundle P k y} {y : B}
    (hu : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (u y)) y)
    (hnorm : ∀ᶠ z in 𝓝 y, ‖u z‖ = 1) (v : TangentSpace IB y) :
    powerConnection α k u y v =
      (Complex.I * (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace IB y) ℝ (0 : Fin 1)
        (connectionCovector α k u y) ![v] : ℂ)) • u y := by
  rw [powerConnection_eq_I_mul_real_inner_smul α k hu hnorm v,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero]

/-- Let `σ` be a smooth section of `P` over an open set `U`, and `s = [σ, f]` on `U`, with `f`
differentiable at `x ∈ U` and `‖f x‖ = 1`. For a connection form `α`, the connection covector
`v ↦ ⟪i s x, D_k s x v⟫` of `s` at `x` is `⟪i f x, df_x v⟫ + k (σ^* α)_x v`. -/
theorem real_inner_I_smul_powerConnection_eq_frame (hα : IsCircleConnectionForm α)
    {σ : ∀ b, P b} {U : Set B} (hU : IsOpen U)
    (hσ : ContMDiffOn IB (IB.prod (𝓡 1)) ∞
      (fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, σ b⟩) U)
    {s : Π x, PowerBundle P k x} {f : B → PowerModel k} {x : B} (hx : x ∈ U)
    (hf : MDifferentiableAt IB 𝓘(ℝ, PowerModel k) f x)
    (hs : ∀ y ∈ U, s y = AssociatedBundle.mk Circle (σ y) (f y)) (hfn : ‖f x‖ = 1)
    (v : TangentSpace IB x) :
    connectionCovector α k s x v =
      ⟪Complex.I • f x, mvfderiv IB f x v⟫_ℝ + k * TauCeti.mpullback IB (IB.prod (𝓡 1))
        (fun y ↦ ManifoldTotalSpace.homeomorph Circle P ⟨y, σ y⟩) α.val x ![v] := by
  rw [connectionCovector_apply, powerConnection_apply_frame α k hα hU hσ hx hf hs, hs x hx,
    ← AssociatedBundle.mk_smul_scalar, AssociatedBundle.inner_mk, inner_add_right,
    PowerModel.real_inner_eq_re_inner (_ • f x) (_ • f x), inner_smul_left, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hfn]
  simp

/-- For a connection form `α`, `n ≤ ∞`, and a section `u` of `PowerBundle P k` that is of class
`C^(n+1)` at `x` and has norm one near `x`, the real one-form `y ↦ ⟪i u y, D_k u y ·⟫` on the
base is of class `C^n` at `x`. -/
theorem contMDiffAt_real_inner_I_smul_powerConnection (hα : IsCircleConnectionForm α)
    {n : WithTop ℕ∞} (hn : n ≤ ∞) {u : Π y, PowerBundle P k y} {x : B}
    (hu : ContMDiffAt IB (IB.prod 𝓘(ℝ, PowerModel k)) (n + 1)
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (u y)) x)
    (hnorm : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 1]→L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (EB [⋀^Fin 1]→L[ℝ] ℝ)
        (E := fun y : B ↦ TangentSpace IB y [⋀^Fin 1]→L[ℝ] Trivial B ℝ y) y
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace IB y) ℝ (0 : Fin 1)
          (connectionCovector α k u y))) x := by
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
  have hw (w : Fin 1 → TangentSpace IB y) : w = ![w 0] :=
    funext fun i ↦ by rw [Matrix.cons_val_fin_one, Subsingleton.elim i 0]
  simp only [TotalSpace.mk_inj]
  refine ContinuousAlternatingMap.ext fun w ↦ ?_
  rw [hw w]
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
    real_inner_I_smul_powerConnection_eq_frame α k hα hU hτ hy (hfy.mdifferentiableAt one_ne_zero)
      hsf hfn, hAdef]

/-- For a connection form `α` and a smooth section `u` of `PowerBundle P k` of norm one, the
real one-form `v ↦ ⟪i u y, D_k u y v⟫` on the base is smooth. -/
theorem isSmoothForm_real_inner_I_smul_powerConnection (hα : IsCircleConnectionForm α)
    {u : Π y, PowerBundle P k y}
    (hu : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (u y)))
    (hnorm : ∀ y, ‖u y‖ = 1) :
    IsSmoothForm IB ∞ (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace IB y) ℝ
      (0 : Fin 1) (connectionCovector α k u y)) :=
  (isSmoothForm_def _ _).2 fun x ↦
    contMDiffAt_real_inner_I_smul_powerConnection α k hα le_rfl (hu x) (.of_forall hnorm)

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
  refine ⟨⟨_, (isSmoothForm_real_inner_I_smul_powerConnection α k hα hu hnorm
    ).mem_smoothBundleForms⟩, fun y v ↦ ?_⟩
  exact powerConnection_eq_I_mul_ofSubsingleton_smul α k ((hu y).mdifferentiableAt (by simp))
    (.of_forall hnorm) v

/-! ### The local form of `D_k s` where `s ≠ 0` -/

/-- Let `s` be a section of `PowerBundle P k` that is differentiable at `x`, with `s x ≠ 0`. The
unit section `u = ‖s‖⁻¹ • s` has norm one near `x`, so its covariant derivative at `x` is an
imaginary multiple of `u x`: `D_k u x v = (i β_x v) • u x`, where
`β_x = connectionCovector α k u x`. -/
theorem powerConnection_inv_norm_smul_eq_I_mul_connectionCovector_smul
    {s : Π y, PowerBundle P k y} {x : B}
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x)
    (hx : s x ≠ 0) (v : TangentSpace IB x) :
    powerConnection α k (fun y ↦ ‖s y‖⁻¹ • s y) x v =
      (Complex.I * (connectionCovector α k (fun y ↦ ‖s y‖⁻¹ • s y) x v : ℂ)) •
        (‖s x‖⁻¹ • s x) := by
  have hρ : MDifferentiableAt IB 𝓘(ℝ) (fun y ↦ ‖s y‖) x := hs.norm_bundle hx
  have hρx : ‖s x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  refine powerConnection_eq_I_mul_real_inner_smul α k
    (((differentiableAt_inv hρx).mdifferentiableAt.comp x hρ).smul_section hs) ?_ v
  filter_upwards [hρ.continuousAt.eventually_ne hρx] with y hy
  exact norm_smul_inv_norm (𝕜 := ℝ) (norm_ne_zero_iff.1 hy)

/-- **The local form of `D_k s` at a point where `s ≠ 0`.** Let `s` be a section of
`PowerBundle P k` that is differentiable at `x`, with `s x ≠ 0`. Write `ρ = ‖s‖` and let
`u = ‖s‖⁻¹ • s`, a section of norm one near `x`. Then `D_k s x v = (dρ_x v + i ρ(x) β_x v) • u x`,
where `β_x v = ⟪i u x, D_k u x v⟫` is `connectionCovector α k u x v`. Only the
differentiability of `s` at `x` is assumed: `s` may vanish at other points. -/
theorem powerConnection_eq_smul_inv_norm_smul {s : Π y, PowerBundle P k y} {x : B}
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x)
    (hx : s x ≠ 0) (v : TangentSpace IB x) :
    powerConnection α k s x v =
      ((mvfderiv IB (fun y ↦ ‖s y‖) x v : ℝ) + Complex.I *
        ((‖s x‖ * connectionCovector α k (fun y ↦ ‖s y‖⁻¹ • s y) x v : ℝ) : ℂ)) •
          (‖s x‖⁻¹ • s x) := by
  have hDu := powerConnection_inv_norm_smul_eq_I_mul_connectionCovector_smul α k hs hx v
  set ρ : B → ℝ := fun y ↦ ‖s y‖
  set u : Π y, PowerBundle P k y := fun y ↦ ‖s y‖⁻¹ • s y
  have hρ : MDifferentiableAt IB 𝓘(ℝ) ρ x := hs.norm_bundle hx
  have hρx : ρ x ≠ 0 := norm_ne_zero_iff.2 hx
  have hu : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (u y)) x :=
    ((differentiableAt_inv hρx).mdifferentiableAt.comp x hρ).smul_section hs
  -- `s = ρ • u` everywhere: both sides vanish where `s` does.
  have hsu : s = ρ • u := by
    funext y
    by_cases h : s y = 0
    · simp [u, h]
    · simp [ρ, u, smul_inv_smul₀ (norm_ne_zero_iff.2 h)]
  set β := connectionCovector α k u x v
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
  have hcov := (powerConnection α k).isCovariantDerivativeOnUniv
  have hiu : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y ((Complex.I • u) y)) x := by
    simpa only [Pi.smul_apply] using hu.const_smul_section Complex.I
  -- The coefficients `β(Z)` are differentiable at `x`.
  have hf {Z : Π y : B, TangentSpace IB y} (hZ : MDiffAt (T% Z) x) :
      MDifferentiableAt IB 𝓘(ℝ) (fun y ↦ β y ![Z y]) x :=
    RoughForm.mdifferentiableAt_apply_one hβd hZ
  -- Near `x`, `D_k u` along `Z` is the section `β(Z) • (i u)`.
  have hloc (Z : Π y : B, TangentSpace IB y) :
      ∀ᶠ y in 𝓝 x,
        powerConnection α k u y (Z y) = ((fun y ↦ β y ![Z y]) • (Complex.I • u)) y := by
    filter_upwards [hβ] with y hy
    rw [hy, Pi.smul_apply', Pi.smul_apply, mul_comm, mul_smul, Complex.coe_smul]
    -- The values of `β` lie in `Trivial B ℝ y`, whose scalar action is that of `ℝ`.
    rfl
  -- The real scalars of `PowerBundle P k` act as their complex images.
  have hr (r : ℝ) (w : PowerBundle P k x) : r • w = (r : ℂ) • w := (Complex.coe_smul r w).symm
  -- Differentiate `β(Z) • (i u)` with the Leibniz rule and the complex linearity of `D_k`.
  have hcomp {Z : Π y : B, TangentSpace IB y} (hZ : MDiffAt (T% Z) x) (v : TangentSpace IB x) :
      powerConnection α k (fun y ↦ powerConnection α k u y (Z y)) x v =
        (-(β x ![Z x] * β x ![v] : ℂ) +
          Complex.I * (mvfderiv IB (fun y ↦ β y ![Z y]) x v : ℂ)) • u x := by
    have hd := (hf hZ).smul_section hiu
    have hd' : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
        (fun y ↦ TotalSpace.mk' (PowerModel k) y (powerConnection α k u y (Z y))) x :=
      hd.congr_of_eventuallyEq ((hloc Z).mono fun y hy ↦ by simp only [hy])
    rw [hcov.congr_of_eventuallyEq hd' hd Filter.univ_mem (hloc Z), hcov.leibniz_apply hiu (hf hZ),
      powerConnection_const_smul α k Complex.I hu, Pi.smul_apply, smul_apply, hβ.self_of_nhds,
      hr, hr, smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1
    linear_combination ((β x ![Z x] : ℂ) * (β x ![v] : ℂ)) * Complex.I_mul_I
  rw [CovariantDerivative.curvatureOperator_apply, hcomp hY, hcomp hX, hβ.self_of_nhds,
    TauCeti.mextDeriv_apply_one hβd hX hY, ← sub_smul, ← sub_smul]
  congr 1
  push_cast
  ring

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
theorem mextDeriv_real_inner_I_smul_powerConnection_apply [CompleteSpace EB] [IB.Boundaryless]
    (hα : IsCircleConnectionForm α) {u : Π y, PowerBundle P k y} {x : B}
    (hu : ContMDiffAt IB (IB.prod 𝓘(ℝ, PowerModel k)) 2
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (u y)) x)
    (hnorm : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1) :
    TauCeti.mextDeriv (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace IB y) ℝ
      (0 : Fin 1) (connectionCovector α k u y) :
        RoughForm IB B ℝ 1) x =
      (k : ℝ) • hα.curvature.val x := by
  refine mextDeriv_apply_eq_smul_curvature_of_powerConnection_eq_smul α k hα hu
    (fun h ↦ by simpa [h] using hnorm.self_of_nhds)
    ((contMDiffAt_real_inner_I_smul_powerConnection α k hα (n := 1) (by simp)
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
