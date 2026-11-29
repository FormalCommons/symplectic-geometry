/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# Curvature on a section whose derivative is a scalar one-form times a parallel endomorphism

Let `∇` be a connection on a real vector bundle `V`, `J` a field of endomorphisms of `V` and `σ`
a section such that `∇ (J σ) = J (∇ σ)` at a point `x`. If near `x` the derivative of `σ` is
`∇_v σ = θ(v) J σ` for a real one-form `θ` that is differentiable at `x`, then at `x`

`R(X, Y) σ = dθ(X, Y) J σ`

(`CovariantDerivative.curvatureOperator_eq_mextDeriv_smul_of_eventually_eq_smul`). Expanding
`∇_X (θ(Y) J σ)` by the Leibniz rule gives `X(θ(Y)) J σ + θ(Y) θ(X) J (J σ)`; the quadratic terms
cancel in the antisymmetrization, and what is left is `dθ(X, Y) J σ` by Tau Ceti's
`TauCeti.mextDeriv_apply_one`.

For a complex line bundle with `J` the multiplication by `i`, this computes the curvature in a
local frame of norm one, where `∇ u = i θ ⊗ u`.

The computation is that of Tau Ceti's
`CovariantDerivative.curvatureOperator_addOneForm_smulRightOneForm` (applied to a connection that
kills `σ` near `x`), and the proof follows that proof. Tau Ceti's lemma asks for a smooth form on
the whole base; here `θ` is a `TauCeti.RoughForm`, only differentiable at `x`, and only the values
of `∇ σ` near `x` enter. The congruence step follows that of Tau Ceti's
`CovariantDerivative.curvatureOperator_eq_zero_of_eventually_cov_eq_zero`, the case `θ = 0`.

## Main results

* `CovariantDerivative.curvatureOperator_eq_mextDeriv_smul_of_eventually_eq_smul`: if
  `∇_v σ = θ(v) J σ` near `x` for a parallel `J`, then `R(X, Y) σ = dθ(X, Y) J σ` at `x`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience,
  1963, Chapter II, §5 (the structure equation of a connection).
-/

public section

noncomputable section

open Bundle Filter TauCeti
open scoped Manifold Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- **Curvature on a section with `∇ σ = θ ⊗ J σ` near a point.** Let `J` be a field of
endomorphisms of `V` and `σ` a section such that `J σ` is differentiable at `x` with
`∇_v (J σ) = J ∇_v σ` there. If `∇_v σ = θ(v) J σ` near `x`, for a real one-form `θ`
differentiable at `x`, then for vector fields `X`, `Y` differentiable at `x`,

`R(X, Y) σ = dθ(X, Y) J σ` at `x`. -/
theorem curvatureOperator_eq_mextDeriv_smul_of_eventually_eq_smul
    (cov : _root_.CovariantDerivative I F V) {θ : RoughForm I M ℝ 1}
    (J : Π x : M, V x →L[ℝ] V x) {σ : Π x : M, V x} {x : M}
    (hθ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (θ y)) x)
    (hJσ : MDiffAt (T% (fun y ↦ J y (σ y))) x)
    (hJ : ∀ v, cov (fun y ↦ J y (σ y)) x v = J x (cov σ x v))
    (hσ : ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y, cov σ y v = θ y ![v] • J y (σ y))
    {X Y : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov.curvatureOperator X Y σ x = mextDeriv θ x ![X x, Y x] • J x (σ x) := by
  -- The coefficients `θ(Z)` are differentiable at `x`.
  have hf {Z : Π y : M, TangentSpace I y} (hZ : MDiffAt (T% Z) x) :
      MDifferentiableAt I 𝓘(ℝ) (fun y ↦ θ y ![Z y]) x :=
    RoughForm.mdifferentiableAt_apply_one hθ hZ
  -- Near `x`, `∇ σ` along `Z` is the section `θ(Z) • J σ`.
  have hloc (Z : Π y : M, TangentSpace I y) :
      ∀ᶠ y in 𝓝 x, cov σ y (Z y) = ((fun y ↦ θ y ![Z y]) • fun y ↦ J y (σ y)) y :=
    hσ.mono fun y hy ↦ hy (Z y)
  -- Differentiate `θ(Z) • J σ` with the Leibniz rule and the parallelism of `J`.
  have hcomp {Z : Π y : M, TangentSpace I y} (hZ : MDiffAt (T% Z) x) (v : TangentSpace I x) :
      cov (fun y ↦ cov σ y (Z y)) x v =
        (θ x ![Z x] * θ x ![v]) • J x (J x (σ x)) +
          mvfderiv I (fun y ↦ θ y ![Z y]) x v • J x (σ x) := by
    have hd := (hf hZ).smul_section hJσ
    have hd' : MDiffAt (T% (fun y ↦ cov σ y (Z y))) x :=
      hd.congr_of_eventuallyEq ((hloc Z).mono fun y hy ↦ by simp only [hy])
    rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hd' hd univ_mem (hloc Z),
      cov.isCovariantDerivativeOnUniv.leibniz_apply hJσ (hf hZ), hJ, hσ.self_of_nhds, map_smul,
      smul_smul]
  rw [curvatureOperator_apply, hcomp hY, hcomp hX, hσ.self_of_nhds,
    mextDeriv_apply_one hθ hX hY]
  module

end CovariantDerivative

end
