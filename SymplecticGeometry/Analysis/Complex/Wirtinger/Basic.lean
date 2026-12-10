/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import SymplecticGeometry.Analysis.Normed.Operator.ComplexLinearPart
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import SymplecticGeometry.Analysis.Calculus.ContDiff.Bounds
import SymplecticGeometry.Analysis.Calculus.FDeriv.WithLp
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Analysis.Normed.Lp.PiLp
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Complex.Wirtinger.Inverse
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Basic facts of Wirtinger calculus

Facts about the Wirtinger derivatives `∂` and `\bar∂` that Tau Ceti's
`TauCeti.Analysis.Complex.Wirtinger.Basic` does not state.

## Main results

* `TauCeti.wirtingerDeriv_of_notMem_tsupport`: `∂g` vanishes off the topological support of `g`.
  The proof is that of Tau Ceti's `TauCeti.conjWirtingerDeriv_of_notMem_tsupport`, for `∂` in
  place of `\bar∂`.
* `TauCeti.tsupport_conjWirtingerDeriv_apply_subset`, `HasCompactSupport.conjWirtingerDeriv_apply`:
  `\bar∂g(·) v` vanishes off the topological support of `g`, so it has compact support with `g`.
  The first is Tau Ceti's `TauCeti.tsupport_conjWirtingerDeriv_subset` evaluated at `v`.
* `MeasureTheory.LocallyIntegrableOn.integrable_mul_conjWirtingerDeriv`: a function locally
  integrable on `D` times `\bar∂θ(·) v`, for `θ` of class `C¹` with compact support in `D`, is
  integrable on `D`.
* `TauCeti.conjWirtingerDeriv_zero_of_not_differentiableAt`: `\bar∂g(x) = 0` where `g` is not
  real differentiable, as for Mathlib's `fderiv_zero_of_not_differentiableAt`.
* `TauCeti.wirtingerDeriv_comp`: `∂(φ ∘ g)(x) = dφ(g x) ∘ ∂g(x)` for `φ` complex differentiable
  at `g x`. The proof is that of Tau Ceti's `TauCeti.conjWirtingerDeriv_comp`, for `∂` in place
  of `\bar∂`.
* `ContinuousLinearMap.wirtingerDeriv_comp_left`: `∂(L ∘ g) = L ∘ ∂g` for a continuous
  complex-linear `L`, the analogue of Tau Ceti's `ContinuousLinearMap.conjWirtingerDeriv_comp_left`
  and derived from `TauCeti.wirtingerDeriv_comp` as that one is from Tau Ceti's chain rule.
* `TauCeti.trace_wirtingerDeriv_eq_sum`: for `X : V → V` and a basis `b`, the complex trace of
  `∂X(x)` is `∑ₖ ∂(b.coord k ∘ X)(x) (b k)`.
* `TauCeti.wirtingerDeriv_comp_smul`, `TauCeti.conjWirtingerDeriv_comp_smul`: after a complex
  dilation, `∂(g (c ·))(x) = c ∂g(c x)` and `\bar∂(g (c ·))(x) = conj c \bar∂g(c x)`, for every
  `g`. The proofs are those of Tau Ceti's `TauCeti.wirtingerDeriv_comp_mul_left` and
  `TauCeti.conjWirtingerDeriv_comp_mul_left`, on a complex vector space in place of `ℂ`.
* `TauCeti.wirtingerDeriv_inv_apply`, `TauCeti.wirtingerDeriv_div_apply`: for complex-valued
  functions, `∂(h⁻¹) = -∂h / h²`, and the quotient rule `∂(f / h) = (∂f h - f ∂h) / h²`, where
  `h` does not vanish; the first from `TauCeti.wirtingerDeriv_comp`, the second from it and Tau
  Ceti's product rule `TauCeti.wirtingerDeriv_smul_apply`.
* `TauCeti.conjWirtingerDeriv_inv_apply`, `TauCeti.conjWirtingerDeriv_div_apply`: the same rules
  for `\bar∂`; the first is the scalar case of Tau Ceti's `TauCeti.conjWirtingerDeriv_ringInverse`,
  the second follows from it and `TauCeti.conjWirtingerDeriv_smul_apply`.
* `TauCeti.wirtingerDeriv_cexp_apply`: the chain rule `∂(exp ∘ g) = exp (g x) ∂g`.
* `TauCeti.norm_conjWirtingerDeriv_inv_le`: so `‖\bar∂(h⁻¹)(x)‖ ≤ ‖(h x)⁻¹‖² ‖\bar∂h(x)‖`.
* `TauCeti.proj_comp_conjWirtingerDeriv`, `TauCeti.proj_comp_wirtingerDeriv`: for a map `F` into
  `EuclideanSpace ℂ ι`, coordinate `i` of `\bar∂F` (of `∂F`) is `\bar∂` (`∂`) of the coordinate
  function `fun y ↦ F y i`.
  `TauCeti.conjWirtingerDeriv_euclidean_apply` and `TauCeti.wirtingerDeriv_euclidean_apply` are
  the same identities applied to a vector.
* `TauCeti.fderiv_apply_eq_sum_wirtingerDeriv_add_sum_conjWirtingerDeriv`: on
  `EuclideanSpace ℂ σ`, `Dg(z) v = ∑ⱼ vⱼ ∂g/∂zⱼ (z) + ∑ⱼ v̄ⱼ ∂g/∂z̄ⱼ (z)`.
* `TauCeti.norm_wirtingerDeriv_apply_single_le`: on `EuclideanSpace ℂ σ`, `‖∂g(z) eᵢ‖ ≤ ‖Dg(z)‖`
  for each coordinate vector `eᵢ`, by Tau Ceti's `TauCeti.norm_wirtingerDeriv_apply_le`.
* `TauCeti.wirtingerCoordsCLM`: the continuous real-linear map that sends a real-linear form
  `L` on `EuclideanSpace ℂ σ` to the vector `(L.complexLinearPart eᵢ)ᵢ`, so that it sends `Dg(z)`
  to the vector of the `∂g/∂zᵢ (z)` (`TauCeti.wirtingerCoordsCLM_fderiv_apply`); it has norm at
  most `card σ` (`TauCeti.norm_wirtingerCoordsCLM_le`).
* `TauCeti.wirtingerDeriv_const_add_sum_mul`, `TauCeti.conjWirtingerDeriv_const_add_sum_mul`: on
  `EuclideanSpace ℂ σ`, the affine function `c + Σ_j a_j z_j` has `∂ = Σ_j a_j dz_j` and
  `\bar∂ = 0`.
* `TauCeti.wirtingerDeriv_sub_const_sub_sum_mul`: on `EuclideanSpace ℂ σ`, subtracting an affine
  function `c + Σ_j a_j z_j` subtracts `Σ_j a_j dz_j` from `∂f`.
* `TauCeti.proj_comp_wirtingerDeriv_sub_const_sub_sum_mul`: the same for a map into
  `EuclideanSpace ℂ ι`, row by row.
* `TauCeti.fderiv_conjWirtingerDeriv_euclidean_apply`: for a `C²` map into
  `EuclideanSpace ℂ ι`, the coordinates of the derivative of `\bar∂F` in a fixed direction are
  the derivatives of the `\bar∂` of the coordinates of `F` in that direction.
* `EuclideanSpace.norm_conjWirtingerDeriv_apply_le`, `EuclideanSpace.norm_wirtingerDeriv_apply_le`:
  for `f` into `EuclideanSpace ℂ ι`, real differentiable at `x`, the norms of `\bar∂` and `∂` of
  a coordinate of `f` at `x` are at most those of `f`.
* `ContDiff.conjWirtingerDeriv_apply` and `ContDiff.wirtingerDeriv_apply`: the Wirtinger
  derivatives of a `C^(m+1)` map, evaluated on a fixed vector, are `C^m`; the global forms of
  Tau Ceti's `ContDiffAt.conjWirtingerDeriv_apply` and `ContDiffAt.wirtingerDeriv_apply`.
* `ContDiff.conjWirtingerDeriv_apply_of_contDiff`, `ContDiff.wirtingerDeriv_apply_of_contDiff`:
  the same along a `C^m` vector field `Z`, for `z ↦ \bar∂g(z) (Z z)` and `z ↦ ∂g(z) (Z z)`.
* `ContDiffAt.conjWirtingerDeriv`: for `g` of class `C^(m+1)` at `x`, the map `y ↦ \bar∂g(y)`
  into the complex-antilinear operators is `C^m` at `x`, not only its values on a fixed vector.
  `ContDiffAt.wirtingerDeriv` is the same for `y ↦ ∂g(y)`.
* `ContDiff.continuous_conjWirtingerDeriv_apply_of_continuous`,
  `ContDiff.continuous_wirtingerDeriv_apply_of_continuous`: for `g` of class `C¹` and a continuous
  vector field `Z`, the maps `z ↦ \bar∂g(z) (Z z)` and `z ↦ ∂g(z) (Z z)` are continuous.
* `ContDiff.continuous_wirtingerDeriv`, `ContDiff.continuous_conjWirtingerDeriv`: for `g` of
  class `Cⁿ`, `n ≥ 1`, the maps `y ↦ ∂g(y)` and `y ↦ \bar∂g(y)` are continuous, as Mathlib's
  `ContDiff.continuous_fderiv` is for `fderiv`; and
  `ContDiff.continuous_trace_wirtingerDeriv`: so is the holomorphic divergence
  `z ↦ tr (∂Z(z))` of a
  vector field `Z` of that class.
* `ContDiffOn.continuousOn_wirtingerDeriv_apply_of_isOpen`,
  `ContDiffOn.continuousOn_conjWirtingerDeriv_apply_of_isOpen` and
  `ContDiffOn.continuousOn_trace_wirtingerDeriv_of_isOpen`: the local forms of the three previous
  results, for `g` and `Z` of class `C¹` on an open set `s` (the field `Z` of the first two only
  continuous on `s`), with continuity on `s` as conclusion.
* `ContDiffAt.differentiableAt_conjWirtingerDeriv`,
  `ContDiffAt.fderiv_conjWirtingerDeriv_apply_apply`: for `g` real `C²` at `x`, the map
  `y ↦ \bar∂g(y)` is differentiable at `x`, with derivative
  `a ↦ (u ↦ (D²g(x)(a, u) + I • D²g(x)(a, I • u)) / 2)`.
* `ContDiffAt.norm_fderiv_fderiv_apply_add_apply_I_smul_le`: for such `g`, the vector
  `D²g(x)(v, v) + D²g(x)(I • v, I • v)` has norm at most `4 ‖D\bar∂g(x)‖ ‖v‖²`, since by the
  symmetry of `D²g` it is `2 D\bar∂g(x)(v)(v) - 2 I • D\bar∂g(x)(I • v)(v)`.
* `ContDiffAt.fderiv_wirtingerDeriv_apply_eq_complexLinearPart`: for `g` real `C²`, Tau Ceti's
  formula `ContDiffAt.hasFDerivAt_wirtingerDeriv_apply` makes the derivative of `y ↦ ∂g(y) u`
  the value at `u` of the complex-linear part of `(D²g).flip`.
* `TauCeti.norm_fderiv_wirtingerDeriv_apply_sub_le`: so the values of that derivative at two
  points differ by at most `‖u‖` times the norm of the difference of `iteratedFDeriv ℝ 2 g`
  there, by `ContinuousLinearMap.norm_complexLinearPart_apply_le`; the analogue, one order up,
  of Tau Ceti's `TauCeti.norm_wirtingerDeriv_apply_sub_le`.
* `ContDiffAt.norm_iteratedFDeriv_wirtingerDeriv_apply_le`: for `g` real `C^(k+1)` at `x`, the
  `k`-th derivative of `y ↦ ∂g(y) u` at `x` is bounded by `‖D^(k+1)g(x)‖ ‖u‖`, since that map is
  `Dg` followed by `Ψ ↦ Ψ.complexLinearPart u`, through
  `ContinuousLinearMap.norm_iteratedFDeriv_comp_left_le_of_forall_norm_le`.
  Its case `k = 1` is `ContDiffAt.norm_fderiv_wirtingerDeriv_apply_le`, the analogue, one order
  up, of Tau Ceti's `TauCeti.norm_wirtingerDeriv_apply_le`.
* `ContDiffAt.norm_wirtingerDeriv_wirtingerDeriv_apply_le`: hence `‖∂_v ∂_u g(x)‖` is at most
  `‖D²g(x)‖ ‖u‖ ‖v‖`.
* `ContDiffAt.norm_conjWirtingerDeriv_wirtingerDeriv_apply_apply_le`: for `g` real `C²` at `x`,
  `‖\bar∂_w ∂_u g(x)‖` is at most `‖D(\bar∂_w g)(x)‖ ‖u‖`, since
  `TauCeti.wirtingerDeriv_conjWirtingerDeriv_comm` moves `\bar∂_w` inside `∂`.
* `ContDiffAt.norm_conjWirtingerDeriv_wirtingerDeriv_wirtingerDeriv_apply_apply_le`:
  for `g` real `C³` at `x`, `‖\bar∂_w ∂_v ∂_u g(x)‖` is at most `‖D²(\bar∂_w g)(x)‖ ‖u‖ ‖v‖`, since
  `TauCeti.wirtingerDeriv_conjWirtingerDeriv_comm`, applied at `x` and near it, moves `\bar∂_w`
  inside both `∂`.
* `ContDiffAt.norm_iteratedFDeriv_wirtingerDeriv_apply_single_le`,
  `ContDiffAt.norm_fderiv_wirtingerDeriv_apply_single_le`,
  `ContDiffAt.norm_wirtingerDeriv_wirtingerDeriv_apply_single_le`,
  `ContDiffAt.norm_conjWirtingerDeriv_wirtingerDeriv_apply_single_apply_le`,
  `ContDiffAt.norm_conjWirtingerDeriv_wirtingerDeriv_wirtingerDeriv_apply_single_apply_le`: on
  `EuclideanSpace ℂ σ`, the bounds above with coordinate vectors `eᵢ`, `eⱼ` in place of `u`, `v`,
  where the factors `‖eᵢ‖ = ‖eⱼ‖ = 1` drop out.
* `TauCeti.fderiv_complexAntilinearPartL_fderiv`,
  `TauCeti.norm_fderiv_complexAntilinearPartL_fderiv`: at every point, the derivative of
  `y ↦ complexAntilinearPartL (Dg(y))`, a map into the real-linear operators, is that of `\bar∂g`
  followed by the isometric inclusion of the complex-antilinear operators into the real-linear
  ones; so the two derivatives have the same norm.
* `TauCeti.wirtingerDeriv_clmₛₗ_apply_apply`: the Leibniz rule
  `∂(T u)(x) v = T x (\bar∂u(x) v) + ∂T(x) v (u x)` for a map `T` into complex-antilinear maps,
  by Mathlib's `fderiv_clm_apply`.
* `TauCeti.conjWirtingerDeriv_clm_apply_apply`: its counterpart for `\bar∂` and a map `T` into
  complex-linear maps, `\bar∂(T u)(x) v = T x (\bar∂u(x) v) + \bar∂T(x) v (u x)`.
  `TauCeti.conjWirtingerDeriv_clm_apply_const_apply`, `\bar∂(y ↦ T y e)(x) v = \bar∂T(x) v e`, is
  its case of a constant `u`.
* `TauCeti.norm_conjWirtingerDeriv_le_add_norm_fderiv_sub` and
  `TauCeti.norm_fderiv_complexAntilinearPartL_fderiv_le_add_norm_iteratedFDeriv_sub`: `\bar∂e₂`
  and its derivative are bounded by those of `e₁` plus the first and second derivatives of
  `e₁ - e₂`, since `e₂ = e₁ - (e₁ - e₂)`.
* `TauCeti.two_smul_I_smul_conjWirtingerDeriv_apply`: `2 I \bar∂g(x) v = I Dg(x) v - Dg(x)(I v)`
  for every `g`, the counterpart, rotated by `I`, of Tau Ceti's
  `TauCeti.fderiv_apply_one_add_I_smul_fderiv_apply_I`. Tau Ceti's
  `TauCeti.I_smul_fderiv_apply_one_sub_fderiv_apply_I` is the same identity
  for `V = ℂ` and `v = 1`.
* `OpenPartialHomeomorph.fderiv_symm_I_smul_fderiv_apply_sub_I_smul` and
  `OpenPartialHomeomorph.norm_fderiv_symm_I_smul_fderiv_apply_sub_I_smul_le`: for `e` real
  differentiable at `p ∈ e.source`, with `e.symm` real differentiable at `e p`, the defect
  `De⁻¹(I • De_p v) - I • v` of complex linearity is `De⁻¹(2 I \bar∂e(p) v)`, so its norm is at
  most `2 ‖De⁻¹‖ ‖\bar∂e(p)‖ ‖v‖`.
-/

public section

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {g : V → W}

/-- The Wirtinger derivative vanishes off the topological support. -/
theorem wirtingerDeriv_of_notMem_tsupport {z : V} (hz : z ∉ tsupport g) :
    wirtingerDeriv g z = 0 := by
  ext b
  simp [wirtingerDeriv_apply, fderiv_of_notMem_tsupport ℝ hz]

/-- The conjugate Wirtinger derivative of `θ` in a fixed direction vanishes off the support of
`θ`. -/
theorem tsupport_conjWirtingerDeriv_apply_subset (θ : V → W) (v : V) :
    tsupport (fun y ↦ conjWirtingerDeriv θ y v) ⊆ tsupport θ :=
  (tsupport_comp_subset (g := fun L : V →L⋆[ℂ] W ↦ L v) (zero_apply v) _).trans
    (tsupport_conjWirtingerDeriv_subset θ)

/-- The conjugate Wirtinger derivative, in a fixed direction, of a map with compact support has
compact support. -/
theorem _root_.HasCompactSupport.conjWirtingerDeriv_apply {θ : V → W} (hθ : HasCompactSupport θ)
    (v : V) : HasCompactSupport fun y ↦ conjWirtingerDeriv θ y v :=
  hθ.mono' ((subset_tsupport _).trans (tsupport_conjWirtingerDeriv_apply_subset θ v))

/-- The product of a function locally integrable on `D` with a conjugate Wirtinger derivative, in a
fixed direction, of a `C¹` function with compact support in `D` is integrable on `D`. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.integrable_mul_conjWirtingerDeriv
    [MeasurableSpace V] [OpensMeasurableSpace V] {ν : MeasureTheory.Measure V} {D : Set V}
    {F : V → ℂ} (hF : MeasureTheory.LocallyIntegrableOn F D ν) {θ : V → ℂ}
    (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ) (hθD : tsupport θ ⊆ D) (v : V) :
    MeasureTheory.Integrable (fun y ↦ F y * conjWirtingerDeriv θ y v) (ν.restrict D) :=
  (hF.integrable_smul_right_of_hasCompactSupport
    (hθ.continuous_conjWirtingerDeriv_apply v).continuousOn
    (hθc.conjWirtingerDeriv_apply v)
    ((tsupport_conjWirtingerDeriv_apply_subset θ v).trans hθD)).restrict

/-- The conjugate Wirtinger derivative is `0` at a point where the map is not real
differentiable, as the real derivative is. -/
theorem conjWirtingerDeriv_zero_of_not_differentiableAt {x : V}
    (h : ¬DifferentiableAt ℝ g x) : conjWirtingerDeriv g x = 0 := by
  rw [conjWirtingerDeriv_eq_complexAntilinearPart, fderiv_zero_of_not_differentiableAt h,
    ContinuousLinearMap.complexAntilinearPart_zero]

/-- **The chain rule for the Wirtinger derivative** after a map that is complex differentiable:
`∂(φ ∘ g)(x) = dφ(g x) ∘ ∂g(x)`. -/
theorem wirtingerDeriv_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {φ : W → X}
    {x : V} (hφ : DifferentiableAt ℂ φ (g x)) (hg : DifferentiableAt ℝ g x) :
    wirtingerDeriv (φ ∘ g) x = (fderiv ℂ φ (g x)).comp (wirtingerDeriv g x) := by
  rw [wirtingerDeriv_eq_complexLinearPart, wirtingerDeriv_eq_complexLinearPart,
    fderiv_comp x (hφ.restrictScalars ℝ) hg, hφ.fderiv_restrictScalars ℝ,
    ContinuousLinearMap.complexLinearPart_restrictScalars_comp]

/-- **The chain rule for the Wirtinger derivative** after a continuous complex-linear map:
`∂(L ∘ g) = L ∘ ∂g`. -/
theorem _root_.ContinuousLinearMap.wirtingerDeriv_comp_left {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (L : W →L[ℂ] X) {x : V} (hg : DifferentiableAt ℝ g x) :
    wirtingerDeriv (fun y ↦ L (g y)) x = L.comp (wirtingerDeriv g x) := by
  rw [← Function.comp_def, wirtingerDeriv_comp L.differentiableAt hg, L.fderiv]

/-- **The trace of `∂X` in a basis.** For a map `X : V → V` that is real differentiable at `x`
and a basis `b` of `V`, the complex trace of `∂X(x)`, the holomorphic divergence of `X`, is
`∑ₖ ∂Xₖ(x) (b k)`, where `Xₖ = b.coord k ∘ X` are the coordinates of `X`. -/
theorem trace_wirtingerDeriv_eq_sum [FiniteDimensional ℂ V] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ V) {X : V → V} {x : V} (hX : DifferentiableAt ℝ X x) :
    LinearMap.trace ℂ V (wirtingerDeriv X x) =
      ∑ k, wirtingerDeriv (fun y ↦ b.coord k (X y)) x (b k) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h := (LinearMap.toContinuousLinearMap (b.coord k)).wirtingerDeriv_comp_left hX
  simp only [LinearMap.coe_toContinuousLinearMap'] at h
  rw [h]
  simp [LinearMap.toMatrix_apply]

/-- **The Wirtinger derivative after a complex dilation**: `∂(g (c ·))(x) = c ∂g(c x)`, for
every `g`. -/
theorem wirtingerDeriv_comp_smul (g : V → W) (c : ℂ) (x : V) :
    wirtingerDeriv (fun y ↦ g (c • y)) x = c • wirtingerDeriv g (c • x) := by
  ext v
  rw [smul_apply, ← map_smul, wirtingerDeriv_apply, wirtingerDeriv_apply,
    fderiv_comp_smul_apply (𝕜 := ℝ), fderiv_comp_smul_apply (𝕜 := ℝ), smul_comm c Complex.I v]

/-- **The conjugate Wirtinger derivative after a complex dilation**:
`\bar∂(g (c ·))(x) = conj c \bar∂g(c x)`, for every `g`. -/
theorem conjWirtingerDeriv_comp_smul (g : V → W) (c : ℂ) (x : V) :
    conjWirtingerDeriv (fun y ↦ g (c • y)) x =
      starRingEnd ℂ c • conjWirtingerDeriv g (c • x) := by
  ext v
  rw [smul_apply, ← map_smulₛₗ, conjWirtingerDeriv_apply,
    conjWirtingerDeriv_apply, fderiv_comp_smul_apply (𝕜 := ℝ), fderiv_comp_smul_apply (𝕜 := ℝ),
    smul_comm c Complex.I v]

/-- **The Wirtinger derivative of an inverse**: `∂(h⁻¹) = -∂h / h²` at a point where the
complex-valued `h` is real differentiable and does not vanish. -/
theorem wirtingerDeriv_inv_apply {h : V → ℂ} {x : V} (hh : DifferentiableAt ℝ h x)
    (hx : h x ≠ 0) (v : V) :
    wirtingerDeriv (fun y ↦ (h y)⁻¹) x v = -wirtingerDeriv h x v / h x ^ 2 := by
  rw [← Function.comp_def (Inv.inv : ℂ → ℂ), wirtingerDeriv_comp (differentiableAt_inv hx) hh,
    fderiv_inv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  ring

/-- **The quotient rule for the Wirtinger derivative**: `∂(f / h) = (∂f h - f ∂h) / h²` at a
point where the complex-valued `f` and `h` are real differentiable and `h` does not vanish. -/
theorem wirtingerDeriv_div_apply {f h : V → ℂ} {x : V} (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) (hx : h x ≠ 0) (v : V) :
    wirtingerDeriv (fun y ↦ f y / h y) x v =
      (wirtingerDeriv f x v * h x - f x * wirtingerDeriv h x v) / h x ^ 2 := by
  have hp := wirtingerDeriv_smul_apply hf (hh.fun_inv hx) v
  simp only [smul_eq_mul, ← div_eq_mul_inv] at hp
  rw [hp, wirtingerDeriv_inv_apply hh hx]
  field_simp
  ring

/-- **The Wirtinger derivative of an exponential**: `∂(exp ∘ g) = exp (g x) ∂g` at a point where
the complex-valued `g` is real differentiable. -/
theorem wirtingerDeriv_cexp_apply {g : V → ℂ} {x : V} (hg : DifferentiableAt ℝ g x) (v : V) :
    wirtingerDeriv (fun y ↦ Complex.exp (g y)) x v =
      Complex.exp (g x) * wirtingerDeriv g x v := by
  simp only [wirtingerDeriv_apply, hg.hasFDerivAt.cexp.fderiv, smul_apply, smul_eq_mul]
  ring

/-- **The conjugate Wirtinger derivative of an inverse**: `\bar∂(h⁻¹) = -\bar∂h / h²` at a point
where the complex-valued `h` is real differentiable and does not vanish. -/
theorem conjWirtingerDeriv_inv_apply {h : V → ℂ} {x : V} (hh : DifferentiableAt ℝ h x)
    (hx : h x ≠ 0) (v : V) :
    conjWirtingerDeriv (fun y ↦ (h y)⁻¹) x v = -conjWirtingerDeriv h x v / h x ^ 2 := by
  have hr := conjWirtingerDeriv_ringInverse hh (isUnit_iff_ne_zero.2 hx) (v := v)
  rw [Ring.inverse_eq_inv', Function.comp_def] at hr
  rw [hr]
  ring

/-- For a complex-valued `h` that is real differentiable at `x` with `h x ≠ 0`, the conjugate
Wirtinger derivative of `h⁻¹` at `x` has norm at most `‖(h x)⁻¹‖ ^ 2 * ‖\bar∂h(x)‖`. -/
theorem norm_conjWirtingerDeriv_inv_le {h : V → ℂ} {x : V} (hh : DifferentiableAt ℝ h x)
    (hx : h x ≠ 0) :
    ‖conjWirtingerDeriv (fun y ↦ (h y)⁻¹) x‖ ≤ ‖(h x)⁻¹‖ ^ 2 * ‖conjWirtingerDeriv h x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [conjWirtingerDeriv_inv_apply hh hx, norm_div, norm_neg, norm_pow, div_eq_mul_inv,
    ← inv_pow, ← norm_inv, mul_comm, mul_assoc]
  gcongr
  exact ContinuousLinearMap.le_opNorm _ _

/-- **The quotient rule for the conjugate Wirtinger derivative**:
`\bar∂(f / h) = (\bar∂f h - f \bar∂h) / h²` at a point where the complex-valued `f` and `h` are
real differentiable and `h` does not vanish. -/
theorem conjWirtingerDeriv_div_apply {f h : V → ℂ} {x : V} (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) (hx : h x ≠ 0) (v : V) :
    conjWirtingerDeriv (fun y ↦ f y / h y) x v =
      (conjWirtingerDeriv f x v * h x - f x * conjWirtingerDeriv h x v) / h x ^ 2 := by
  have hp := conjWirtingerDeriv_smul_apply hf (hh.fun_inv hx) v
  simp only [smul_eq_mul, ← div_eq_mul_inv] at hp
  rw [hp, conjWirtingerDeriv_inv_apply hh hx]
  field_simp
  ring

/-- For a map `F` into `EuclideanSpace ℂ ι` that is differentiable at `x`, coordinate `i` of
`\bar∂F(x)` is `\bar∂F_i(x)`, for the coordinate function `F_i = fun y ↦ F y i`. -/
theorem proj_comp_conjWirtingerDeriv {ι : Type*} [Fintype ι]
    {F : V → EuclideanSpace ℂ ι} {x : V} (hF : DifferentiableAt ℝ F x) (i : ι) :
    (EuclideanSpace.proj i).comp (conjWirtingerDeriv F x) =
      conjWirtingerDeriv (fun y ↦ F y i) x := by
  simpa using ((EuclideanSpace.proj (𝕜 := ℂ) i).conjWirtingerDeriv_comp_left hF).symm

/-- For a map `F` into `EuclideanSpace ℂ ι` that is differentiable at `x`, coordinate `i` of
`∂F(x)` is `∂F_i(x)`, for the coordinate function `F_i = fun y ↦ F y i`. -/
theorem proj_comp_wirtingerDeriv {ι : Type*} [Fintype ι]
    {F : V → EuclideanSpace ℂ ι} {x : V} (hF : DifferentiableAt ℝ F x) (i : ι) :
    (EuclideanSpace.proj i).comp (wirtingerDeriv F x) = wirtingerDeriv (fun y ↦ F y i) x := by
  simpa using ((EuclideanSpace.proj (𝕜 := ℂ) i).wirtingerDeriv_comp_left hF).symm

/-- For a map `F` into `EuclideanSpace ℂ ι` that is differentiable at `x`, coordinate `i` of
`\bar∂F(x) v` is `\bar∂F_i(x) v`, for the coordinate function `F_i = fun y ↦ F y i`. -/
theorem conjWirtingerDeriv_euclidean_apply {ι : Type*} [Fintype ι]
    {F : V → EuclideanSpace ℂ ι} {x : V} (hF : DifferentiableAt ℝ F x) (v : V) (i : ι) :
    conjWirtingerDeriv F x v i = conjWirtingerDeriv (fun y ↦ F y i) x v := by
  rw [← proj_comp_conjWirtingerDeriv hF, ContinuousLinearMap.comp_apply, PiLp.proj_apply]

/-- For a map `F` into `EuclideanSpace ℂ ι` that is differentiable at `x`, coordinate `i` of
`∂F(x) v` is `∂F_i(x) v`, for the coordinate function `F_i = fun y ↦ F y i`. -/
theorem wirtingerDeriv_euclidean_apply {ι : Type*} [Fintype ι]
    {F : V → EuclideanSpace ℂ ι} {x : V} (hF : DifferentiableAt ℝ F x) (v : V) (i : ι) :
    wirtingerDeriv F x v i = wirtingerDeriv (fun y ↦ F y i) x v := by
  rw [← proj_comp_wirtingerDeriv hF, ContinuousLinearMap.comp_apply, PiLp.proj_apply]

open ComplexConjugate in
/-- On `EuclideanSpace ℂ σ`, the real derivative of `g` at `z` on `v` is
`∑ⱼ vⱼ ∂g/∂zⱼ (z) + ∑ⱼ v̄ⱼ ∂g/∂z̄ⱼ (z)`, with the Wirtinger derivatives in the coordinate
directions. -/
theorem fderiv_apply_eq_sum_wirtingerDeriv_add_sum_conjWirtingerDeriv {σ : Type*} [Fintype σ]
    [DecidableEq σ] (g : EuclideanSpace ℂ σ → W) (z v : EuclideanSpace ℂ σ) :
    fderiv ℝ g z v = ∑ j, v j • wirtingerDeriv g z (EuclideanSpace.single j 1) +
      ∑ j, conj (v j) • conjWirtingerDeriv g z (EuclideanSpace.single j 1) := by
  have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℂ) := by
    simpa using ((EuclideanSpace.basisFun σ ℂ).toBasis.sum_repr v).symm
  rw [← wirtingerDeriv_add_conjWirtingerDeriv]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, map_smulₛₗ]

/-- On `EuclideanSpace ℂ σ`, the Wirtinger derivative of `g` at `z` along a coordinate vector has
norm at most `‖Dg(z)‖`. -/
theorem norm_wirtingerDeriv_apply_single_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    (g : EuclideanSpace ℂ σ → W) (z : EuclideanSpace ℂ σ) (i : σ) :
    ‖wirtingerDeriv g z (EuclideanSpace.single i 1)‖ ≤ ‖fderiv ℝ g z‖ := by
  simpa using norm_wirtingerDeriv_apply_le g z (EuclideanSpace.single i (1 : ℂ))

section WirtingerCoords

variable (σ : Type*) [Fintype σ] [DecidableEq σ]

/-- The continuous real-linear map that sends a real-linear form `L` on `EuclideanSpace ℂ σ` to
the vector of the values of its complex-linear part on the coordinate vectors,
`(L.complexLinearPart eᵢ)ᵢ`. Applied to the real derivative `Dg(z)` of `g`, it gives the vector
of the Wirtinger derivatives `∂g/∂zᵢ (z)` (`TauCeti.wirtingerCoordsCLM_fderiv_apply`). -/
noncomputable def wirtingerCoordsCLM :
    (EuclideanSpace ℂ σ →L[ℝ] ℂ) →L[ℝ] EuclideanSpace ℂ σ :=
  ((EuclideanSpace.equiv σ ℂ).symm.toContinuousLinearMap.restrictScalars ℝ) ∘L
    ContinuousLinearMap.pi fun i ↦
      ((ContinuousLinearMap.apply ℂ ℂ (EuclideanSpace.single i (1 : ℂ))).restrictScalars ℝ) ∘L
        ContinuousLinearMap.complexLinearPartL

variable {σ}

@[simp]
theorem wirtingerCoordsCLM_apply (L : EuclideanSpace ℂ σ →L[ℝ] ℂ) (i : σ) :
    wirtingerCoordsCLM σ L i = L.complexLinearPart (EuclideanSpace.single i 1) := by
  simp [wirtingerCoordsCLM, ContinuousLinearMap.complexLinearPartL_apply]

/-- Coordinate `i` of `wirtingerCoordsCLM σ (Dg(z))` is the Wirtinger derivative `∂g/∂zᵢ (z)`. -/
theorem wirtingerCoordsCLM_fderiv_apply (g : EuclideanSpace ℂ σ → ℂ) (z : EuclideanSpace ℂ σ)
    (i : σ) :
    wirtingerCoordsCLM σ (fderiv ℝ g z) i = wirtingerDeriv g z (EuclideanSpace.single i 1) := by
  rw [wirtingerCoordsCLM_apply, wirtingerDeriv_eq_complexLinearPart]

/-- `wirtingerCoordsCLM σ` has norm at most `card σ`, since each of its coordinates has norm at
most one. -/
theorem norm_wirtingerCoordsCLM_le : ‖wirtingerCoordsCLM σ‖ ≤ Fintype.card σ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L ↦ ?_
  refine PiLp.norm_le_card_mul_of_norm_apply_le (p := 2) fun i ↦ ?_
  rw [wirtingerCoordsCLM_apply]
  simpa using (L.complexLinearPart.le_opNorm (EuclideanSpace.single i (1 : ℂ))).trans
    (by simpa using L.norm_complexLinearPart_le)

end WirtingerCoords

/-- The Wirtinger derivative of the affine function `c + Σ_j a_j z_j` on `EuclideanSpace ℂ σ` is
`Σ_j a_j dz_j`, at every point. -/
theorem wirtingerDeriv_const_add_sum_mul {σ : Type*} [Fintype σ] (c : ℂ) (a : σ → ℂ)
    (z : EuclideanSpace ℂ σ) :
    wirtingerDeriv (fun y : EuclideanSpace ℂ σ ↦ c + ∑ j, a j * y j) z =
      ∑ j, a j • EuclideanSpace.proj j := by
  set L : EuclideanSpace ℂ σ →L[ℂ] ℂ := ∑ j, a j • EuclideanSpace.proj j
  have hfun : (fun y : EuclideanSpace ℂ σ ↦ c + ∑ j, a j * y j) = fun y ↦ c + L y := by
    funext y; simp [L]
  have hh : DifferentiableAt ℂ (fun y ↦ c + L y) z :=
    by fun_prop
  rw [hfun, hh.wirtingerDeriv_eq_fderiv, fderiv_const_add, L.fderiv]

/-- The affine function `c + Σ_j a_j z_j` on `EuclideanSpace ℂ σ` is holomorphic: its conjugate
Wirtinger derivative vanishes at every point. -/
theorem conjWirtingerDeriv_const_add_sum_mul {σ : Type*} [Fintype σ] (c : ℂ) (a : σ → ℂ)
    (z : EuclideanSpace ℂ σ) :
    conjWirtingerDeriv (fun y : EuclideanSpace ℂ σ ↦ c + ∑ j, a j * y j) z = 0 :=
  DifferentiableAt.conjWirtingerDeriv_eq_zero (by fun_prop)

/-- The Wirtinger derivative of `f - c - Σ_j a_j z_j` on `EuclideanSpace ℂ σ` is
`∂f - Σ_j a_j dz_j`. -/
theorem wirtingerDeriv_sub_const_sub_sum_mul {σ : Type*} [Fintype σ]
    {f : EuclideanSpace ℂ σ → ℂ} {z : EuclideanSpace ℂ σ} (hf : DifferentiableAt ℝ f z) (c : ℂ)
    (a : σ → ℂ) :
    wirtingerDeriv (fun y ↦ f y - c - ∑ j, a j * y j) z =
      wirtingerDeriv f z - ∑ j, a j • EuclideanSpace.proj j := by
  have hfun : (fun y ↦ f y - c - ∑ j, a j * y j) =
      f - fun y : EuclideanSpace ℂ σ ↦ c + ∑ j, a j * y j := by
    funext y; simp [sub_sub]
  rw [hfun, wirtingerDeriv_sub hf (by fun_prop), wirtingerDeriv_const_add_sum_mul]

/-- For `f : ℂ^σ → ℂ^ι` and the affine map `u ↦ (c_i + Σ_j a_ij u_j)_i`, row `i` of the Wirtinger
derivative of the difference is `∂f_i - Σ_j a_ij dz_j`. -/
theorem proj_comp_wirtingerDeriv_sub_const_sub_sum_mul {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : EuclideanSpace ℂ σ → EuclideanSpace ℂ ι} {z : EuclideanSpace ℂ σ}
    (hf : DifferentiableAt ℝ f z) (c : ι → ℂ) (a : ι → σ → ℂ) (i : ι) :
    (EuclideanSpace.proj i).comp (wirtingerDeriv (fun u ↦ f u -
      WithLp.toLp 2 (fun i ↦ c i + ∑ j, a i j * u j)) z) =
      wirtingerDeriv (fun y ↦ f y i) z - ∑ j, a i j • EuclideanSpace.proj j := by
  have hc : DifferentiableAt ℂ (fun u : EuclideanSpace ℂ σ ↦
      WithLp.toLp 2 (fun i ↦ c i + ∑ j, a i j * u j)) z :=
    by fun_prop
  have hfi : DifferentiableAt ℝ (fun y ↦ f y i) z := by fun_prop
  have hfw : DifferentiableAt ℝ (fun u ↦ f u -
      WithLp.toLp 2 (fun i ↦ c i + ∑ j, a i j * u j)) z :=
    hf.sub (hc.restrictScalars ℝ)
  rw [proj_comp_wirtingerDeriv hfw]
  have : (fun y ↦ (f y - WithLp.toLp 2 (fun i ↦ c i + ∑ j, a i j * y j)) i) =
      fun y ↦ f y i - c i - ∑ j, a i j * y j := by
    funext y
    simp [sub_sub]
  rw [this]
  exact wirtingerDeriv_sub_const_sub_sum_mul hfi _ _

/-- For a map `F` into `EuclideanSpace ℂ ι` of class `C²` at `x` and a direction `b`, coordinate
`i` of the derivative at `x` of `y ↦ \bar∂F(y) b`, applied to `v`, is the derivative at `x` of
`y ↦ \bar∂F_i(y) b` applied to `v`, for the coordinate function `F_i = fun z ↦ F z i`. -/
theorem fderiv_conjWirtingerDeriv_euclidean_apply {ι : Type*} [Fintype ι]
    {F : V → EuclideanSpace ℂ ι} {x : V} (hF : ContDiffAt ℝ 2 F x) (b v : V) (i : ι) :
    fderiv ℝ (fun y ↦ conjWirtingerDeriv F y b) x v i =
      fderiv ℝ (fun y ↦ conjWirtingerDeriv (fun z ↦ F z i) y b) x v := by
  set P := EuclideanSpace.proj (𝕜 := ℂ) (ι := ι) i
  have hd : DifferentiableAt ℝ (fun y ↦ conjWirtingerDeriv F y b) x :=
    (hF.conjWirtingerDeriv_apply (m := 1) (by norm_num) b).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun y ↦ P (conjWirtingerDeriv F y b))
      ((P.restrictScalars ℝ).comp (fderiv ℝ (fun y ↦ conjWirtingerDeriv F y b) x)) x :=
    (P.restrictScalars ℝ).hasFDerivAt.comp x hd.hasFDerivAt
  have h2 : (fun y ↦ conjWirtingerDeriv (fun z ↦ F z i) y b) =ᶠ[nhds x]
      fun y ↦ P (conjWirtingerDeriv F y b) :=
    (hF.eventually (by simp)).mono fun y hy ↦ by
      dsimp only [P]
      rw [PiLp.proj_apply, conjWirtingerDeriv_euclidean_apply (hy.differentiableAt two_ne_zero)]
  rw [h2.fderiv_eq, h1.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', PiLp.proj_apply]
section Euclidean

variable {ι : Type*} [Fintype ι] {f : V → EuclideanSpace ℂ ι} {x : V}

/-- At a point where a map into `EuclideanSpace ℂ ι` is real differentiable, the conjugate
Wirtinger derivative of each of its coordinates has norm at most that of the map. -/
theorem _root_.EuclideanSpace.norm_conjWirtingerDeriv_apply_le (hf : DifferentiableAt ℝ f x)
    (i : ι) : ‖conjWirtingerDeriv (fun y ↦ f y i) x‖ ≤ ‖conjWirtingerDeriv f x‖ := by
  rw [← proj_comp_conjWirtingerDeriv hf]
  exact PiLp.norm_proj_comp_le _ i

/-- At a point where a map into `EuclideanSpace ℂ ι` is real differentiable, the Wirtinger
derivative of each of its coordinates has norm at most that of the map. -/
theorem _root_.EuclideanSpace.norm_wirtingerDeriv_apply_le (hf : DifferentiableAt ℝ f x)
    (i : ι) : ‖wirtingerDeriv (fun y ↦ f y i) x‖ ≤ ‖wirtingerDeriv f x‖ := by
  rw [← proj_comp_wirtingerDeriv hf]
  exact PiLp.norm_proj_comp_le _ i

end Euclidean

section ContDiff

variable {m n : WithTop ℕ∞}

/-- The conjugate Wirtinger derivative of a `C^(m+1)` map, evaluated on a fixed vector, is
`C^m`. -/
theorem _root_.ContDiff.conjWirtingerDeriv_apply (hg : ContDiff ℝ n g) (hmn : m + 1 ≤ n)
    (v : V) : ContDiff ℝ m (fun z ↦ conjWirtingerDeriv g z v) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ hg.contDiffAt.conjWirtingerDeriv_apply hmn v

/-- The Wirtinger derivative of a `C^(m+1)` map, evaluated on a fixed vector, is `C^m`. -/
theorem _root_.ContDiff.wirtingerDeriv_apply (hg : ContDiff ℝ n g) (hmn : m + 1 ≤ n) (v : V) :
    ContDiff ℝ m (fun z ↦ wirtingerDeriv g z v) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ hg.contDiffAt.wirtingerDeriv_apply hmn v

/-- The conjugate Wirtinger derivative of a `C^(m+1)` map, evaluated along a `C^m` vector field
`Z`, is `C^m`. -/
theorem _root_.ContDiff.conjWirtingerDeriv_apply_of_contDiff {Z : V → V} (hg : ContDiff ℝ n g)
    (hmn : m + 1 ≤ n) (hZ : ContDiff ℝ m Z) :
    ContDiff ℝ m (fun z ↦ conjWirtingerDeriv g z (Z z)) := by
  have h {Z' : V → V} (hZ' : ContDiff ℝ m Z') : ContDiff ℝ m (fun z ↦ fderiv ℝ g z (Z' z)) :=
    (hg.fderiv_right hmn).clm_apply hZ'
  simp only [TauCeti.conjWirtingerDeriv_apply]
  exact ((h hZ).add ((h (hZ.const_smul Complex.I)).const_smul Complex.I)).const_smul _

/-- The Wirtinger derivative of a `C^(m+1)` map, evaluated along a `C^m` vector field `Z`, is
`C^m`. -/
theorem _root_.ContDiff.wirtingerDeriv_apply_of_contDiff {Z : V → V} (hg : ContDiff ℝ n g)
    (hmn : m + 1 ≤ n) (hZ : ContDiff ℝ m Z) :
    ContDiff ℝ m (fun z ↦ wirtingerDeriv g z (Z z)) := by
  have h {Z' : V → V} (hZ' : ContDiff ℝ m Z') : ContDiff ℝ m (fun z ↦ fderiv ℝ g z (Z' z)) :=
    (hg.fderiv_right hmn).clm_apply hZ'
  simp only [TauCeti.wirtingerDeriv_apply]
  exact ((h hZ).sub ((h (hZ.const_smul Complex.I)).const_smul Complex.I)).const_smul _

/-- The conjugate Wirtinger derivative of a `C¹` map, evaluated along a continuous vector field
`Z`, is continuous: Tau Ceti's `ContDiff.continuous_conjWirtingerDeriv_apply` along a field. -/
theorem _root_.ContDiff.continuous_conjWirtingerDeriv_apply_of_continuous {Z : V → V}
    (hg : ContDiff ℝ 1 g) (hZ : Continuous Z) :
    Continuous fun z ↦ conjWirtingerDeriv g z (Z z) :=
  (hg.conjWirtingerDeriv_apply_of_contDiff (m := 0) (by norm_num) (contDiff_zero.2 hZ)).continuous

/-- The Wirtinger derivative of a `C¹` map, evaluated along a continuous vector field `Z`, is
continuous: Tau Ceti's `ContDiff.continuous_wirtingerDeriv_apply` along a field. -/
theorem _root_.ContDiff.continuous_wirtingerDeriv_apply_of_continuous {Z : V → V}
    (hg : ContDiff ℝ 1 g) (hZ : Continuous Z) :
    Continuous fun z ↦ wirtingerDeriv g z (Z z) :=
  (hg.wirtingerDeriv_apply_of_contDiff (m := 0) (by norm_num) (contDiff_zero.2 hZ)).continuous

end ContDiff

section DerivConj

open Complex

variable {x : V}

/-- The conjugate Wirtinger derivative of a map `C^(m+1)` at `x`, as a map into the
complex-antilinear operators, is `C^m` at `x`. -/
theorem _root_.ContDiffAt.conjWirtingerDeriv {m n : WithTop ℕ∞} (hg : ContDiffAt ℝ n g x)
    (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (TauCeti.conjWirtingerDeriv g) x := by
  have h : TauCeti.conjWirtingerDeriv g =
      fun y ↦ ContinuousLinearMap.complexAntilinearPartCLM (fderiv ℝ g y) :=
    funext fun y ↦ by simp [conjWirtingerDeriv_eq_complexAntilinearPart]
  rw [h]
  exact ContinuousLinearMap.complexAntilinearPartCLM.contDiff.contDiffAt.comp x
    (hg.fderiv_right hmn)

/-- The Wirtinger derivative of a map `C^(m+1)` at `x`, as a map into the complex-linear
operators, is `C^m` at `x`. -/
theorem _root_.ContDiffAt.wirtingerDeriv {m n : WithTop ℕ∞} (hg : ContDiffAt ℝ n g x)
    (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (TauCeti.wirtingerDeriv g) x := by
  have h : TauCeti.wirtingerDeriv g =
      fun y ↦ ContinuousLinearMap.complexLinearPartL (fderiv ℝ g y) :=
    funext fun y ↦ by simp [wirtingerDeriv_eq_complexLinearPart]
  rw [h]
  exact ContinuousLinearMap.complexLinearPartL.contDiff.contDiffAt.comp x
    (hg.fderiv_right hmn)

/-- The Wirtinger derivative `y ↦ ∂g(y)` of a map of class `Cⁿ`, `n ≥ 1`, as a map into the
complex-linear operators, is continuous: the analogue of Mathlib's `ContDiff.continuous_fderiv`. -/
theorem _root_.ContDiff.continuous_wirtingerDeriv {n : WithTop ℕ∞} (hg : ContDiff ℝ n g)
    (hn : 1 ≤ n) : Continuous (TauCeti.wirtingerDeriv g) :=
  continuous_iff_continuousAt.2 fun _ ↦
    (hg.contDiffAt.wirtingerDeriv (m := 0) (by simpa using hn)).continuousAt

/-- The conjugate Wirtinger derivative `y ↦ \bar∂g(y)` of a map of class `Cⁿ`, `n ≥ 1`, as a map
into the complex-antilinear operators, is continuous. -/
theorem _root_.ContDiff.continuous_conjWirtingerDeriv {n : WithTop ℕ∞} (hg : ContDiff ℝ n g)
    (hn : 1 ≤ n) : Continuous (TauCeti.conjWirtingerDeriv g) :=
  continuous_iff_continuousAt.2 fun _ ↦
    (hg.contDiffAt.conjWirtingerDeriv (m := 0) (by simpa using hn)).continuousAt

/-- The holomorphic divergence `z ↦ tr (∂Z(z))` of a vector field `Z` of class `Cⁿ`, `n ≥ 1`, on a
complex normed space, the complex trace of its Wirtinger derivative, is continuous. -/
theorem _root_.ContDiff.continuous_trace_wirtingerDeriv {n : WithTop ℕ∞} {Z : V → V}
    (hZ : ContDiff ℝ n Z) (hn : 1 ≤ n) :
    Continuous fun z ↦ LinearMap.trace ℂ V (TauCeti.wirtingerDeriv Z z) :=
  continuous_trace.comp (hZ.continuous_wirtingerDeriv hn)

/-- The Wirtinger derivative of a map of class `C¹` on an open set `s`, along a vector field
continuous on `s`, is continuous on `s`. -/
theorem _root_.ContDiffOn.continuousOn_wirtingerDeriv_apply_of_isOpen {s : Set V} {Z : V → V}
    (hg : ContDiffOn ℝ 1 g s) (hs : IsOpen s) (hZ : ContinuousOn Z s) :
    ContinuousOn (fun y ↦ TauCeti.wirtingerDeriv g y (Z y)) s := fun y hy ↦
  (((hg.contDiffAt (hs.mem_nhds hy)).wirtingerDeriv (m := 0) (by norm_num)).continuousAt.clm_apply
    ((hZ y hy).continuousAt (hs.mem_nhds hy))).continuousWithinAt

/-- The conjugate Wirtinger derivative of a map of class `C¹` on an open set `s`, along a vector
field continuous on `s`, is continuous on `s`. -/
theorem _root_.ContDiffOn.continuousOn_conjWirtingerDeriv_apply_of_isOpen {s : Set V}
    {Z : V → V} (hg : ContDiffOn ℝ 1 g s) (hs : IsOpen s) (hZ : ContinuousOn Z s) :
    ContinuousOn (fun y ↦ TauCeti.conjWirtingerDeriv g y (Z y)) s := by
  have h {Z' : V → V} (hZ' : ContinuousOn Z' s) : ContinuousOn (fun y ↦ fderiv ℝ g y (Z' y)) s :=
    (hg.continuousOn_fderiv_of_isOpen hs le_rfl).clm_apply hZ'
  simp only [TauCeti.conjWirtingerDeriv_apply]
  exact ((h hZ).add ((h (hZ.const_smul Complex.I)).const_smul Complex.I)).const_smul _

/-- The holomorphic divergence `z ↦ tr (∂Z(z))` of a vector field `Z` of class `C¹` on an open
set `s` is continuous on `s`. -/
theorem _root_.ContDiffOn.continuousOn_trace_wirtingerDeriv_of_isOpen {s : Set V} {Z : V → V}
    (hZ : ContDiffOn ℝ 1 Z s) (hs : IsOpen s) :
    ContinuousOn (fun z ↦ LinearMap.trace ℂ V (TauCeti.wirtingerDeriv Z z)) s := fun y hy ↦
  (continuous_trace.continuousAt.comp ((hZ.contDiffAt (hs.mem_nhds hy)).wirtingerDeriv (m := 0)
    (by norm_num)).continuousAt).continuousWithinAt

/-- For `g` real `C²` at `x`, the conjugate Wirtinger derivative `y ↦ \bar∂g(y)` is
differentiable at `x`. -/
theorem _root_.ContDiffAt.differentiableAt_conjWirtingerDeriv (hg : ContDiffAt ℝ 2 g x) :
    DifferentiableAt ℝ (conjWirtingerDeriv g) x :=
  (hg.conjWirtingerDeriv (m := 1) (by norm_num)).differentiableAt (by norm_num)

/-- For `g` real `C²` at `x`, the derivative of `y ↦ \bar∂g(y)` at `x` in the direction `a`,
applied to `u`, is `(D²g(x)(a, u) + I • D²g(x)(a, I • u)) / 2`. -/
theorem _root_.ContDiffAt.fderiv_conjWirtingerDeriv_apply_apply (hg : ContDiffAt ℝ 2 g x)
    (a u : V) :
    fderiv ℝ (conjWirtingerDeriv g) x a u =
      (2 : ℂ)⁻¹ • (fderiv ℝ (fderiv ℝ g) x a u + I • fderiv ℝ (fderiv ℝ g) x a (I • u)) := by
  let ev : (V →L⋆[ℂ] W) →L[ℝ] W :=
    (ContinuousLinearMap.apply' W (starRingEnd ℂ) u).restrictScalars ℝ
  have h₁ : HasFDerivAt (fun y ↦ conjWirtingerDeriv g y u)
      (ev.comp (fderiv ℝ (conjWirtingerDeriv g) x)) x :=
    ev.hasFDerivAt.comp x hg.differentiableAt_conjWirtingerDeriv.hasFDerivAt
  have h := DFunLike.congr_fun (h₁.unique (hg.hasFDerivAt_conjWirtingerDeriv_apply u)) a
  simpa [ev] using h

/-- For `g` real `C²` at `x`, the vector `D²g(x)(v, v) + D²g(x)(I • v, I • v)`, which vanishes
for complex `C²` maps, is bounded by the derivative of `\bar∂g` at `x`:
it is `2 D\bar∂g(x)(v)(v) - 2 I • D\bar∂g(x)(I • v)(v)`. -/
theorem _root_.ContDiffAt.norm_fderiv_fderiv_apply_add_apply_I_smul_le (hg : ContDiffAt ℝ 2 g x)
    (v : V) :
    ‖fderiv ℝ (fderiv ℝ g) x v v + fderiv ℝ (fderiv ℝ g) x (I • v) (I • v)‖ ≤
      4 * ‖fderiv ℝ (conjWirtingerDeriv g) x‖ * ‖v‖ ^ 2 := by
  set E₂ := fderiv ℝ (fderiv ℝ g) x
  set DB := fderiv ℝ (conjWirtingerDeriv g) x
  have hDB (a b : V) : DB a b = (2 : ℂ)⁻¹ • (E₂ a b + I • E₂ a (I • b)) :=
    hg.fderiv_conjWirtingerDeriv_apply_apply a b
  have hsym : E₂ v (I • v) = E₂ (I • v) v := hg.isSymmSndFDerivAt (by simp) v (I • v)
  have hX : E₂ v v + E₂ (I • v) (I • v) = (2 : ℂ) • DB v v - (2 : ℂ) • I • DB (I • v) v := by
    rw [hDB, hDB, hsym]
    simp only [smul_add, smul_smul]
    match_scalars
    · ring
    · linear_combination I_mul_I
    · ring
  have hle (a : V) : ‖DB a v‖ ≤ ‖DB‖ * ‖a‖ * ‖v‖ := (DB a).le_of_opNorm_le (DB.le_opNorm a) v
  have h₃ := hle v
  have h₄ := hle (I • v)
  rw [norm_smul, norm_I, one_mul] at h₄
  rw [hX]
  calc ‖(2 : ℂ) • DB v v - (2 : ℂ) • I • DB (I • v) v‖
      ≤ 2 * ‖DB v v‖ + 2 * ‖DB (I • v) v‖ := by
        refine (norm_sub_le _ _).trans_eq ?_
        simp [norm_smul]
    _ ≤ 4 * ‖DB‖ * ‖v‖ ^ 2 := by linarith

end DerivConj

section DerivWirtingerApply

/-- For `g` real `C²` at `x`, the derivative at `x` of `y ↦ ∂g(y) u` is the value at `u` of the
complex-linear part of `D²g(x)` as a real-linear map of its second argument. -/
theorem _root_.ContDiffAt.fderiv_wirtingerDeriv_apply_eq_complexLinearPart {x : V}
    (hg : ContDiffAt ℝ 2 g x) (u : V) :
    fderiv ℝ (fun y ↦ wirtingerDeriv g y u) x =
      (fderiv ℝ (fderiv ℝ g) x).flip.complexLinearPart u := by
  rw [(hg.hasFDerivAt_wirtingerDeriv_apply u).fderiv]
  ext a
  simp only [ContinuousLinearMap.complexLinearPart_apply, smul_apply, sub_apply]
  module

/-- For `g` real `C^(k+1)` at `x`, the `k`-th derivative at `x` of `y ↦ ∂g(y) u` has norm at most
`‖D^(k+1)g(x)‖ ‖u‖`. -/
theorem _root_.ContDiffAt.norm_iteratedFDeriv_wirtingerDeriv_apply_le {x : V} {k : ℕ}
    (hg : ContDiffAt ℝ (k + 1) g x) (u : V) :
    ‖iteratedFDeriv ℝ k (fun y ↦ wirtingerDeriv g y u) x‖ ≤
      ‖iteratedFDeriv ℝ (k + 1) g x‖ * ‖u‖ := by
  -- `y ↦ ∂g(y) u` is `Dg` followed by the real-linear map `Ψ ↦ Ψ.complexLinearPart u`.
  let L : (V →L[ℝ] W) →L[ℝ] W :=
    ((ContinuousLinearMap.apply ℂ W u).restrictScalars ℝ) ∘L
      ContinuousLinearMap.complexLinearPartL
  have h : (fun y ↦ wirtingerDeriv g y u) = L ∘ fderiv ℝ g := by
    funext y
    simp [L, wirtingerDeriv_eq_complexLinearPart]
  rw [h, ← norm_iteratedFDeriv_fderiv, mul_comm]
  exact L.norm_iteratedFDeriv_comp_left_le_of_forall_norm_le (norm_nonneg u)
    (fun Ψ ↦ by simpa [L, mul_comm] using Ψ.norm_complexLinearPart_apply_le u)
    (hg.fderiv_right (by norm_cast)) le_rfl

/-- On `EuclideanSpace ℂ σ`, for `g` real `C^(k+1)` at `x`, the `k`-th derivative at `x` of
`y ↦ ∂g(y) eᵢ`, for the coordinate vector `eᵢ`, has norm at most `‖D^(k+1)g(x)‖`. -/
theorem _root_.ContDiffAt.norm_iteratedFDeriv_wirtingerDeriv_apply_single_le {σ : Type*}
    [Fintype σ] [DecidableEq σ] {g : EuclideanSpace ℂ σ → W} {x : EuclideanSpace ℂ σ} {k : ℕ}
    (hg : ContDiffAt ℝ (k + 1) g x) (i : σ) :
    ‖iteratedFDeriv ℝ k (fun y ↦ wirtingerDeriv g y (EuclideanSpace.single i 1)) x‖ ≤
      ‖iteratedFDeriv ℝ (k + 1) g x‖ := by
  simpa only [PiLp.norm_single, norm_one, mul_one] using
    hg.norm_iteratedFDeriv_wirtingerDeriv_apply_le (EuclideanSpace.single i (1 : ℂ))

/-- For `g` real `C²` at `x`, the derivative at `x` of `y ↦ ∂g(y) u` has norm at most
`‖D²g(x)‖ ‖u‖`: the case `k = 1` of
`ContDiffAt.norm_iteratedFDeriv_wirtingerDeriv_apply_le`. -/
theorem _root_.ContDiffAt.norm_fderiv_wirtingerDeriv_apply_le {x : V} (hg : ContDiffAt ℝ 2 g x)
    (u : V) :
    ‖fderiv ℝ (fun y ↦ wirtingerDeriv g y u) x‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ * ‖u‖ := by
  simpa only [norm_iteratedFDeriv_one] using
    hg.norm_iteratedFDeriv_wirtingerDeriv_apply_le (k := 1) u

/-- On `EuclideanSpace ℂ σ`, for `g` real `C²` at `x`, the derivative at `x` of
`y ↦ ∂g(y) eᵢ`, for the coordinate vector `eᵢ`, has norm at most `‖D²g(x)‖`: the case `k = 1`
of `ContDiffAt.norm_iteratedFDeriv_wirtingerDeriv_apply_single_le`. -/
theorem _root_.ContDiffAt.norm_fderiv_wirtingerDeriv_apply_single_le {σ : Type*} [Fintype σ]
    [DecidableEq σ] {g : EuclideanSpace ℂ σ → W} {x : EuclideanSpace ℂ σ}
    (hg : ContDiffAt ℝ 2 g x) (i : σ) :
    ‖fderiv ℝ (fun y ↦ wirtingerDeriv g y (EuclideanSpace.single i 1)) x‖ ≤
      ‖iteratedFDeriv ℝ 2 g x‖ := by
  simpa only [norm_iteratedFDeriv_one] using
    hg.norm_iteratedFDeriv_wirtingerDeriv_apply_single_le (k := 1) i

/-- For `g` real `C²` at `x`, the second Wirtinger derivative `∂_v ∂_u g` at `x` has norm at most
`‖D²g(x)‖ ‖u‖ ‖v‖`. -/
theorem _root_.ContDiffAt.norm_wirtingerDeriv_wirtingerDeriv_apply_le {x : V}
    (hg : ContDiffAt ℝ 2 g x) (u v : V) :
    ‖wirtingerDeriv (fun y ↦ wirtingerDeriv g y u) x v‖ ≤
      ‖iteratedFDeriv ℝ 2 g x‖ * ‖u‖ * ‖v‖ :=
  (norm_wirtingerDeriv_apply_le _ x v).trans
    (mul_le_mul_of_nonneg_right (hg.norm_fderiv_wirtingerDeriv_apply_le u) (norm_nonneg v))

/-- On `EuclideanSpace ℂ σ`, for `g` real `C²` at `x`, the second Wirtinger derivative `∂ⱼ ∂ᵢ g`
at `x`, along the coordinate vectors `eᵢ` and `eⱼ`, has norm at most `‖D²g(x)‖`. -/
theorem _root_.ContDiffAt.norm_wirtingerDeriv_wirtingerDeriv_apply_single_le {σ : Type*}
    [Fintype σ] [DecidableEq σ] {g : EuclideanSpace ℂ σ → W} {x : EuclideanSpace ℂ σ}
    (hg : ContDiffAt ℝ 2 g x) (i j : σ) :
    ‖wirtingerDeriv (fun y ↦ wirtingerDeriv g y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single j 1)‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ := by
  simpa only [PiLp.norm_single, norm_one, mul_one] using
    hg.norm_wirtingerDeriv_wirtingerDeriv_apply_le (EuclideanSpace.single i (1 : ℂ))
      (EuclideanSpace.single j 1)

/-- For `g` real `C²` at `x`, the derivative `\bar∂_w ∂_u g` at `x` has norm at most
`‖D(\bar∂_w g)(x)‖ ‖u‖`, where `\bar∂_w g = fun y ↦ \bar∂g(y) w`: the mixed Wirtinger
derivatives commute (`TauCeti.wirtingerDeriv_conjWirtingerDeriv_comm`), so the derivative is
`∂_u \bar∂_w g`. -/
theorem _root_.ContDiffAt.norm_conjWirtingerDeriv_wirtingerDeriv_apply_apply_le {x : V}
    (hg : ContDiffAt ℝ 2 g x) (u w : V) :
    ‖conjWirtingerDeriv (fun y ↦ wirtingerDeriv g y u) x w‖ ≤
      ‖fderiv ℝ (fun y ↦ conjWirtingerDeriv g y w) x‖ * ‖u‖ := by
  rw [← wirtingerDeriv_conjWirtingerDeriv_comm hg]
  exact norm_wirtingerDeriv_apply_le _ x u

/-- On `EuclideanSpace ℂ σ`, for `g` real `C²` at `x`, the derivative `\bar∂_w ∂ᵢ g` at `x`, along
the coordinate vector `eᵢ`, has norm at most `‖D(\bar∂_w g)(x)‖`, where
`\bar∂_w g = fun y ↦ \bar∂g(y) w`. -/
theorem _root_.ContDiffAt.norm_conjWirtingerDeriv_wirtingerDeriv_apply_single_apply_le
    {σ : Type*} [Fintype σ] [DecidableEq σ] {g : EuclideanSpace ℂ σ → W}
    {x : EuclideanSpace ℂ σ} (hg : ContDiffAt ℝ 2 g x) (i : σ) (w : EuclideanSpace ℂ σ) :
    ‖conjWirtingerDeriv (fun y ↦ wirtingerDeriv g y (EuclideanSpace.single i 1)) x w‖ ≤
      ‖fderiv ℝ (fun y ↦ conjWirtingerDeriv g y w) x‖ := by
  simpa only [PiLp.norm_single, norm_one, mul_one] using
    hg.norm_conjWirtingerDeriv_wirtingerDeriv_apply_apply_le (EuclideanSpace.single i (1 : ℂ)) w

/-- For `g` real `C³` at `x`, the derivative `\bar∂_w ∂_v ∂_u g` at `x` has norm at most
`‖D²(\bar∂_w g)(x)‖ ‖u‖ ‖v‖`, where `\bar∂_w g = fun y ↦ \bar∂g(y) w`: the mixed Wirtinger
derivatives commute (`TauCeti.wirtingerDeriv_conjWirtingerDeriv_comm`), so the derivative is
`∂_v ∂_u \bar∂_w g`. -/
theorem _root_.ContDiffAt.norm_conjWirtingerDeriv_wirtingerDeriv_wirtingerDeriv_apply_apply_le
    {x : V} (hg : ContDiffAt ℝ 3 g x) (u v w : V) :
    ‖conjWirtingerDeriv (fun y ↦ wirtingerDeriv (fun y' ↦ wirtingerDeriv g y' u) y v) x w‖ ≤
      ‖iteratedFDeriv ℝ 2 (fun y ↦ conjWirtingerDeriv g y w) x‖ * ‖u‖ * ‖v‖ := by
  rw [← wirtingerDeriv_conjWirtingerDeriv_comm (hg.wirtingerDeriv_apply (m := 2) le_rfl u)]
  -- Near `x`, `g` is `C²`, so `\bar∂_w ∂_u g = ∂_u \bar∂_w g` there.
  have heq : (fun y ↦ conjWirtingerDeriv (fun y' ↦ wirtingerDeriv g y' u) y w) =ᶠ[nhds x]
      fun y ↦ wirtingerDeriv (fun y' ↦ conjWirtingerDeriv g y' w) y u :=
    (hg.eventually (by simp)).mono fun y hy ↦
      (wirtingerDeriv_conjWirtingerDeriv_comm (hy.of_le (by norm_num)) w u).symm
  rw [heq.wirtingerDeriv_eq]
  have hw : ContDiffAt ℝ 2 (fun y ↦ conjWirtingerDeriv g y w) x :=
    hg.conjWirtingerDeriv_apply (m := 2) le_rfl w
  exact hw.norm_wirtingerDeriv_wirtingerDeriv_apply_le u v

/-- On `EuclideanSpace ℂ σ`, for `g` real `C³` at `x`, the derivative `\bar∂_w ∂ⱼ ∂ᵢ g` at `x`,
along the coordinate vectors `eᵢ` and `eⱼ`, has norm at most `‖D²(\bar∂_w g)(x)‖`, where
`\bar∂_w g = fun y ↦ \bar∂g(y) w`. -/
theorem
    _root_.ContDiffAt.norm_conjWirtingerDeriv_wirtingerDeriv_wirtingerDeriv_apply_single_apply_le
    {σ : Type*} [Fintype σ] [DecidableEq σ] {g : EuclideanSpace ℂ σ → W}
    {x : EuclideanSpace ℂ σ} (hg : ContDiffAt ℝ 3 g x) (i j : σ) (w : EuclideanSpace ℂ σ) :
    ‖conjWirtingerDeriv (fun y ↦ wirtingerDeriv
      (fun y' ↦ wirtingerDeriv g y' (EuclideanSpace.single i 1)) y (EuclideanSpace.single j 1))
        x w‖ ≤ ‖iteratedFDeriv ℝ 2 (fun y ↦ conjWirtingerDeriv g y w) x‖ := by
  simpa only [PiLp.norm_single, norm_one, mul_one] using
    hg.norm_conjWirtingerDeriv_wirtingerDeriv_wirtingerDeriv_apply_apply_le
      (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.single j 1) w

/-- For `g` real `C²` at `x` and at `y`, the derivatives of `z ↦ ∂g(z) u` at `x` and `y` differ
by at most `‖D²g(x) - D²g(y)‖ ‖u‖`, where `D²g` is `iteratedFDeriv ℝ 2 g`. -/
theorem norm_fderiv_wirtingerDeriv_apply_sub_le {x y : V} (hx : ContDiffAt ℝ 2 g x)
    (hy : ContDiffAt ℝ 2 g y) (u : V) :
    ‖fderiv ℝ (fun z ↦ wirtingerDeriv g z u) x - fderiv ℝ (fun z ↦ wirtingerDeriv g z u) y‖ ≤
      ‖iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y‖ * ‖u‖ := by
  rw [hx.fderiv_wirtingerDeriv_apply_eq_complexLinearPart,
    hy.fderiv_wirtingerDeriv_apply_eq_complexLinearPart, ← sub_apply,
    ← ContinuousLinearMap.complexLinearPart_sub]
  refine (ContinuousLinearMap.norm_complexLinearPart_apply_le _ u).trans_eq ?_
  rw [← ContinuousLinearMap.coe_flipₗᵢ (𝕜 := ℝ), ← LinearIsometryEquiv.map_sub,
    LinearIsometryEquiv.norm_map, norm_fderiv_fderiv_sub]

end DerivWirtingerApply

section DerivAntilinearPart

open ContinuousLinearMap

/-- The derivative of `y ↦ complexAntilinearPartL (Dg(y))`, a map into the real-linear
operators, is the derivative of `\bar∂g`, a map into the complex-antilinear operators, followed
by the inclusion `ContinuousLinearMap.restrictScalarsₛₗLI` of these into the real-linear
operators. This holds at every point: both sides vanish where `\bar∂g` is not differentiable. -/
theorem fderiv_complexAntilinearPartL_fderiv (g : V → W) (x : V) :
    fderiv ℝ (fun y ↦ complexAntilinearPartL (fderiv ℝ g y)) x =
      restrictScalarsₛₗLI.toContinuousLinearMap ∘L fderiv ℝ (conjWirtingerDeriv g) x := by
  set ι : (V →L⋆[ℂ] W) →L[ℝ] V →L[ℝ] W := restrictScalarsₛₗLI.toContinuousLinearMap
  have h : (fun y ↦ complexAntilinearPartL (fderiv ℝ g y)) = ι ∘ conjWirtingerDeriv g := by
    funext y
    rw [← restrictScalarsₛₗLI_comp_complexAntilinearPartCLM]
    simp [ι, conjWirtingerDeriv_eq_complexAntilinearPart]
  rw [h]
  exact ι.fderiv_comp_left_of_leftInverse complexAntilinearPartCLM (fun f ↦ by simp [ι]) _ x

/-- The derivatives of `y ↦ complexAntilinearPartL (Dg(y))` and of `\bar∂g` have the same
operator norm. -/
theorem norm_fderiv_complexAntilinearPartL_fderiv (g : V → W) (x : V) :
    ‖fderiv ℝ (fun y ↦ complexAntilinearPartL (fderiv ℝ g y)) x‖ =
      ‖fderiv ℝ (conjWirtingerDeriv g) x‖ := by
  rw [fderiv_complexAntilinearPartL_fderiv, LinearIsometry.norm_toContinuousLinearMap_comp]

end DerivAntilinearPart

section VaryingDirection

variable {x : V}

/-- **The Leibniz rule for the Wirtinger derivative** of `y ↦ T y (u y)`, for a map `T` into
complex-antilinear maps and a map `u`, both real differentiable at `x`:
`∂(T u)(x) v = T x (\bar∂u(x) v) + ∂T(x) v (u x)`. Since `T x` is antilinear, the complex-linear
part of `v ↦ T x (Du(x) v)` sees only the antilinear part `\bar∂u(x)` of `Du(x)`. -/
theorem wirtingerDeriv_clmₛₗ_apply_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : V → E →L⋆[ℂ] W} {u : V → E} (hT : DifferentiableAt ℝ T x)
    (hu : DifferentiableAt ℝ u x) (v : V) :
    wirtingerDeriv (fun y ↦ T y (u y)) x v =
      T x (conjWirtingerDeriv u x v) + wirtingerDeriv T x v (u x) := by
  -- `y ↦ T y` seen as a map into the real-linear operators
  set ι : (E →L⋆[ℂ] W) →L[ℝ] E →L[ℝ] W :=
    ContinuousLinearMap.restrictScalarsₛₗLI.toContinuousLinearMap
  have hι (L : E →L⋆[ℂ] W) (e : E) : ι L e = L e := by simp [ι]
  have hB : DifferentiableAt ℝ (fun y ↦ ι (T y)) x := ι.differentiableAt.comp x hT
  have hBf : fderiv ℝ (fun y ↦ ι (T y)) x = ι ∘L fderiv ℝ T x := ι.fderiv_comp_left hT
  simp only [← hι]
  rw [wirtingerDeriv_apply, fderiv_clm_apply hB hu, hBf, wirtingerDeriv_apply,
    conjWirtingerDeriv_apply u]
  simp [hι, map_smulₛₗ, smul_sub, smul_add, map_ofNat]
  abel

/-- The conjugate Wirtinger derivative of `y ↦ T y e`, for a map `T` into complex-linear maps
that is real differentiable at `x`, is that of `T` applied to `e`. -/
theorem conjWirtingerDeriv_clm_apply_const_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {T : V → E →L[ℂ] W} (hT : DifferentiableAt ℝ T x) (e : E) (v : V) :
    conjWirtingerDeriv (fun y ↦ T y e) x v = conjWirtingerDeriv T x v e := by
  have h := (ContinuousLinearMap.apply ℂ W e).conjWirtingerDeriv_comp_left hT
  simp only [ContinuousLinearMap.apply_apply] at h
  rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

/-- **The Leibniz rule for the conjugate Wirtinger derivative** of `y ↦ T y (u y)`, for a map `T`
into complex-linear maps and a map `u`, both real differentiable at `x`:
`\bar∂(T u)(x) v = T x (\bar∂u(x) v) + \bar∂T(x) v (u x)`. -/
theorem conjWirtingerDeriv_clm_apply_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {T : V → E →L[ℂ] W} {u : V → E} (hT : DifferentiableAt ℝ T x)
    (hu : DifferentiableAt ℝ u x) (v : V) :
    conjWirtingerDeriv (fun y ↦ T y (u y)) x v =
      T x (conjWirtingerDeriv u x v) + conjWirtingerDeriv T x v (u x) := by
  -- the real derivative of `y ↦ T y (u y)` sees `T y` as a real-linear map
  set R := ContinuousLinearMap.restrictScalarsL ℂ E W ℝ ℝ
  have hR : DifferentiableAt ℝ (fun y ↦ R (T y)) x := R.differentiableAt.comp x hT
  have hRf : fderiv ℝ (fun y ↦ R (T y)) x = R ∘L fderiv ℝ T x := R.fderiv_comp_left hT
  rw [show (fun y ↦ T y (u y)) = fun y ↦ R (T y) (u y) from rfl,
    conjWirtingerDeriv_apply, fderiv_clm_apply hR hu, hRf,
    conjWirtingerDeriv_apply, conjWirtingerDeriv_apply]
  simp only [ContinuousLinearMap.coe_restrict_scalarsL', add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.flip_apply, smul_add, map_add,
    map_smul, smul_apply, R]
  abel

end VaryingDirection

section Sub

open Topology

variable {x : V}

/-- The conjugate Wirtinger derivative of `e₂` at `x` is at most that of `e₁` plus the norm of
the derivative of `e₁ - e₂`, when both maps are real differentiable at `x`. -/
theorem norm_conjWirtingerDeriv_le_add_norm_fderiv_sub {e₁ e₂ : V → W}
    (h₁ : DifferentiableAt ℝ e₁ x) (h₂ : DifferentiableAt ℝ e₂ x) :
    ‖conjWirtingerDeriv e₂ x‖ ≤ ‖conjWirtingerDeriv e₁ x‖ + ‖fderiv ℝ (e₁ - e₂) x‖ := by
  have hd : conjWirtingerDeriv e₂ x =
      conjWirtingerDeriv e₁ x - conjWirtingerDeriv (e₁ - e₂) x := by
    rw [← conjWirtingerDeriv_sub h₁ (h₁.sub h₂), sub_sub_cancel]
  rw [hd, conjWirtingerDeriv_eq_complexAntilinearPart (g := e₁ - e₂)]
  exact (norm_sub_le _ _).trans
    (add_le_add le_rfl (fderiv ℝ (e₁ - e₂) x).norm_complexAntilinearPart_le)

/-- The derivative at `x` of the conjugate Wirtinger derivative of `e₂`, in the bundled
real-linear form `y ↦ complexAntilinearPartL (fderiv ℝ e₂ y)`, is at most that of `e₁` plus the
norm of the second derivative of `e₁ - e₂` at `x`, when both maps are `C²` over `ℝ` at `x`. -/
theorem norm_fderiv_complexAntilinearPartL_fderiv_le_add_norm_iteratedFDeriv_sub
    {e₁ e₂ : V → W} (h₁ : ContDiffAt ℝ 2 e₁ x) (h₂ : ContDiffAt ℝ 2 e₂ x) :
    ‖fderiv ℝ (fun y ↦ ContinuousLinearMap.complexAntilinearPartL (fderiv ℝ e₂ y)) x‖ ≤
      ‖fderiv ℝ (fun y ↦ ContinuousLinearMap.complexAntilinearPartL (fderiv ℝ e₁ y)) x‖ +
        ‖iteratedFDeriv ℝ 2 (e₁ - e₂) x‖ := by
  set P : (V →L[ℝ] W) →L[ℝ] V →L[ℝ] W := ContinuousLinearMap.complexAntilinearPartL
  have hd (g : V → W) (hg : ContDiffAt ℝ 2 g x) : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h₁₂ : ContDiffAt ℝ 2 (e₁ - e₂) x := h₁.sub h₂
  have hPd (g : V → W) (hg : ContDiffAt ℝ 2 g x) :
      DifferentiableAt ℝ (fun y ↦ P (fderiv ℝ g y)) x :=
    P.differentiableAt.comp x (hd g hg)
  -- Near `x`, `P ∘ D e₂ = P ∘ D e₁ - P ∘ D (e₁ - e₂)`.
  have hev : (fun y ↦ P (fderiv ℝ e₂ y)) =ᶠ[𝓝 x]
      fun y ↦ P (fderiv ℝ e₁ y) - P (fderiv ℝ (e₁ - e₂) y) := by
    filter_upwards [h₁.eventually_differentiableAt (by simp),
      h₂.eventually_differentiableAt (by simp)] with y hy₁ hy₂
    rw [← map_sub, fderiv_sub hy₁ hy₂, sub_sub_cancel]
  rw [hev.fderiv_eq, fderiv_fun_sub (hPd e₁ h₁) (hPd _ h₁₂)]
  have hb : ‖fderiv ℝ (fun y ↦ P (fderiv ℝ (e₁ - e₂) y)) x‖ ≤
      ‖iteratedFDeriv ℝ 2 (e₁ - e₂) x‖ := by
    rw [fderiv_fun_comp x P.differentiableAt (hd _ h₁₂), P.fderiv,
      ← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
    exact (P.opNorm_comp_le _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_complexAntilinearPartL_le)
  exact (norm_sub_le (E := V →L[ℝ] V →L[ℝ] W) _ _).trans (add_le_add le_rfl hb)

end Sub

section Chart

open Complex

/-- Twice `I` times the conjugate Wirtinger derivative measures how far `Dg(x)` is from
commuting with `I`: `2 I \bar∂g(x) v = I Dg(x) v - Dg(x)(I v)`, for every `g`. -/
theorem two_smul_I_smul_conjWirtingerDeriv_apply (g : V → W) (x v : V) :
    (2 : ℂ) • I • conjWirtingerDeriv g x v = I • fderiv ℝ g x v - fderiv ℝ g x (I • v) := by
  simp only [conjWirtingerDeriv_apply, smul_add, smul_smul]
  match_scalars
  · ring
  · linear_combination I_mul_I

/-- The defect of complex linearity of an open partial homeomorphism `e` between complex normed
spaces: if `e` is real differentiable at `p ∈ e.source` and `e.symm` at `e p`, then
`De⁻¹(I • De_p v) - I • v = De⁻¹(2 I \bar∂e(p) v)`. -/
theorem _root_.OpenPartialHomeomorph.fderiv_symm_I_smul_fderiv_apply_sub_I_smul
    (e : OpenPartialHomeomorph V W) {p : V} (hp : p ∈ e.source) (hd : DifferentiableAt ℝ e p)
    (hds : DifferentiableAt ℝ e.symm (e p)) (v : V) :
    fderiv ℝ e.symm (e p) (I • fderiv ℝ e p v) - I • v =
      fderiv ℝ e.symm (e p) ((2 : ℂ) • I • conjWirtingerDeriv e p v) := by
  rw [two_smul_I_smul_conjWirtingerDeriv_apply, map_sub,
    e.fderiv_symm_apply_fderiv_apply_of_mem_source hp hd hds]

/-- The defect of complex linearity of an open partial homeomorphism `e` between complex normed
spaces is bounded by its conjugate Wirtinger derivative: if `e` is real differentiable at
`p ∈ e.source` and `e.symm` at `e p`, then
`‖De⁻¹(I • De_p v) - I • v‖ ≤ 2 ‖De⁻¹‖ ‖\bar∂e(p)‖ ‖v‖`. -/
theorem _root_.OpenPartialHomeomorph.norm_fderiv_symm_I_smul_fderiv_apply_sub_I_smul_le
    (e : OpenPartialHomeomorph V W) {p : V} (hp : p ∈ e.source) (hd : DifferentiableAt ℝ e p)
    (hds : DifferentiableAt ℝ e.symm (e p)) (v : V) :
    ‖fderiv ℝ e.symm (e p) (I • fderiv ℝ e p v) - I • v‖ ≤
      2 * ‖fderiv ℝ e.symm (e p)‖ * ‖conjWirtingerDeriv e p‖ * ‖v‖ := by
  rw [e.fderiv_symm_I_smul_fderiv_apply_sub_I_smul hp hd hds]
  calc _ ≤ ‖fderiv ℝ e.symm (e p)‖ * ‖(2 : ℂ) • I • conjWirtingerDeriv e p v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ e.symm (e p)‖ * (2 * ‖conjWirtingerDeriv e p v‖) := by simp [norm_smul]
    _ ≤ ‖fderiv ℝ e.symm (e p)‖ * (2 * (‖conjWirtingerDeriv e p‖ * ‖v‖)) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ v
    _ = _ := by ring

end Chart

end TauCeti

end
