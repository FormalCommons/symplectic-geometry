/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Analysis.ODE.Linear
public import TauCeti.Geometry.Manifold.Morse.Index
public import SymplecticGeometry.LinearAlgebra.Symplectic.LiouvilleSpectrum
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Model
public import TauCeti.Geometry.Symplectic.Orientation
import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Pullback
import SymplecticGeometry.Analysis.ODE.LyapunovBilinForm
import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Support
import SymplecticGeometry.Geometry.Manifold.SmoothIsotopy.NearFixedPoint
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import SymplecticGeometry.Geometry.Symplectic.Liouville.Chart
import SymplecticGeometry.Geometry.Symplectic.Manifold.Darboux
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.LinearPath
import SymplecticGeometry.Geometry.Manifold.Morse.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Morse.Submersion
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.Function
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.LiouvilleField
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Opens
import SymplecticGeometry.Geometry.Symplectic.Liouville.VectorField
import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import SymplecticGeometry.Analysis.Normed.Operator.NormedSpace
import SymplecticGeometry.Geometry.Symplectic.Liouville.GradientLike
import SymplecticGeometry.Geometry.Symplectic.Manifold.SymplecticOrientation
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Weinstein structures near a critical point

This file collects the homotopies of a Weinstein structure `(ω, X, f)` that change it only near a
point `p`, used to put it in a normal form there.

## Transport along a change of chart

Let `U ⊆ M` be open with `p ∈ U`, and `(ω', X', f')` a form, a field and a function on `U`, read
as a manifold. Let `ψ` be smooth near `p`, with `ψ p = p` and orientation-preserving derivative
at `p`, such that `ψ^*(ω, X, f)` agrees with `(ω', X', f')` near `p`. Then there is a
Weinstein homotopy from `(ω, X, f)`, equal to it off a compact subset `K` of `U`, ending equal to
`(ω', X', f')` near `p`, whose functions keep every regular value of `f` and take on `K` only
values within a given `ε > 0` of `f p`; if `p` is the only zero of `X` in `U`, it is the only
zero of each field of the homotopy in `U`
(`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhds_of_mpullback`).

The homotopy is `t ↦ Φ_t^*(ω, X, f)` for a diffeotopy `Φ` supported in a compact subset of
`U ∩ f ⁻¹' (f p - ε, f p + ε)`, fixing `p`, whose final map equals `ψ` near `p`
(`SymplecticGeometry.exists_diffeotopy_forall_apply_eq_self_eventuallyEq`); it is a Weinstein
homotopy by `SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_diffeotopy`. Each `Φ_t`
fixes the complement of the support, so it maps `U` into itself, and the zeros of `Φ_t^* X` in `U`
are the preimages of those of `X`.

The orientation hypothesis cannot be dropped: the final map of a diffeotopy preserves orientation
(`TauCeti.Diffeotopy.isOrientationPreservingAt_final`), and along a Weinstein homotopy the sign of
`(ω t)ⁿ` at `p` relative to `ωⁿ` is constant, `2 n` being the dimension. On `ℝ²` with
`ω = dx ∧ dy`, `X = ½ (x ∂ₓ + y ∂_y)`, `f = x² + y²`, `p = 0` and `ψ (x, y) = (y, x)`, the
structure `ψ^*(ω, X, f) = (-ω, X, f)` is not the end of any Weinstein homotopy from `(ω, X, f)`.

## Field then function on a chosen open set

Let `e` be a chart of the maximal atlas, and `V ∋ p` an open subset of `e.source` on which `ω`
reads in `e` as the constant form of a linear symplectic form `σ` and `f` stays within `ε` of
`f p`. Let `A` be a linear Liouville field of `σ` such that every field reading in `e` as
`z ↦ A (z - e p)` near `e p` is gradient-like for `f` at `p`, and `Q` a Lyapunov form of `A`.
Then a Weinstein homotopy with the form fixed, supported in a compact subset of `V`, ends with the
field `z ↦ A (z - e p)` and the function `f p + Q (z - e p) (z - e p) / 2` near `p`, read in `e`
(`IsWeinsteinStructure.exists_isWeinsteinHomotopy_mpullback_eventuallyEq_apply_sub_of_subset`).
The next two sections differ only in how they check the hypothesis on `A` and which `Q` they take.

On `V`, the field that reads as `z ↦ A (z - e p)` is a smooth Liouville field of `ω`
(`TauCeti.SymplecticForm.contMDiff_and_isLiouvilleVectorField_mpullback_apply_sub`); extended by
`0`, it is gradient-like for `f` at `p` by hypothesis, so `p` is a critical point of `f`. Then
`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_field_eq_nhds` moves the
field to it with `f` fixed, and
`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_function_eq_nhds` moves the
function to the model of `Q` with that field fixed
(`SymplecticGeometry.isGradientLikeAt_add_apply_sub_apply_sub_div_two_of_mpullback_eventuallyEq`).
The two are glued at the barriers of `f`
(`SymplecticGeometry.IsWeinsteinHomotopy.trans_of_isRegularValue_of_notMem`). Every field along
the way is gradient-like for `f`, so its zeros are the critical points of `f`.

## The linear model at a nondegenerate critical point

Let `p` be a nondegenerate critical point of `f`, and `e` a chart of the maximal atlas at `p` in
which `ω` reads, near `e p`, as the constant form of a linear symplectic form `σ`, as in a Darboux
chart. Write `A` for the derivative at `e p` of `X` read in `e`, and `B` for the second derivative
of `f ∘ e.symm` at `e p`. A Weinstein homotopy with the form fixed, supported in a compact subset
of `U`, ends with the field `z ↦ A (z - e p)` and the function `f p + B (z - e p) (z - e p) / 2`
near `p`, read in `e`
(`IsWeinsteinStructure.exists_isWeinsteinHomotopy_mpullback_eventuallyEq_fderiv_apply_sub`).
This is the first step of the proof of Proposition 12.12 of [CieliebakEliashberg2012] in the
hyperbolic case.

The operator `A` is a linear Liouville field of `σ`
(`TauCeti.IsLiouvilleVectorField.apply_fderiv_mpullback_symm_add`), and the Hessian `B` is a
Lyapunov form of `A`
(`SymplecticGeometry.IsGradientLikeAt.exists_pos_mul_norm_sq_le_fderiv_fderiv_of_mem_maximalAtlas`),
so a field reading as `z ↦ A (z - e p)` near `e p` is gradient-like for `f` at `p`
(`SymplecticGeometry.isGradientLikeAt_of_mpullback_eventuallyEq_apply_sub`). The section on a
chosen open set, with `Q = B`, gives the homotopy; the critical points of `f` are the zeros of
`X`.

## One piece of a path of linear fields

Let `e` be a chart of the maximal atlas at `p` in which, near `p`, the form `ω` is a constant
linear symplectic form `ω₀` and `f` is the quadratic model `f p + R (z - e p) (z - e p) / 2`. Let
`A` be a linear Liouville field of `ω₀` of which `R` is a Lyapunov form, and `Q` another
Lyapunov form of `A`. Then a Weinstein homotopy with the form fixed, supported in a compact
subset of `U`, ends with the field `z ↦ A (z - e p)` and the function
`f p + Q (z - e p) (z - e p) / 2` near `p`, read in `e`
(`IsWeinsteinStructure.exists_isWeinsteinHomotopy_mpullback_eventuallyEq_apply_sub`).
It is one piece of the path of linear fields in the proof of Proposition 12.12 of
[CieliebakEliashberg2012]; the field the structure has near `p` at the start plays no role.

Since `R` is a Lyapunov form of `A`, a field reading as `z ↦ A (z - e p)` near `e p` is
gradient-like for the model of `R`, hence for `f`
(`SymplecticGeometry.isGradientLikeAt_add_apply_sub_apply_sub_div_two_of_mpullback_eventuallyEq`),
and the section on a chosen open set gives the homotopy. The zeros in `U` of its fields, and the
critical points of its final function there, are critical points of `f` in `U`, that is `p`.

## Along a path of linear fields

With `e`, `ω₀` and `f` as in the previous section, the model function being
`f p + Q (z - e p) (z - e p) / 2`, let `t ↦ A t`, `t ∈ [0, 1]`, be a continuous family of
linear Liouville fields of `ω₀`, none of which has a rotating pair, with `Q` a Lyapunov form of
`A 0`, and let `Q'` be a Lyapunov form of `A 1`. Then a Weinstein homotopy with the form
fixed, supported in a compact subset of `U`, ends with the field `z ↦ A 1 (z - e p)` and the
function `f p + Q' (z - e p) (z - e p) / 2` near `p`, read in `e`
(`IsWeinsteinStructure.exists_isWeinsteinHomotopy_mpullback_eventuallyEq_apply_sub_of_continuous`).
These are steps 3 and 4 of the hyperbolic case of the proof of Proposition 12.12 of
[CieliebakEliashberg2012]; again, the field near `p` at the start plays no role.

By compactness of `[0, 1]`, there are `N > 0` and forms `R i`, `i < N`, with `R i` a Lyapunov form
of every `A t` for `t ∈ [i / N, (i + 1) / N]`
(`ContinuousLinearMap.exists_forall_mul_norm_sq_le_apply_of_continuous`). A first piece of the
previous section moves the field near `p` to `A 0` and the function from `Q` to `R 0`; then the
`k`-th piece moves the field to `A (k / N)` and the function from `R (k - 1)` to `R k`, or to
`Q'` for the last. The pieces are appended one by one, each glued to the homotopy so far at the
barriers of `f` (`SymplecticGeometry.IsWeinsteinHomotopy.trans_of_isRegularValue`).

## From the linear model back to a local structure

Let `e` be a chart of the maximal atlas at `p`, and `(X', f')` a Liouville field of `ω` on `U` and
a function with a nondegenerate critical point at `p` of value `f p`, the field gradient-like for
the function near `p`. If `X` reads in `e` near `e p` as the linear field `z ↦ A' (z - e p)`,
where `A'` is the derivative of `X'` read in `e` at `e p`, then a Weinstein homotopy with the form
fixed, supported in a compact subset of `U`, ends equal to `(X', f')` near `p`
(`IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhds_of_mpullback_eventuallyEq_apply_sub`).
The function of `(ω, X, f)` near `p` plays no role.

The second derivative of `f'` read in `e` at `e p` is a Lyapunov form of `A'`
(`SymplecticGeometry.IsGradientLikeAt.exists_pos_mul_norm_sq_le_fderiv_fderiv_of_mem_maximalAtlas`),
so `X` is gradient-like for `f'` near `p`
(`SymplecticGeometry.isGradientLikeAt_of_mpullback_eventuallyEq_apply_sub`). Hence
`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_function_eq_nhds` moves the
function to `f'` with `X` fixed, and then
`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_field_eq_nhds` moves the field
to `X'` with the new function fixed. Both work in the part of `U` where `f` stays within `ε` of
`f p`, and they are glued at the barriers of `f`
(`SymplecticGeometry.IsWeinsteinHomotopy.trans_of_isRegularValue_of_notMem`). A zero in `U` of a
field of the second homotopy is a critical point of the new function: in the support of the first
homotopy it is `p`, and outside it a critical point of `f`, so a zero of `X`.

## The normal form at a nondegenerate critical point, with the form fixed

Let `p` be a nondegenerate critical point of `f`, the only zero of `X` in `U`, and `(X', f')` a
Liouville field of `ω` on `U` and a function with a nondegenerate critical point at `p` of value
`f p` and of the same Morse index, the field gradient-like for the function near `p`. Then a
Weinstein homotopy with the form fixed, supported in a compact subset of `U`, ends equal to
`(X', f')` near `p`, and keeps `f` if `f' = f` on `U`
(`IsWeinsteinStructure.exists_isWeinsteinHomotopy_field_function_eq_nhds`). This is the
hyperbolic case of Proposition 12.12 of [CieliebakEliashberg2012] for a local structure with the
same form.

If `f' = f` on `U`, moving the field alone is enough
(`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_field_eq_nhds`). Otherwise,
take a chart `e` of the maximal atlas at `p` in which `ω` is a constant form `σ`
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_mem_maximalAtlas_mpullback_symm_eq_constSmooth`).
The linearizations `A` of `X` and `A'` of `X'` at `p`, read in `e`, are hyperbolic linear
Liouville fields of `σ` with stable subspaces of the same dimension
(`TauCeti.SymplecticForm.coe_mem_hyperbolicLiouvilleEnds_of_le_apply`). For `A'`, this is
`SymplecticGeometry.IsGradientLikeAt.coe_mem_hyperbolicLiouvilleEnds`, for a field `Y'` on `M`
that is `C¹` at `p` with `L_{Y'} ω = ω` at `p`, an identity read off `A'`
(`TauCeti.apply_fderiv_mpullback_symm_add_of_mlieDerivForm_apply_eq`). Both facts pass from `X'`
on `U` to `Y'` at `p` (`TauCeti.Manifold.contMDiffAt_tangentBundle_of_forall_eq`,
`TauCeti.IsLiouvilleVectorField.mlieDerivForm_apply_eq_of_forall_eq`). A path of such
fields joins them (`TauCeti.SymplecticForm.joinedIn_hyperbolicLiouvilleEnds`). The homotopy is
the linear model at `p`, then the path, then the way back to `(X', f')`, glued at the barriers of
`f` (`SymplecticGeometry.IsWeinsteinHomotopy.trans_of_isRegularValue_of_notMem`).

## The standard handle at a nondegenerate critical point

Let `p` be a nondegenerate critical point of `f` of Morse index `k`, the only zero of `X` in
`U`, and `e` a chart of the maximal atlas at `p` in which `ω` reads, near `e p`, as the
constant form of `σ`, with `L` a linear isomorphism carrying `σ` to the form of the standard
handle on `ℂᵏ × ℂᵐ` (`Handle/Model.lean`). Then a Weinstein homotopy with the form fixed,
supported in a compact subset of `U`, ends with the field `modelHandleField k m` and the function
`f p + modelHandle k m a b` near `p`, read in `e` through `L` and centred at `e p`
(`IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_modelHandle_nhds`). This is Corollary 12.13
of [CieliebakEliashberg2012].

It is the previous section for the local structure given by the model. On the part of `U` where
`ω` is constant in `e`, the handle field read in `E`, `A = L⁻¹ ∘ modelHandleField k m ∘ L`, is
a smooth Liouville field
(`TauCeti.SymplecticForm.contMDiff_and_isLiouvilleVectorField_mpullback_apply_sub`, by
`SymplecticGeometry.prod_imInnerSymplecticForm_modelHandleField_add`). The model function is
`f p + Q (e x - e p) (e x - e p) / 2` for the bilinear form `Q` of
`SymplecticGeometry.modelHandleBilin` read through `L`, a Lyapunov form of `A`: the bound
`SymplecticGeometry.min_mul_norm_sq_le_fderiv_modelHandle_modelHandleField` of the model moves
along `L` by `ContinuousLinearEquiv.mul_norm_sq_le_comp`. So the field is
gradient-like for it near `p`
(`SymplecticGeometry.isGradientLikeAt_add_apply_sub_apply_sub_div_two_of_mpullback_eventuallyEq`).
The map `x ↦ L (e x - e p)` is a local diffeomorphism, since `z ↦ L (z - e p)` is the
diffeomorphism `Diffeomorph.smulAdd` followed by `ContinuousLinearEquiv.toDiffeomorph`. Along it,
the nondegenerate critical point `0` of
`modelHandle k m a b`, of index `k` (`SymplecticGeometry.isMorse_modelHandle`,
`SymplecticGeometry.manifoldMorseIndex_modelHandle`), pulls back to one at `p` of the same index
(`IsLocalDiffeomorphAt.isManifoldNondegenerateCriticalPoint_comp`,
`TauCeti.IsRegularPoint.manifoldMorseIndex_comp`).

## The normal form at a nondegenerate critical point

Let `p` be a nondegenerate critical point of `f`, the only zero of `X` in `U`, and `(ω', X', f')`
a symplectic form, a smooth Liouville field of it and a smooth function on `U`, with `p` a
nondegenerate critical point of `f'` of value `f p` and of the same Morse index, `X'`
gradient-like for `f'` near `p`, and the symplectic orientation of `ω'` at `p` that of `ω`. Then a
Weinstein homotopy, supported in a compact subset of `U`, ends equal to `(ω', X', f')` near `p`
(`IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhds_of_isManifoldNondegenerateCriticalPoint`).
This is the hyperbolic case of Proposition 12.12 of [CieliebakEliashberg2012]; the orientation
hypothesis is needed, by the example of the section on transport along a change of chart.

Darboux charts of `ω` and `ω'` at `p` give a change of chart `ψ` fixing `p`, of positive
determinant, with `ψ^* ω = ω'` near `p`
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_mpullback_eq_of_orientation_eq`); it is a local
diffeomorphism at `p` by the inverse function theorem
(`TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv`). Pushing `(X', f')` forward along `ψ`
(`SymplecticGeometry.IsGradientLikeAt.exists_isLiouvilleVectorField_of_isLocalDiffeomorphAt`)
gives a local structure for `ω` itself, which the fixed-form normal form reaches; transport along
`ψ` then ends at `(ω', X', f')`, and the two homotopies are glued at the barriers of `f`
(`SymplecticGeometry.IsWeinsteinHomotopy.trans_of_isRegularValue`).

## Main results

* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhds_of_mpullback`: a
  Weinstein homotopy, supported near `p`, from a Weinstein structure to its pull-back along an
  orientation-preserving local diffeomorphism fixing `p`, near `p`.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_mpullback_eventuallyEq_apply_sub_of_subset`:
  the field and then the function moved to a linear model near `p`, on a chosen open set in a
  chart where the form is constant.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_mpullback_eventuallyEq_fderiv_apply_sub`:
  a Weinstein homotopy, supported near a nondegenerate critical point `p`, to the linear field and
  the quadratic function of the structure at `p`, read in a chart where the form is constant.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_mpullback_eventuallyEq_apply_sub`:
  one piece of a path of linear fields near a critical point, the field first and then the
  function.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_mpullback_eventuallyEq_apply_sub_of_continuous`:
  the linear model near a critical point moved along a path of linear fields.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhds_of_mpullback_eventuallyEq_apply_sub`:
  a Weinstein homotopy, supported near `p`, from a structure whose field is linear in a chart near
  `p` to a local structure with that linearization.
* `SymplecticGeometry.IsGradientLikeAt.coe_mem_hyperbolicLiouvilleEnds`: the
  linearization, in a chart where the form is constant, of a field that is `C¹` and Liouville at
  `p`, and gradient-like at a nondegenerate critical point `p`, is a hyperbolic linear Liouville
  field of the Morse index.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_field_function_eq_nhds`: a Weinstein
  homotopy with the form fixed, supported near a nondegenerate critical point `p`, to a local
  structure with a nondegenerate critical point of the same value and index at `p`.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_modelHandle_nhds`: a Weinstein homotopy
  with the form fixed, supported near a nondegenerate critical point `p`, to the standard handle
  read in a chart where the form is constant.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhds_of_isManifoldNondegenerateCriticalPoint`:
  a Weinstein homotopy, supported near a nondegenerate critical point `p`, to a local structure
  with a form of the same orientation at `p` and a nondegenerate critical point of the same value
  and index there.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §12.4, the proof of Proposition 12.12 and Corollary 12.13
-/

public section

open Filter Set TauCeti Module
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

/-- **The linearization of a Liouville field at a nondegenerate critical point.** Let `Y` be a
vector field on `M`, `C¹` at `p`, with `L_Y ω = ω` at `p`, and gradient-like near `p` for a
function `f'` with a nondegenerate critical point at `p`. Let `e` be a chart of the maximal atlas
at `p` in which `ω` reads, near `e p`, as the constant form `σ`. If the field that `Y` pulls back
to in `e` has derivative `A` at `e p`, then `A` is a hyperbolic linear Liouville field of `σ`
whose index is the Morse index of `f'` at `p`. -/
theorem IsGradientLikeAt.coe_mem_hyperbolicLiouvilleEnds {p : M}
    {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hY : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% Y) p)
    (hYω : mlieDerivForm Y ω.val p = ω.val p) {f' : M → ℝ} (hYf' : IsGradientLikeAt f' Y p)
    (hpf' : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f' p)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (⊤ : ℕ∞) M)
    (hpe : p ∈ e.source) {σ : SymplecticForm E}
    (hσ : ∀ᶠ z in 𝓝 (e p), mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm ω.val z = σ.constSmooth.val z)
    {A : E →L[ℝ] E} (hA : HasFDerivAt (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm Y) A (e p)) :
    (A : E →ₗ[ℝ] E) ∈ σ.hyperbolicLiouvilleEnds (manifoldMorseIndex 𝓘(ℝ, E) f' p) := by
  have hσA : ∀ u v, σ (A u) v + σ u (A v) = σ u v := by
    rw [← hA.fderiv]
    exact apply_fderiv_mpullback_symm_add_of_mlieDerivForm_apply_eq hY hYω
      (hYf'.eq_zero_iff.2 hpf'.mem_criticalPoints) he hpe hσ
  obtain ⟨c, hc, hcB⟩ := hYf'.exists_pos_mul_norm_sq_le_fderiv_fderiv_of_mem_maximalAtlas hpf' he
    hpe hA
  exact SymplecticForm.coe_mem_hyperbolicLiouvilleEnds_of_le_apply hσA
    (hpf'.isSymmSndFDerivAt_comp_symm_of_mem_maximalAtlas he hpe) hc hcB
    (hYf'.finrank_stableSubspace_eq_manifoldMorseIndex_of_mem_maximalAtlas hpf' he hpe hA)

namespace IsWeinsteinStructure

/-- **Transporting a Weinstein structure along a change of chart near a point.** Let
`(ω, X, f)` be a Weinstein structure on a Hausdorff manifold `M`, `U ⊆ M` open with `p ∈ U`, and
`ω'`, `X'`, `f'` a two-form, a vector field and a function on `U`. Let `ψ : M → M` be smooth on
an open `O ∋ p`, with `ψ p = p` and with derivative at `p`, read in the chart at `p`, of positive
determinant, such that near `p` the form `ω'` is the pull-back of `ω` along `ψ`, the fields `X'`
and `X` are `ψ`-related, and `f' = f ∘ ψ`. Then for every `ε > 0` there are a compact `K ⊆ U` and
a Weinstein homotopy `(ω t, X t, f t)` such that

* it starts at `(ω, X, f)` and equals it at every time outside `K`;
* `(ω 1, X 1, f 1)` equals `(ω', X', f')` near `p`;
* every regular value of `f` is a regular value of every `f t`, and `f t` maps `K` into
  `(f p - ε, f p + ε)`;
* if `p` is the only zero of `X` in `U`, then it is the only zero of every `X t` in `U`. -/
theorem exists_isWeinsteinHomotopy_eq_nhds_of_mpullback [T2Space M]
    (hW : IsWeinsteinStructure ω X f) {U : TopologicalSpace.Opens M} {p : M} (hp : p ∈ U)
    {ω' : SmoothTwoForm 𝓘(ℝ, E) U} {X' : (x : U) → TangentSpace 𝓘(ℝ, E) x} {f' : U → ℝ}
    {O : Set M} (hO : IsOpen O) (hpO : p ∈ O) {ψ : M → M}
    (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) (⊤ : ℕ∞) ψ O) (hψp : ψ p = p)
    (hdet : 0 < (fderiv ℝ (chartAt E p ∘ ψ ∘ (chartAt E p).symm) (chartAt E p p)).det)
    (hω' : ∀ᶠ y : U in 𝓝 ⟨p, hp⟩, mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) ψ ω.val y = ω'.val y)
    (hX' : ∀ᶠ y : U in 𝓝 ⟨p, hp⟩, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ y (X' y) = X (ψ y))
    (hf' : ∀ᶠ y : U in 𝓝 ⟨p, hp⟩, f (ψ y) = f' y) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧
      ∃ (ωt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
        (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
        IsWeinsteinHomotopy ωt Xt ft ∧ ωt 0 = ω ∧ Xt 0 = X ∧ ft 0 = f ∧
        (∀ t, ∀ x ∉ K, (ωt t).val x = ω.val x ∧ Xt t x = X x ∧ ft t x = f x) ∧
        (∀ᶠ y : U in 𝓝 ⟨p, hp⟩, (ωt 1).val y = ω'.val y ∧ Xt 1 y = X' y ∧ ft 1 y = f' y) ∧
        (∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c) ∧
        (∀ t, ft t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        ((∀ x ∈ U, X x = 0 → x = p) → ∀ t, ∀ x ∈ U, Xt t x = 0 → x = p) := by
  have hf := hW.isGeneralizedMorse.contMDiff
  -- The open set where the diffeotopy may move points.
  set V : Set M := U ∩ f ⁻¹' Ioo (f p - ε) (f p + ε)
  have hV : IsOpen V := U.isOpen.inter (isOpen_Ioo.preimage hf.continuous)
  have hpV : p ∈ V := ⟨hp, by simp [hε]⟩
  obtain ⟨Φ, K, hK, hKV, hΦK, hΦp, hΦψ⟩ :=
    exists_diffeotopy_forall_apply_eq_self_eventuallyEq hV hpV hO hpO hψ hψp hdet
  -- Each time slice fixes `Kᶜ`, so it maps every set containing `K` into itself.
  have hmaps (t : unitInterval) {S : Set M} (hS : K ⊆ S) {x : M} (hx : x ∈ S) :
      Φ.timeSlice t x ∈ S :=
    Diffeotopy.mapsTo_timeSlice_of_forall_notMem (fun y hy ↦ hΦK t y (hy ∘ @hS y)) hx
  -- Near `p`, read in `U`, the final map equals `ψ` near each point.
  have hnear : ∀ᶠ y : U in 𝓝 ⟨p, hp⟩, (Φ.timeSlice 1 : M → M) =ᶠ[𝓝 (y : M)] ψ := by
    have h := hΦψ.eventuallyEq_nhds
    rw [Diffeotopy.final_def] at h
    exact (continuous_subtypeVal.continuousAt (x := (⟨p, hp⟩ : U))).eventually h
  refine ⟨K, hK, hKV.trans inter_subset_left,
    fun t ↦ SmoothForm.mpullback (Φ.timeSlice t) (Φ.timeSlice t).contMDiff ω,
    fun t ↦ VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.timeSlice t) X,
    fun t ↦ f ∘ Φ.timeSlice t, hW.isWeinsteinHomotopy_diffeotopy Φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · simp
  · simp
  · simp
  · intro t x hx
    have hK' := hK.isClosed.isOpen_compl
    refine ⟨Diffeotopy.mpullback_timeSlice_apply_of_mem hK' hΦK ω t hx,
      Diffeotopy.vectorField_mpullback_timeSlice_apply_of_mem hK' hΦK X t hx, ?_⟩
    simp [(Diffeotopy.timeSlice_eventuallyEq_id hK' (hΦK t) hx).eq_of_nhds]
  · filter_upwards [hnear, hω', hX', hf'] with y hy hyω hyX hyf
    have hψy : Φ.timeSlice 1 (y : M) = ψ y := hy.eq_of_nhds
    refine ⟨?_, ?_, ?_⟩
    · rw [SmoothForm.coe_mpullback, hy.mpullback_eq, hyω]
    · refine (VectorField.mpullback_apply_eq_iff
        ((Φ.timeSlice 1).isInvertible_mfderiv (by simp)) X (X' y)).2 ?_
      rw [hy.mfderiv_eq]
      -- `tangentSpaceCast` identifies the tangent spaces at the equal points `ψ y` and `Φ_1 y`.
      exact ((congrArg (fun z ↦ tangentSpaceCast 𝓘(ℝ, E) z (Φ.timeSlice 1 y) (X z)) hψy).trans
        (congrArg (tangentSpaceCast 𝓘(ℝ, E) (ψ y) (Φ.timeSlice 1 y)) hyX.symm)).symm
    · rw [Function.comp_apply, hψy, hyf]
  · exact fun c hc t ↦ ((Φ.timeSlice t).isRegularValue_comp_iff (by simp)).2 hc
  · rintro t _ ⟨x, hx, rfl⟩
    exact (hmaps t hKV (hKV hx)).2
  · intro h0 t x hx (hXt : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.timeSlice t) X x = 0)
    have hx' : Φ.timeSlice t x ∈ (U : Set M) := hmaps t (hKV.trans inter_subset_left) hx
    have h1 : X (Φ.timeSlice t x) = 0 :=
      (VectorField.mpullback_apply_eq_zero_iff
        ((Φ.timeSlice t).isInvertible_mfderiv (by simp)) X).1 hXt
    exact (Φ.timeSlice t).injective
      ((h0 _ hx' h1).trans ((Φ.timeSlice_apply t p).trans (hΦp t)).symm)

/-- **Field then function near a critical point, on a chosen open set.** Let `(ω, X, f)` be a
Weinstein structure on a Hausdorff manifold, `e` a chart of the maximal atlas, and `V ∋ p` an open
subset of `e.source` on which `ω` reads in `e` as the constant form of a linear symplectic form `σ`
and `f` takes values in `(f p - ε, f p + ε)`. Let `A` be a linear Liouville field of `σ`, such
that every vector field reading in `e` as `z ↦ A (z - e p)` near `e p` is gradient-like for `f` at
`p`, and let `Q` be a symmetric bilinear form with `c * ‖v‖ ^ 2 ≤ Q v (A v)` for some `c > 0`.
Then there are a compact `K ⊆ V` and a Weinstein homotopy `(ω, X t, f t)` with the form fixed
such that

* it starts at `(X, f)` and equals it at every time outside `K`;
* the zeros of every `X t` are the critical points of `f`;
* near `p`, `X 1` reads in `e` as `z ↦ A (z - e p)`, and `f 1` as
  `f p + Q (z - e p) (z - e p) / 2`;
* every `f t` maps `K` into `(f p - ε, f p + ε)`, and every regular value of `f` outside that
  interval is a regular value of every `f t`. -/
theorem exists_isWeinsteinHomotopy_mpullback_eventuallyEq_apply_sub_of_subset [T2Space M]
    (hW : IsWeinsteinStructure ω X f) {p : M} {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (⊤ : ℕ∞) M) {V : TopologicalSpace.Opens M}
    (hpV : p ∈ V) (hVe : (V : Set M) ⊆ e.source) {ε : ℝ}
    (hVf : (V : Set M) ⊆ f ⁻¹' Ioo (f p - ε) (f p + ε)) {σ : SymplecticForm E}
    (hVσ : ∀ x ∈ V,
      mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm ω.val (e x) = σ.constSmooth.val (e x))
    {A : E →L[ℝ] E} (hA : ∀ u v, σ (A u) v + σ u (A v) = σ u v)
    (hAf : ∀ Y : (x : M) → TangentSpace 𝓘(ℝ, E) x,
      VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm Y =ᶠ[𝓝 (e p)] (fun z ↦ A (z - e p)) →
        IsGradientLikeAt f Y p)
    {Q : E →L[ℝ] E →L[ℝ] ℝ} (hQ : ∀ u v, Q u v = Q v u) {c : ℝ} (hc : 0 < c)
    (hcQ : ∀ v, c * ‖v‖ ^ 2 ≤ Q v (A v)) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ V ∧
      ∃ (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
        IsWeinsteinHomotopy (fun _ ↦ ω) Xt ft ∧ Xt 0 = X ∧ ft 0 = f ∧
        (∀ t, ∀ x ∉ K, Xt t x = X x ∧ ft t x = f x) ∧
        (∀ t x, Xt t x = 0 ↔ x ∈ criticalPoints 𝓘(ℝ, E) f) ∧
        VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (Xt 1) =ᶠ[𝓝 (e p)]
          (fun z ↦ A (z - e p)) ∧
        (∀ᶠ x in 𝓝 p, ft 1 x = f p + Q (e x - e p) (e x - e p) / 2) ∧
        (∀ t, ft t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo (f p - ε) (f p + ε) →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c := by
  classical
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  have hpe : p ∈ e.source := hVe hpV
  have hε : 0 < ε := by have := hVf hpV; simp only [mem_preimage, mem_Ioo] at this; linarith
  -- The linear field `z ↦ A (z - e p)`, read on `V` through `e`, and extended by `0`.
  set Z : (z : E) → TangentSpace 𝓘(ℝ, E) z := fun z ↦ A (z - e p)
  set X' := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : V ↦ e x) Z
  obtain ⟨hX's, hX'ω⟩ := σ.contMDiff_and_isLiouvilleVectorField_mpullback_apply_sub he hVe hVσ hA
    (e p)
  set Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ if hx : x ∈ V then X' ⟨x, hx⟩ else 0
  have hY'X' (x : M) (hx : x ∈ V) : Y' x = X' ⟨x, hx⟩ := by
    simp only [Y', hx, ↓reduceDIte]
    -- The two proofs of `x ∈ V` agree by proof irrelevance.
    rfl
  have he₁ := IsManifold.maximalAtlas_subset_of_le (m := 1) (by simp) he
  -- `Y'` reads in `e` as `Z` near `e p`, so it is gradient-like for `f` at `p`.
  have hY'e : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm Y' =ᶠ[𝓝 (e p)] Z :=
    VectorField.mpullback_symm_eventuallyEq_of_forall_eq_mpullback he₁ hVe Z hY'X' hpV
  have hY'f : IsGradientLikeAt f Y' p := hAf Y' hY'e
  -- `p` is a critical point of `f`, a zero of `Y'`.
  have hpc : p ∈ criticalPoints 𝓘(ℝ, E) f := by
    refine hY'f.eq_zero_iff.1 ?_
    rw [hY'X' p hpV]
    simp only [X']
    rw [VectorField.mpullback_apply]
    simp only [Z, sub_self, map_zero]
    exact map_zero _
  -- Step 1: the field, with `f` fixed.
  obtain ⟨Y, hYW, hY0, ⟨C, hC, hCV, hCX⟩, hY1⟩ :=
    hW.exists_isWeinsteinHomotopy_field_eq_nhds
      (hW.isGeneralizedMorse.isManifoldNondegenerateCriticalPoint_or_nonempty hpc) hpV hX's hX'ω
      hY'X' hY'f
  have hW1 : IsWeinsteinStructure ω (Y 1) f := hYW.isWeinsteinStructure 1
  have hY1e : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (Y 1) =ᶠ[𝓝 (e p)] Z :=
    (VectorField.mpullback_eventuallyEq_of_tendsto (e.tendsto_symm hpe) hY1).trans hY'e
  -- Step 2: the function, with the field `Y 1` fixed.
  set f' : M → ℝ := fun x ↦ f p + Q (e x - e p) (e x - e p) / 2
  have hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) f' V := by
    have hq : ContDiff ℝ (⊤ : ℕ∞) fun z : E ↦ f p + Q (z - e p) (z - e p) / 2 := by fun_prop
    exact (hq.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he).of_le (by simp))).mono hVe
  obtain ⟨K, hK, hKV, -, F, hFW, hF0, hFK, hF1, hFim, -, hFreg⟩ :=
    hW1.exists_isWeinsteinHomotopy_function_eq_nhds hpc V.isOpen hpV hf'
      (isGradientLikeAt_add_apply_sub_apply_sub_div_two_of_mpullback_eventuallyEq he hpe hQ hY1e
        hc hcQ (f p)) (by simp [f']) hε
  -- Glue the two at the barriers of `f`.
  have hfV : f '' C ⊆ Ioo (f p - ε) (f p + ε) := image_subset_iff.2 fun x hx ↦ hVf (hCV hx)
  obtain ⟨hH, hsl, hHC, hHim, hHreg⟩ := hYW.trans_of_isRegularValue_of_notMem hFW rfl
    hF0.symm bddAbove_Ioo (fun t x hx ↦ ⟨(hCX t hx).trans (hCX 0 hx).symm, rfl⟩)
    (fun t x hx ↦ ⟨rfl, by rw [hFK t x hx, hF0]⟩) (fun _ ↦ hfV) hFim (fun c hc _ _ ↦ hc) hFreg
  refine ⟨C ∪ K, hC.union hK, union_subset hCV hKV,
    collaredConcat Y (fun _ ↦ Y 1), collaredConcat (fun _ ↦ f) F, hH,
    (collaredConcat_zero _ _).trans hY0, collaredConcat_zero _ _,
    fun t x hx ↦ hY0 ▸ hHC t x hx, fun t x ↦ ?_, ?_, ?_, hHim, hHreg⟩
  · -- Every field of the family is one of `Y`, gradient-like for `f`.
    obtain ⟨s, h, -⟩ | ⟨-, h, -⟩ := hsl t <;> rw [h]
    exacts [(hYW.isWeinsteinStructure s).isGradientLike.eq_zero_iff,
      (hYW.isWeinsteinStructure 1).isGradientLike.eq_zero_iff]
  · rw [collaredConcat_one]
    exact hY1e
  · rw [collaredConcat_one]
    exact hF1

/-- **Replacing a Weinstein structure near a nondegenerate critical point by its linear model.**
Let `(ω, X, f)` be a Weinstein structure on a Hausdorff manifold, `p` a nondegenerate critical
point of `f`, `U` an open set containing `p`, and `e` a chart of the maximal atlas at `p` in which,
near `e p`, the form `ω` reads as the constant form of a linear symplectic form `σ`. Let `A` be the
derivative at `e p` of `X` read in `e`, and `B` the second derivative of `f ∘ e.symm` at `e p`.
Then for every `ε > 0` there are a compact `K ⊆ U` and a Weinstein homotopy `(ω, X t, f t)` with
the form fixed such that

* it starts at `(X, f)` and equals it at every time outside `K`;
* near `p`, `X 1` reads in `e` as `z ↦ A (z - e p)`, and `f 1` as
  `f p + B (z - e p) (z - e p) / 2`;
* every `f t` maps `K` into `(f p - ε, f p + ε)`, and every regular value of `f` outside that
  interval is a regular value of every `f t`;
* if `p` is the only zero of `X` in `U`, then it is the only zero of every `X t` in `U`.

Moreover `σ (A u) v + σ u (A v) = σ u v`, the stable subspace of `A` has dimension the Morse
index of `f` at `p`, and `c * ‖v‖ ^ 2 ≤ B v (A v)` for some `c > 0`. -/
theorem exists_isWeinsteinHomotopy_mpullback_eventuallyEq_fderiv_apply_sub [T2Space M]
    (hW : IsWeinsteinStructure ω X f) {p : M}
    (hpf : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {U : TopologicalSpace.Opens M}
    (hp : p ∈ U) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (⊤ : ℕ∞) M) (hpe : p ∈ e.source)
    {σ : SymplecticForm E}
    (hσ : ∀ᶠ z in 𝓝 (e p), mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm ω.val z = σ.constSmooth.val z)
    {A : E →L[ℝ] E} (hA : A = fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X) (e p))
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : B = fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧
      ∃ (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
        IsWeinsteinHomotopy (fun _ ↦ ω) Xt ft ∧ Xt 0 = X ∧ ft 0 = f ∧
        (∀ t, ∀ x ∉ K, Xt t x = X x ∧ ft t x = f x) ∧
        VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (Xt 1) =ᶠ[𝓝 (e p)]
          (fun z ↦ A (z - e p)) ∧
        (∀ᶠ x in 𝓝 p, ft 1 x = f p + B (e x - e p) (e x - e p) / 2) ∧
        (∀ t, ft t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        (∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo (f p - ε) (f p + ε) →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c) ∧
        ((∀ x ∈ U, X x = 0 → x = p) → ∀ t, ∀ x ∈ U, Xt t x = 0 → x = p) ∧
        (∀ u v, σ (A u) v + σ u (A v) = σ u v) ∧
        finrank ℝ A.stableSubspace = manifoldMorseIndex 𝓘(ℝ, E) f p ∧
        ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ B v (A v) := by
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  have hfc := hW.isGeneralizedMorse.contMDiff
  have hXs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X) := hW.contMDiff_field
  have hXf := hW.isGradientLike.isGradientLikeAt p
  have hXp : X p = 0 := hXf.eq_zero_iff.2 hpf.mem_criticalPoints
  -- The field read in `e` has derivative `A` at `e p`.
  have hAd : HasFDerivAt (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X) A (e p) :=
    hA ▸ ((hXs p).mdifferentiableAt (by simp)).hasFDerivAt_mpullback_symm_of_mem_maximalAtlas
      (by simp) he hpe
  -- In `e`, `p` is a nondegenerate critical point of `f ∘ e.symm`, with second derivative `B`.
  have hp' := (isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas
    (IsManifold.maximalAtlas_subset_of_le (m := 2) (by simp) he) hpe).1 hpf
  rw [e.extend_modelWithCornersSelf] at hp'
  have hBd : HasFDerivAt (fderiv ℝ (f ∘ e.symm)) B (e p) :=
    hB ▸ hp'.contDiffAt.hasFDerivAt_fderiv le_rfl
  have hBs : ∀ u v, B u v = B v u :=
    hB ▸ hpf.isSymmSndFDerivAt_comp_symm_of_mem_maximalAtlas he hpe
  obtain ⟨c, hc, hcB⟩ := hXf.exists_pos_mul_norm_sq_le_fderiv_fderiv_of_mem_maximalAtlas hpf he
    hpe hAd
  rw [← hB] at hcB
  have hσA : ∀ u v, σ (A u) v + σ u (A v) = σ u v := fun u v ↦ hA ▸
    hW.isLiouvilleVectorField.apply_fderiv_mpullback_symm_add ((hXs p).of_le (by simp)) hXp
      he hpe hσ u v
  -- An open `V ∋ p` in `U ∩ e.source`, where `ω` reads as `σ` and `f` takes values near `f p`.
  obtain ⟨S, hSσ, hSo, hpS⟩ := mem_nhds_iff.1 hσ
  set V : TopologicalSpace.Opens M :=
    ⟨U ∩ (e.source ∩ e ⁻¹' S) ∩ f ⁻¹' Ioo (f p - ε) (f p + ε),
      (U.isOpen.inter (e.continuousOn.isOpen_inter_preimage e.open_source hSo)).inter
        (isOpen_Ioo.preimage hfc.continuous)⟩
  have hpV : p ∈ V := ⟨⟨hp, hpe, hpS⟩, by simp [hε]⟩
  have hVU : (V : Set M) ⊆ U := fun x hx ↦ hx.1.1
  obtain ⟨K, hK, hKV, Xt, ft, hH, hX0, hf0, hK', hzero, hX1, hf1, hKim, hreg⟩ :=
    hW.exists_isWeinsteinHomotopy_mpullback_eventuallyEq_apply_sub_of_subset he hpV
      (fun x hx ↦ hx.1.2.1) (fun x hx ↦ hx.2) (fun x hx ↦ hSσ hx.1.2.2) hσA
      (fun _ hY ↦ isGradientLikeAt_of_mpullback_eventuallyEq_apply_sub he hpe hBd
        hp'.fderiv_eq_zero hY hc hcB) hBs hc hcB
  refine ⟨K, hK, hKV.trans hVU, Xt, ft, hH, hX0, hf0, hK', hX1, hf1, hKim, hreg,
    fun h0 t x hx hx0 ↦ ?_, hσA,
    hXf.finrank_stableSubspace_eq_manifoldMorseIndex_of_mem_maximalAtlas hpf he hpe hAd,
    c, hc, hcB⟩
  -- The zeros of every field are the critical points of `f`, which are the zeros of `X`.
  exact h0 x hx ((hW.isGradientLike.isGradientLikeAt x).eq_zero_iff.2 ((hzero t x).1 hx0))

/-- **Moving the linear model near a critical point by one piece, field then function.** Let
`(ω, X, f)` be a Weinstein structure on a Hausdorff manifold, `U` an open set in which `p` is the
only critical point of `f`, and `e` a chart of the maximal atlas at `p` in which, near `p`, the
form `ω` reads as the constant form `ω₀` of a linear symplectic form and `f` as
`f p + R (z - e p) (z - e p) / 2`, for a symmetric bilinear form `R`. Let `A` be a linear
Liouville field of `ω₀` (`ω₀ (A u) v + ω₀ u (A v) = ω₀ u v`) with `c * ‖v‖ ^ 2 ≤ R v (A v)`, and
`Q` a symmetric bilinear form with `c' * ‖v‖ ^ 2 ≤ Q v (A v)`, for some `c, c' > 0`. Then for
every `ε > 0` there are a compact `K ⊆ U` and a Weinstein homotopy `(ω, X t, f t)` with the form
fixed such that

* it starts at `(X, f)` and equals it at every time outside `K`;
* `p` is the only zero of each `X t` in `U`, and the only critical point of `f 1` in `U`;
* near `p`, `X 1` reads in `e` as `z ↦ A (z - e p)`, and `f 1` as
  `f p + Q (z - e p) (z - e p) / 2`;
* every `f t` maps `K` into `(f p - ε, f p + ε)`, and every regular value of `f` outside that
  interval is a regular value of every `f t`. -/
theorem exists_isWeinsteinHomotopy_mpullback_eventuallyEq_apply_sub [T2Space M]
    (hW : IsWeinsteinStructure ω X f) {U : TopologicalSpace.Opens M} {p : M} (hp : p ∈ U)
    (hcrit : ∀ x ∈ U, x ∈ criticalPoints 𝓘(ℝ, E) f → x = p) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (⊤ : ℕ∞) M) (hpe : p ∈ e.source)
    {ω₀ : SymplecticForm E}
    (hω : ∀ᶠ x in 𝓝 p, mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm ω.val (e x) = ω₀.constSmooth.val (e x))
    {R : E →L[ℝ] E →L[ℝ] ℝ} (hR : ∀ u v, R u v = R v u)
    (hf : ∀ᶠ x in 𝓝 p, f x = f p + R (e x - e p) (e x - e p) / 2) {A : E →L[ℝ] E}
    (hA : ∀ u v, ω₀ (A u) v + ω₀ u (A v) = ω₀ u v) {c : ℝ} (hc : 0 < c)
    (hcR : ∀ v, c * ‖v‖ ^ 2 ≤ R v (A v)) {Q : E →L[ℝ] E →L[ℝ] ℝ} (hQ : ∀ u v, Q u v = Q v u)
    {c' : ℝ} (hc' : 0 < c') (hcQ : ∀ v, c' * ‖v‖ ^ 2 ≤ Q v (A v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧
      ∃ (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
        IsWeinsteinHomotopy (fun _ ↦ ω) Xt ft ∧ Xt 0 = X ∧ ft 0 = f ∧
        (∀ t, ∀ x ∉ K, Xt t x = X x ∧ ft t x = f x) ∧
        (∀ t, ∀ x ∈ U, Xt t x = 0 → x = p) ∧
        (∀ x ∈ U, x ∈ criticalPoints 𝓘(ℝ, E) (ft 1) → x = p) ∧
        VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (Xt 1) =ᶠ[𝓝 (e p)]
          (fun z ↦ A (z - e p)) ∧
        (∀ᶠ x in 𝓝 p, ft 1 x = f p + Q (e x - e p) (e x - e p) / 2) ∧
        (∀ t, ft t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo (f p - ε) (f p + ε) →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c := by
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  have hfc := hW.isGeneralizedMorse.contMDiff
  -- An open `V ∋ p` in `U ∩ e.source`, where `f` takes values near `f p` and has its model form.
  obtain ⟨W, hWs, hWo, hpW⟩ := mem_nhds_iff.1 (hω.and hf)
  set V : TopologicalSpace.Opens M :=
    ⟨U ∩ e.source ∩ f ⁻¹' Ioo (f p - ε) (f p + ε) ∩ W,
      ((U.isOpen.inter e.open_source).inter (isOpen_Ioo.preimage hfc.continuous)).inter hWo⟩
  have hpV : p ∈ V := ⟨⟨⟨hp, hpe⟩, by simp [hε]⟩, hpW⟩
  have hVU : (V : Set M) ⊆ U := fun x hx ↦ hx.1.1.1
  -- A field that reads as `z ↦ A (z - e p)` near `e p` is gradient-like for the model of `R`,
  -- hence for `f`.
  obtain ⟨K, hK, hKV, Xt, ft, hH, hX0, hf0, hK', hzero, hX1, hf1, hKim, hreg⟩ :=
    hW.exists_isWeinsteinHomotopy_mpullback_eventuallyEq_apply_sub_of_subset he hpV
      (fun x hx ↦ hx.1.1.2) (fun x hx ↦ hx.1.2) (fun x hx ↦ (hWs hx.2).1) hA
      (fun _ hY ↦ (isGradientLikeAt_add_apply_sub_apply_sub_div_two_of_mpullback_eventuallyEq he
        hpe hR hY hc hcR (f p)).congr_of_eventuallyEq hf) hQ hc' hcQ
  refine ⟨K, hK, hKV.trans hVU, Xt, ft, hH, hX0, hf0, hK',
    fun t x hx h0 ↦ hcrit x hx ((hzero t x).1 h0), fun x hx hx' ↦ ?_, hX1, hf1, hKim, hreg⟩
  -- A critical point of `ft 1` is a zero of `Xt 1`, so a critical point of `f`.
  exact hcrit x hx ((hzero 1 x).1 ((hH.isWeinsteinStructure 1).isGradientLike.eq_zero_iff.2 hx'))

/-- One more piece of a path of linear fields, appended to a Weinstein homotopy that ends with a
quadratic model near `p`: a step of the proof of
`exists_isWeinsteinHomotopy_mpullback_eventuallyEq_apply_sub_of_continuous`. -/
private theorem exists_isWeinsteinHomotopy_trans_mpullback_eventuallyEq_apply_sub [T2Space M]
    (hW : IsWeinsteinStructure ω X f) {U : TopologicalSpace.Opens M} {p : M} (hp : p ∈ U)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (⊤ : ℕ∞) M)
    (hpe : p ∈ e.source) {ω₀ : SymplecticForm E}
    (hω : ∀ᶠ x in 𝓝 p, mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm ω.val (e x) = ω₀.constSmooth.val (e x))
    {ε : ℝ} (hε : 0 < ε) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    {Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x} {ft : unitInterval → M → ℝ}
    (hH : IsWeinsteinHomotopy (fun _ ↦ ω) Xt ft) (hX0 : Xt 0 = X) (hf0 : ft 0 = f)
    (hKeq : ∀ t, ∀ x ∉ K, Xt t x = X x ∧ ft t x = f x)
    (hzero : ∀ t, ∀ x ∈ U, Xt t x = 0 → x = p)
    (hcrit : ∀ x ∈ U, x ∈ criticalPoints 𝓘(ℝ, E) (ft 1) → x = p)
    {R : E →L[ℝ] E →L[ℝ] ℝ} (hR : ∀ u v, R u v = R v u)
    (hf1 : ∀ᶠ x in 𝓝 p, ft 1 x = f p + R (e x - e p) (e x - e p) / 2)
    (him : ∀ t, ft t '' K ⊆ Ioo (f p - ε) (f p + ε))
    (hreg : ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo (f p - ε) (f p + ε) →
      ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c)
    {A : E →L[ℝ] E} (hA : ∀ u v, ω₀ (A u) v + ω₀ u (A v) = ω₀ u v) {c : ℝ} (hc : 0 < c)
    (hcR : ∀ v, c * ‖v‖ ^ 2 ≤ R v (A v)) {Q : E →L[ℝ] E →L[ℝ] ℝ} (hQ : ∀ u v, Q u v = Q v u)
    {c' : ℝ} (hc' : 0 < c') (hcQ : ∀ v, c' * ‖v‖ ^ 2 ≤ Q v (A v)) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧
      ∃ (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
        IsWeinsteinHomotopy (fun _ ↦ ω) Xt ft ∧ Xt 0 = X ∧ ft 0 = f ∧
        (∀ t, ∀ x ∉ K, Xt t x = X x ∧ ft t x = f x) ∧
        (∀ t, ∀ x ∈ U, Xt t x = 0 → x = p) ∧
        (∀ x ∈ U, x ∈ criticalPoints 𝓘(ℝ, E) (ft 1) → x = p) ∧
        VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (Xt 1) =ᶠ[𝓝 (e p)]
          (fun z ↦ A (z - e p)) ∧
        (∀ᶠ x in 𝓝 p, ft 1 x = f p + Q (e x - e p) (e x - e p) / 2) ∧
        (∀ t, ft t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo (f p - ε) (f p + ε) →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c := by
  have hp1 : ft 1 p = f p := by simpa using hf1.self_of_nhds
  -- The next piece, starting at the end of the given homotopy.
  obtain ⟨K', hK', hK'U, Y, F, hYF, hY0, hF0, hK'eq, hYzero, hFcrit, hY1, hF1, hFim, hFreg⟩ :=
    (hH.isWeinsteinStructure 1).exists_isWeinsteinHomotopy_mpullback_eventuallyEq_apply_sub hp
      hcrit he hpe hω hR (by rw [hp1]; exact hf1) hA hc hcR hQ hc' hcQ hε
  rw [hp1] at hF1 hFim hFreg
  -- Glue the two at the barriers of `f`.
  obtain ⟨hG, hGreg⟩ := hH.trans_of_isRegularValue hYF rfl hY0.symm hF0.symm
    hW.isGeneralizedMorse hW.isProperMap bddAbove_Ioo hreg
    fun c hc hcI ↦ hFreg c (hreg c hc hcI 1) hcI
  refine ⟨K ∪ K', hK.union hK', union_subset hKU hK'U, collaredConcat Xt Y,
    collaredConcat ft F, ?_, (collaredConcat_zero _ _).trans hX0,
    (collaredConcat_zero _ _).trans hf0, fun t x hx ↦ ?_, fun t x hx h0 ↦ ?_,
    fun x hx hx' ↦ ?_, ?_, ?_, fun t ↦ ?_, hGreg⟩
  · simpa only [collaredConcat_const] using hG
  · have hxK : x ∉ K := fun h ↦ hx (.inl h)
    have hxK' : x ∉ K' := fun h ↦ hx (.inr h)
    constructor
    · obtain ⟨s, h⟩ | ⟨s, h⟩ := exists_collaredConcat_eq Xt Y t <;> rw [h]
      · exact (hKeq s x hxK).1
      · rw [(hK'eq s x hxK').1]
        exact (hKeq 1 x hxK).1
    · obtain ⟨s, h⟩ | ⟨s, h⟩ := exists_collaredConcat_eq ft F t <;> rw [h]
      · exact (hKeq s x hxK).2
      · rw [(hK'eq s x hxK').2]
        exact (hKeq 1 x hxK).2
  · obtain ⟨s, h⟩ | ⟨s, h⟩ := exists_collaredConcat_eq Xt Y t <;> rw [h] at h0
    exacts [hzero s x hx h0, hYzero s x hx h0]
  · rw [collaredConcat_one] at hx'
    exact hFcrit x hx hx'
  · rw [collaredConcat_one]
    exact hY1
  · rw [collaredConcat_one]
    exact hF1
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, h⟩ | ⟨s, h⟩ := exists_collaredConcat_eq ft F t <;> rw [h]
    · by_cases hxK : x ∈ K
      · exact him s ⟨x, hxK, rfl⟩
      · -- Off `K`, the first homotopy is `f`, and `f = ft 1 = F 0` maps `K'` near `f p`.
        have h0 := hFim 0 ⟨x, hx.resolve_left hxK, rfl⟩
        rw [hF0, (hKeq 1 x hxK).2] at h0
        rw [(hKeq s x hxK).2]
        exact h0
    · by_cases hxK' : x ∈ K'
      · exact hFim s ⟨x, hxK', rfl⟩
      · rw [(hK'eq s x hxK').2]
        exact him 1 ⟨x, hx.resolve_right hxK', rfl⟩

/-- **Moving the linear model near a critical point along a path of linear fields.** Let
`(ω, X, f)` be a Weinstein structure on a Hausdorff manifold, `U` an open set in which `p` is the
only critical point of `f`, and `e` a chart of the maximal atlas at `p` in which, near `p`, the
form `ω` reads as the constant form `ω₀` of a linear symplectic form and `f` as
`f p + Q (z - e p) (z - e p) / 2`, for a symmetric bilinear form `Q`. Let `A` be a continuous path
of linear Liouville fields of `ω₀` (`ω₀ (A t u) v + ω₀ u (A t v) = ω₀ u v`), none with a rotating
pair, with `c * ‖v‖ ^ 2 ≤ Q v (A 0 v)`, and `Q'` a symmetric bilinear form with
`c' * ‖v‖ ^ 2 ≤ Q' v (A 1 v)`, for some `c, c' > 0`. Then for every `ε > 0` there are a compact
`K ⊆ U` and a Weinstein homotopy `(ω, X t, f t)` with the form fixed such that

* it starts at `(X, f)` and equals it at every time outside `K`;
* `p` is the only zero of each `X t` in `U`, and the only critical point of `f 1` in `U`;
* near `p`, `X 1` reads in `e` as `z ↦ A 1 (z - e p)`, and `f 1` as
  `f p + Q' (z - e p) (z - e p) / 2`;
* every `f t` maps `K` into `(f p - ε, f p + ε)`, and every regular value of `f` outside that
  interval is a regular value of every `f t`. -/
theorem exists_isWeinsteinHomotopy_mpullback_eventuallyEq_apply_sub_of_continuous [T2Space M]
    (hW : IsWeinsteinStructure ω X f) {U : TopologicalSpace.Opens M} {p : M} (hp : p ∈ U)
    (hcrit : ∀ x ∈ U, x ∈ criticalPoints 𝓘(ℝ, E) f → x = p) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (⊤ : ℕ∞) M) (hpe : p ∈ e.source)
    {ω₀ : SymplecticForm E}
    (hω : ∀ᶠ x in 𝓝 p, mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm ω.val (e x) = ω₀.constSmooth.val (e x))
    {Q : E →L[ℝ] E →L[ℝ] ℝ} (hQ : ∀ u v, Q u v = Q v u)
    (hf : ∀ᶠ x in 𝓝 p, f x = f p + Q (e x - e p) (e x - e p) / 2)
    {A : unitInterval → E →L[ℝ] E} (hAc : Continuous A)
    (hA : ∀ t u v, ω₀ (A t u) v + ω₀ u (A t v) = ω₀ u v)
    (hrot : ∀ t (r : ℝ) (v w : E), A t v = -r • w → A t w = r • v → v = 0 ∧ w = 0)
    {c : ℝ} (hc : 0 < c) (hcQ : ∀ v, c * ‖v‖ ^ 2 ≤ Q v (A 0 v))
    {Q' : E →L[ℝ] E →L[ℝ] ℝ} (hQ' : ∀ u v, Q' u v = Q' v u) {c' : ℝ} (hc' : 0 < c')
    (hcQ' : ∀ v, c' * ‖v‖ ^ 2 ≤ Q' v (A 1 v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧
      ∃ (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
        IsWeinsteinHomotopy (fun _ ↦ ω) Xt ft ∧ Xt 0 = X ∧ ft 0 = f ∧
        (∀ t, ∀ x ∉ K, Xt t x = X x ∧ ft t x = f x) ∧
        (∀ t, ∀ x ∈ U, Xt t x = 0 → x = p) ∧
        (∀ x ∈ U, x ∈ criticalPoints 𝓘(ℝ, E) (ft 1) → x = p) ∧
        VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (Xt 1) =ᶠ[𝓝 (e p)]
          (fun z ↦ A 1 (z - e p)) ∧
        (∀ᶠ x in 𝓝 p, ft 1 x = f p + Q' (e x - e p) (e x - e p) / 2) ∧
        (∀ t, ft t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo (f p - ε) (f p + ε) →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c := by
  -- Times `i / N` and forms `R i`, each a Lyapunov form of `A t` for `t ∈ [i / N, (i + 1) / N]`.
  obtain ⟨N, hN, R, hR⟩ :=
    ContinuousLinearMap.exists_forall_mul_norm_sq_le_apply_of_continuous hAc hrot
  choose hRs _ cR hcR hRA using hR
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let τ : ℕ → unitInterval := fun k ↦ Set.projIcc 0 1 zero_le_one ((k : ℝ) / N)
  have hτ (k : ℕ) (hk : k ≤ N) : (τ k : ℝ) = k / N :=
    congrArg Subtype.val (Set.projIcc_of_mem _
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) hN'.le⟩)
  have hτ0 : τ 0 = 0 := Subtype.ext (by rw [hτ 0 (Nat.zero_le _)]; simp)
  have hτN : τ N = 1 := Subtype.ext (by rw [hτ N le_rfl]; simp [hN'.ne'])
  -- The function of the model after the `k`-th piece: `R k`, and `Q'` after the last one.
  let T : ℕ → E →L[ℝ] E →L[ℝ] ℝ := fun k ↦ if hk : k < N then R ⟨k, hk⟩ else Q'
  have hTN : T N = Q' := by simp [T]
  have hTs (k : ℕ) (u v : E) : T k u v = T k v u := by
    simp only [T]
    split_ifs
    exacts [hRs _ u v, hQ' u v]
  -- `T k` is a Lyapunov form of `A (τ k)`, and for `k < N` also of `A (τ (k + 1))`.
  have hTA (k : ℕ) (hk : k ≤ N) : ∃ b > 0, ∀ v, b * ‖v‖ ^ 2 ≤ T k v (A (τ k) v) := by
    simp only [T]
    split_ifs with h
    · exact ⟨cR _, hcR _, hRA _ (τ k) (hτ k hk).ge
        (by rw [hτ k hk]; gcongr; exact le_add_of_nonneg_right zero_le_one)⟩
    · rw [show k = N by omega, hτN]
      exact ⟨c', hc', hcQ'⟩
  have hTA' (k : ℕ) (hk : k < N) : ∃ b > 0, ∀ v, b * ‖v‖ ^ 2 ≤ T k v (A (τ (k + 1)) v) := by
    simp only [T, hk, ↓reduceDIte]
    refine ⟨cR _, hcR _, hRA _ _ ?_ ?_⟩ <;> rw [hτ _ hk] <;> push_cast
    · gcongr
      exact le_add_of_nonneg_right zero_le_one
    · exact le_rfl
  -- Glue the pieces one by one.
  have key (k : ℕ) (hk : k ≤ N) : ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧
      ∃ (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
        IsWeinsteinHomotopy (fun _ ↦ ω) Xt ft ∧ Xt 0 = X ∧ ft 0 = f ∧
        (∀ t, ∀ x ∉ K, Xt t x = X x ∧ ft t x = f x) ∧
        (∀ t, ∀ x ∈ U, Xt t x = 0 → x = p) ∧
        (∀ x ∈ U, x ∈ criticalPoints 𝓘(ℝ, E) (ft 1) → x = p) ∧
        VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (Xt 1) =ᶠ[𝓝 (e p)]
          (fun z ↦ A (τ k) (z - e p)) ∧
        (∀ᶠ x in 𝓝 p, ft 1 x = f p + T k (e x - e p) (e x - e p) / 2) ∧
        (∀ t, ft t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo (f p - ε) (f p + ε) →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c := by
    induction k with
    | zero =>
      -- The first piece moves the field near `p` to `A 0` and the function from `Q` to `T 0`.
      obtain ⟨b, hb, hbA⟩ := hTA 0 hk
      exact hW.exists_isWeinsteinHomotopy_mpullback_eventuallyEq_apply_sub hp hcrit he hpe hω hQ hf
        (hA _) hc (by rwa [hτ0]) (hTs 0) hb hbA hε
    | succ k ih =>
      obtain ⟨K, hK, hKU, Xt, ft, hH, hX0, hf0, hKeq, hzero, hcrit', -, hf1, him, hreg⟩ :=
        ih (by omega)
      obtain ⟨b, hb, hbA⟩ := hTA' k (by omega)
      obtain ⟨b', hb', hb'A⟩ := hTA (k + 1) hk
      exact exists_isWeinsteinHomotopy_trans_mpullback_eventuallyEq_apply_sub hW hp he hpe hω hε
        hK hKU hH hX0 hf0 hKeq hzero hcrit' (hTs k) hf1 him hreg (hA _) hb hbA (hTs _) hb' hb'A
  have := key N le_rfl
  rwa [hτN, hTN] at this

/-- **From the linear model at a critical point back to a local structure.** Let `(ω, X, f)` be a
Weinstein structure on a Hausdorff manifold, `U ⊆ M` open with `p ∈ U`, and `e` a chart of the
maximal atlas with `p ∈ e.source`. Let `X'` be a smooth Liouville field, on `U`, of the
restriction of `ω` to `U`, and `Y'` a field on `M` equal to `X'` on `U`. Let `f'` be smooth on `U`,
with `p` a nondegenerate critical point of `f'` of value `f p`, and `Y'` gradient-like for `f'`
near `p`. Let `A'` be the derivative at `e p` of `Y'` read in `e`, and let `X` read in `e` as the
linear field `z ↦ A' (z - e p)` near `e p`. Then for every `ε > 0` there are a compact `K ⊆ U`
and a Weinstein homotopy `(ω, X t, f t)` with the form fixed such that

* it starts at `(X, f)` and equals it at every time outside `K`;
* `(X 1, f 1)` equals `(Y', f')` near `p`;
* every `f t` maps `K` into `(f p - ε, f p + ε)`, and every regular value of `f` outside that
  interval is a regular value of every `f t`;
* if `p` is the only zero of `X` in `U`, then it is the only zero of every `X t` in `U`. -/
theorem exists_isWeinsteinHomotopy_eq_nhds_of_mpullback_eventuallyEq_apply_sub [T2Space M]
    (hW : IsWeinsteinStructure ω X f) {U : TopologicalSpace.Opens M} {p : M} (hp : p ∈ U)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (⊤ : ℕ∞) M)
    (hpe : p ∈ e.source) {X' : (x : U) → TangentSpace 𝓘(ℝ, E) x}
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X'))
    (hX'ω : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω).val X')
    {Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hY'X' : ∀ x (hx : x ∈ U), Y' x = X' ⟨x, hx⟩)
    {f' : M → ℝ} (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) f' U)
    (hpf' : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f' p) (hff' : f' p = f p)
    (hY'f' : IsGradientLikeAt f' Y' p) {A' : E →L[ℝ] E}
    (hA' : HasFDerivAt (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm Y') A' (e p))
    (hX : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X =ᶠ[𝓝 (e p)] fun z ↦ A' (z - e p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧
      ∃ (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
        IsWeinsteinHomotopy (fun _ ↦ ω) Xt ft ∧ Xt 0 = X ∧ ft 0 = f ∧
        (∀ t, ∀ x ∉ K, Xt t x = X x ∧ ft t x = f x) ∧
        (∀ᶠ x in 𝓝 p, Xt 1 x = Y' x ∧ ft 1 x = f' x) ∧
        (∀ t, ft t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        (∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo (f p - ε) (f p + ε) →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c) ∧
        ((∀ x ∈ U, X x = 0 → x = p) → ∀ t, ∀ x ∈ U, Xt t x = 0 → x = p) := by
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  have hfc := hW.isGeneralizedMorse.contMDiff
  -- The part `V` of `U` where `f` takes values within `ε` of `f p`, and `X'` restricted to it.
  let V : TopologicalSpace.Opens M :=
    U ⊓ ⟨f ⁻¹' Ioo (f p - ε) (f p + ε), isOpen_Ioo.preimage hfc.continuous⟩
  have hVU : V ≤ U := inf_le_left
  have hpV : p ∈ V := ⟨hp, by simp [hε]⟩
  have hVf {x : M} (hx : x ∈ V) : f x ∈ Ioo (f p - ε) (f p + ε) := hx.2
  obtain ⟨hX'₀, hX'₀ω⟩ := hX'ω.contMDiff_and_mpullback_inclusion (by simp) hVU hX'
  -- In `e`, the second derivative of `f'` at `e p` is a Lyapunov form of `A'`.
  obtain ⟨c, hc, hcB⟩ :=
    hY'f'.exists_pos_mul_norm_sq_le_fderiv_fderiv_of_mem_maximalAtlas hpf' he hpe hA'
  have hp' := (isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas
    (IsManifold.maximalAtlas_subset_of_le (m := 2) (by simp) he) hpe).1 hpf'
  rw [e.extend_modelWithCornersSelf] at hp'
  -- So `X`, linear in `e` near `p`, is gradient-like for `f'` near `p`.
  have hXf' : IsGradientLikeAt f' X p :=
    isGradientLikeAt_of_mpullback_eventuallyEq_apply_sub he hpe
      (hp'.contDiffAt.hasFDerivAt_fderiv le_rfl) hp'.fderiv_eq_zero hX hc hcB
  -- `X p = 0`, so `p` is a critical point of `f`.
  have hpc : p ∈ criticalPoints 𝓘(ℝ, E) f :=
    hW.isGradientLike.eq_zero_iff.1 (hXf'.eq_zero_iff.2 hpf'.mem_criticalPoints)
  -- Step 1: the function, with the field `X` fixed.
  obtain ⟨K, hK, hKV, -, F, hFW, hF0, hFK, hF1, hFim, hFcrit, hFreg⟩ :=
    hW.exists_isWeinsteinHomotopy_function_eq_nhds hpc V.isOpen hpV (hf'.mono hVU) hXf' hff' hε
  have hW1 : IsWeinsteinStructure ω X (F 1) := hFW.isWeinsteinStructure 1
  -- Step 2: the field, with the function `F 1` fixed.
  obtain ⟨Y, hYW, hY0, ⟨C, hC, hCV, hCX⟩, hY1⟩ :=
    hW1.exists_isWeinsteinHomotopy_field_eq_nhds (.inl (hpf'.congr_of_eventuallyEq hF1.symm))
      hpV hX'₀ hX'₀ω (fun x hx ↦ hY'X' x (hVU hx)) (hY'f'.congr_of_eventuallyEq hF1)
  -- Glue the two at the barriers of `f`.
  have hFC : F 1 '' C ⊆ Ioo (f p - ε) (f p + ε) := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxK : x ∈ K
    · exact hFim 1 ⟨x, hxK, rfl⟩
    · rw [hFK 1 x hxK]
      exact hVf (hCV hx)
  obtain ⟨hH, hsl, hHC, hHim, hHreg⟩ := hFW.trans_of_isRegularValue_of_notMem hYW hY0.symm rfl
    bddAbove_Ioo (fun t x hx ↦ ⟨rfl, by rw [hFK t x hx, hF0]⟩)
    (fun t x hx ↦ ⟨(hCX t hx).trans (congrFun hY0 x).symm, rfl⟩) hFim (fun _ ↦ hFC)
    (fun c hc ↦ hFreg c (hF0 ▸ hc)) fun c hc hcS _ ↦ hFreg c (hF0 ▸ hc) hcS 1
  refine ⟨K ∪ C, hK.union hC, union_subset (hKV.trans hVU) (hCV.trans hVU),
    collaredConcat (fun _ ↦ X) Y, collaredConcat F (fun _ ↦ F 1), hH,
    collaredConcat_zero _ _, (collaredConcat_zero _ _).trans hF0, fun t x hx ↦ hF0 ▸ hHC t x hx,
    ?_, hHim, fun c hc ↦ hHreg c (hF0.symm ▸ hc), fun h0 t x hx hx0 ↦ ?_⟩
  · rw [collaredConcat_one, collaredConcat_one]
    filter_upwards [hY1, hF1] with x hxY hxF
    exact ⟨hxY, hxF⟩
  · obtain ⟨-, h, -⟩ | ⟨s, h, -⟩ := hsl t <;> rw [h] at hx0
    · exact h0 x hx hx0
    -- A zero of `Y s` is a critical point of `F 1`: in `K` it is `p`, and off `K`, where
    -- `F 1 = f` near it, it is a zero of `X`.
    have hcrit : x ∈ criticalPoints 𝓘(ℝ, E) (F 1) :=
      (hYW.isWeinsteinStructure s).isGradientLike.eq_zero_iff.1 hx0
    by_cases hxK : x ∈ K
    · exact hFcrit 1 x hxK hcrit
    · have hFf : F 1 =ᶠ[𝓝 x] f :=
        Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hxK) fun y hy ↦ hFK 1 y hy
      exact h0 x hx (hW.isGradientLike.eq_zero_iff.2 (hFf.mem_criticalPoints_iff.1 hcrit))

/-- The case `f' = f` on `U` of `exists_isWeinsteinHomotopy_field_function_eq_nhds`: the field
alone moves, with `f` fixed. -/
private theorem exists_isWeinsteinHomotopy_field_eq_nhds_of_forall_eq [T2Space M]
    (hW : IsWeinsteinStructure ω X f) {p : M}
    (hpf : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {U : TopologicalSpace.Opens M}
    (hp : p ∈ U) (h0 : ∀ x ∈ U, X x = 0 → x = p) {X' : (x : U) → TangentSpace 𝓘(ℝ, E) x}
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X'))
    (hX'ω : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω).val X')
    {Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hY'X' : ∀ x (hx : x ∈ U), Y' x = X' ⟨x, hx⟩)
    {f' : M → ℝ} (hff : ∀ x ∈ U, f' x = f x) (hY'f' : IsGradientLikeAt f' Y' p) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧
      ∃ Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x,
        IsWeinsteinHomotopy (fun _ ↦ ω) Xt (fun _ ↦ f) ∧ Xt 0 = X ∧
        (∀ t, ∀ x ∉ K, Xt t x = X x) ∧ (∀ t, ∀ x ∈ U, Xt t x = 0 → x = p) ∧
        (∀ᶠ x in 𝓝 p, Xt 1 x = Y' x) ∧ f '' K ⊆ Ioo (f p - ε) (f p + ε) := by
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  have hfc := hW.isGeneralizedMorse.contMDiff
  -- The part `V` of `U` where `f` takes values within `ε` of `f p`, and `X'` restricted to it.
  let V : TopologicalSpace.Opens M :=
    U ⊓ ⟨f ⁻¹' Ioo (f p - ε) (f p + ε), isOpen_Ioo.preimage hfc.continuous⟩
  have hVU : V ≤ U := inf_le_left
  have hpV : p ∈ V := ⟨hp, by simp [hε]⟩
  obtain ⟨hX'₀, hX'₀ω⟩ := hX'ω.contMDiff_and_mpullback_inclusion (by simp) hVU hX'
  have hff' : f =ᶠ[𝓝 p] f' :=
    Filter.mem_of_superset (U.isOpen.mem_nhds hp) fun x hx ↦ (hff x hx).symm
  obtain ⟨Y, hYW, hY0, ⟨C, hC, hCV, hCX⟩, hY1⟩ :=
    hW.exists_isWeinsteinHomotopy_field_eq_nhds (.inl hpf) hpV hX'₀ hX'₀ω
      (fun x hx ↦ hY'X' x (hVU hx)) (hY'f'.congr_of_eventuallyEq hff')
  refine ⟨C, hC, hCV.trans hVU, Y, hYW, hY0, fun t x hx ↦ hCX t hx,
    fun t x hx hx0 ↦ h0 x hx ?_, hY1, ?_⟩
  · -- Every field of the family is gradient-like for `f`, so its zeros are those of `X`.
    exact hW.isGradientLike.eq_zero_iff.2
      ((hYW.isWeinsteinStructure t).isGradientLike.eq_zero_iff.1 hx0)
  · rintro _ ⟨x, hx, rfl⟩
    exact (hCV hx).2

/-- The normal form at a nondegenerate critical point, with the form fixed, through the linear
models: a step of the proof of `exists_isWeinsteinHomotopy_field_function_eq_nhds`. -/
private theorem exists_isWeinsteinHomotopy_eq_nhds_of_linear [T2Space M]
    (hW : IsWeinsteinStructure ω X f) {p : M}
    (hpf : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {U : TopologicalSpace.Opens M}
    (hp : p ∈ U) (h0 : ∀ x ∈ U, X x = 0 → x = p) {X' : (x : U) → TangentSpace 𝓘(ℝ, E) x}
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X'))
    (hX'ω : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω).val X')
    {Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hY'X' : ∀ x (hx : x ∈ U), Y' x = X' ⟨x, hx⟩)
    {f' : M → ℝ} (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) f' U)
    (hpf' : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f' p) (hff' : f' p = f p)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f' p = manifoldMorseIndex 𝓘(ℝ, E) f p)
    (hY'f' : IsGradientLikeAt f' Y' p) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧
      ∃ (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
        IsWeinsteinHomotopy (fun _ ↦ ω) Xt ft ∧ Xt 0 = X ∧ ft 0 = f ∧
        (∀ t, ∀ x ∉ K, Xt t x = X x ∧ ft t x = f x) ∧
        (∀ t, ∀ x ∈ U, Xt t x = 0 → x = p) ∧
        (∀ᶠ x in 𝓝 p, Xt 1 x = Y' x ∧ ft 1 x = f' x) ∧
        (∀ t, ft t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo (f p - ε) (f p + ε) →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c := by
  -- A chart `e` at `p` in which `ω` is a constant form `σ`.
  obtain ⟨e, he, σ, hpe, -, -, hσ⟩ :=
    hW.isSymplectic.exists_mem_maximalAtlas_mpullback_symm_eq_constSmooth p Filter.univ_mem
  have hσe : ∀ᶠ z in 𝓝 (e p), mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm ω.val z = σ.constSmooth.val z :=
    Filter.mem_of_superset (e.open_target.mem_nhds (e.map_source hpe)) hσ
  have hω : ∀ᶠ x in 𝓝 p,
      mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm ω.val (e x) = σ.constSmooth.val (e x) :=
    Filter.mem_of_superset (e.open_source.mem_nhds hpe) fun x hx ↦ hσ _ (e.map_source hx)
  -- Step 1: from `(X, f)` to its linear model `(A, B)` near `p`.
  obtain ⟨K₁, hK₁, hK₁U, X₁, f₁, hH₁, hX₁0, hf₁0, hK₁eq, -, hf₁e, him₁, hreg₁, hzero₁, hσA, hkA,
    c, hc, hcB⟩ :=
    hW.exists_isWeinsteinHomotopy_mpullback_eventuallyEq_fderiv_apply_sub hpf hp he hpe hσe rfl rfl
      hε
  have hBs := hpf.isSymmSndFDerivAt_comp_symm_of_mem_maximalAtlas he hpe
  -- A path `γ` of hyperbolic linear Liouville fields of `σ` from `A` to the linearization `A'`
  -- of `Y'`.
  have hY' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% Y') p :=
    Manifold.contMDiffAt_tangentBundle_of_forall_eq hY'X' hp ((hX' _).of_le (by simp))
  have hA' : HasFDerivAt (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm Y')
      (fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm Y') (e p)) (e p) :=
    (hY'.mdifferentiableAt one_ne_zero).hasFDerivAt_mpullback_symm_of_mem_maximalAtlas (by simp)
      he hpe
  have hmem' := hY'f'.coe_mem_hyperbolicLiouvilleEnds hY'
    (hX'ω.mlieDerivForm_apply_eq_of_forall_eq hY'X' hp ((hX' _).of_le (by simp))
      ((SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero _).1 hW.isSymplectic.isClosed p))
    hpf' he hpe hσe hA'
  have hB's := hpf'.isSymmSndFDerivAt_comp_symm_of_mem_maximalAtlas he hpe
  obtain ⟨c', hc', hcB'⟩ :=
    hY'f'.exists_pos_mul_norm_sq_le_fderiv_fderiv_of_mem_maximalAtlas hpf' he hpe hA'
  obtain ⟨γ, hγ⟩ := SymplecticForm.joinedIn_hyperbolicLiouvilleEnds
    (SymplecticForm.coe_mem_hyperbolicLiouvilleEnds_of_le_apply hσA hBs hc hcB hkA)
    (hk ▸ hmem')
  have hγ' (t : unitInterval) := SymplecticForm.coe_mem_hyperbolicLiouvilleEnds_iff.1 (hγ t)
  -- Step 2: along `γ`, to the linear model `(A', B')`.
  have hW₁ := hH₁.isWeinsteinStructure 1
  have hp₁ : f₁ 1 p = f p := by simpa using hf₁e.self_of_nhds
  obtain ⟨K₂, hK₂, hK₂U, X₂, f₂, hH₂, hX₂0, hf₂0, hK₂eq, hzero₂, -, hX₂e, hf₂e, him₂, hreg₂⟩ :=
    hW₁.exists_isWeinsteinHomotopy_mpullback_eventuallyEq_apply_sub_of_continuous hp
      (fun x hx hx' ↦ hzero₁ h0 1 x hx (hW₁.isGradientLike.eq_zero_iff.2 hx')) he hpe hω hBs
      (by rw [hp₁]; exact hf₁e) γ.continuous (fun t ↦ (hγ' t).1) (fun t ↦ (hγ' t).2.1) hc
      (by rw [γ.source]; exact hcB) hB's hc' (by rw [γ.target]; exact hcB') hε
  rw [hp₁] at hf₂e him₂ hreg₂
  rw [γ.target] at hX₂e
  -- Step 3: from `(A', B')` to `(Y', f')`.
  have hW₂ := hH₂.isWeinsteinStructure 1
  have hp₂ : f₂ 1 p = f p := by simpa using hf₂e.self_of_nhds
  obtain ⟨K₃, hK₃, hK₃U, X₃, f₃, hH₃, hX₃0, hf₃0, hK₃eq, hX₃1, him₃, hreg₃, hzero₃⟩ :=
    hW₂.exists_isWeinsteinHomotopy_eq_nhds_of_mpullback_eventuallyEq_apply_sub hp he
      hpe hX' hX'ω hY'X' hf' hpf' (hff'.trans hp₂.symm) hY'f' hA' hX₂e hε
  rw [hp₂] at him₃ hreg₃
  -- Glue the three at the barriers of `f`.
  obtain ⟨hH₁₂, hsl₁₂, hK₁₂, him₁₂, hreg₁₂⟩ := hH₁.trans_of_isRegularValue_of_notMem hH₂
    hX₂0.symm hf₂0.symm bddAbove_Ioo (by rwa [hX₁0, hf₁0]) (by rwa [hX₂0, hf₂0]) him₁ him₂
    (by rwa [hf₁0]) fun c hc hcS ↦ hreg₂ c (hreg₁ c (by rwa [hf₁0] at hc) hcS 1) hcS
  obtain ⟨hH, hsl, hKeq, him, hreg⟩ := hH₁₂.trans_of_isRegularValue_of_notMem hH₃
    (by rw [collaredConcat_one, hX₃0]) (by rw [collaredConcat_one, hf₃0]) bddAbove_Ioo
    (by rwa [collaredConcat_zero, collaredConcat_zero])
    (by rwa [hX₃0, hf₃0]) him₁₂ him₃ (by rwa [collaredConcat_zero]) fun c hc hcS ↦ hreg₃ c
      (by simpa only [collaredConcat_one] using
        hreg₁₂ c (by rwa [collaredConcat_zero] at hc) hcS 1) hcS
  refine ⟨K₁ ∪ K₂ ∪ K₃, (hK₁.union hK₂).union hK₃, union_subset (union_subset hK₁U hK₂U) hK₃U,
    collaredConcat (collaredConcat X₁ X₂) X₃, collaredConcat (collaredConcat f₁ f₂) f₃, hH,
    by rw [collaredConcat_zero, collaredConcat_zero, hX₁0],
    by rw [collaredConcat_zero, collaredConcat_zero, hf₁0], fun t x hx ↦ ?_,
    fun t x hx hx0 ↦ ?_, ?_, him, fun c hc hcS ↦ hreg c
      (by simp only [collaredConcat_zero, hf₁0]; exact hc) hcS⟩
  · simpa only [collaredConcat_zero, hX₁0, hf₁0] using hKeq t x hx
  · obtain ⟨s, h, -⟩ | ⟨s, h, -⟩ := hsl t <;> rw [h] at hx0
    · obtain ⟨s', h', -⟩ | ⟨s', h', -⟩ := hsl₁₂ s <;> rw [h'] at hx0
      exacts [hzero₁ h0 s' x hx hx0, hzero₂ s' x hx hx0]
    · exact hzero₃ (hzero₂ 1) s x hx hx0
  · rw [collaredConcat_one, collaredConcat_one]
    exact hX₃1

/-- **The normal form of a Weinstein structure at a nondegenerate critical point, with the form
fixed.** Let `(ω, X, f)` be a Weinstein structure on a Hausdorff manifold, `p` a nondegenerate
critical point of `f`, and `U ∋ p` an open set in which `p` is the only zero of `X`. Let `X'` be
a smooth Liouville field, on `U`, of the restriction of `ω` to `U`, and `Y'` a field on `M` equal
to `X'` on `U`. Let `f'` be smooth on `U`, with `p` a nondegenerate critical point of `f'` of value
`f p` and of the same Morse index as for `f`, and `Y'` gradient-like for `f'` near `p`. Then for
every `ε > 0` there are a compact `K ⊆ U` and a Weinstein homotopy `(ω, X t, f t)` with the form
fixed such that

* it starts at `(X, f)` and equals it at every time outside `K`;
* `p` is the only zero of each `X t` in `U`;
* `(X 1, f 1)` equals `(Y', f')` near `p`;
* every `f t` maps `K` into `(f p - ε, f p + ε)`, and every regular value of `f` outside that
  interval is a regular value of every `f t`;
* if `f' = f` on `U`, then `f t = f` for every `t`. -/
theorem exists_isWeinsteinHomotopy_field_function_eq_nhds [T2Space M]
    (hW : IsWeinsteinStructure ω X f) {p : M}
    (hpf : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {U : TopologicalSpace.Opens M}
    (hp : p ∈ U) (h0 : ∀ x ∈ U, X x = 0 → x = p) {X' : (x : U) → TangentSpace 𝓘(ℝ, E) x}
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X'))
    (hX'ω : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω).val X')
    {Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hY'X' : ∀ x (hx : x ∈ U), Y' x = X' ⟨x, hx⟩)
    {f' : M → ℝ} (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) f' U)
    (hpf' : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f' p) (hff' : f' p = f p)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f' p = manifoldMorseIndex 𝓘(ℝ, E) f p)
    (hY'f' : IsGradientLikeAt f' Y' p) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧
      ∃ (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
        IsWeinsteinHomotopy (fun _ ↦ ω) Xt ft ∧ Xt 0 = X ∧ ft 0 = f ∧
        (∀ t, ∀ x ∉ K, Xt t x = X x ∧ ft t x = f x) ∧
        (∀ t, ∀ x ∈ U, Xt t x = 0 → x = p) ∧
        (∀ᶠ x in 𝓝 p, Xt 1 x = Y' x ∧ ft 1 x = f' x) ∧
        (∀ t, ft t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        (∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo (f p - ε) (f p + ε) →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c) ∧
        ((∀ x ∈ U, f' x = f x) → ∀ t, ft t = f) := by
  by_cases hff : ∀ x ∈ U, f' x = f x
  · obtain ⟨K, hK, hKU, Xt, hH, hX0, hKeq, hzero, hX1, him⟩ :=
      hW.exists_isWeinsteinHomotopy_field_eq_nhds_of_forall_eq hpf hp h0 hX' hX'ω hY'X' hff hY'f'
        hε
    refine ⟨K, hK, hKU, Xt, fun _ ↦ f, hH, hX0, rfl, fun t x hx ↦ ⟨hKeq t x hx, rfl⟩, hzero, ?_,
      fun _ ↦ him, fun c hc _ _ ↦ hc, fun _ _ ↦ rfl⟩
    filter_upwards [hX1, U.isOpen.mem_nhds hp] with x hx hxU
    exact ⟨hx, (hff x hxU).symm⟩
  · obtain ⟨K, hK, hKU, Xt, ft, h⟩ :=
      hW.exists_isWeinsteinHomotopy_eq_nhds_of_linear hpf hp h0 hX' hX'ω hY'X' hf' hpf' hff' hk
        hY'f' hε
    exact ⟨K, hK, hKU, Xt, ft, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, fun h' ↦ absurd h' hff⟩

/-- **The standard handle as the normal form at a nondegenerate critical point.** Let
`(ω, X, f)` be a Weinstein structure on a Hausdorff manifold, `p` a nondegenerate critical point
of `f` of Morse index `k`, and `U ∋ p` an open set in which `p` is the only zero of `X`. Let `e` be
a chart of the maximal atlas at `p` in which `ω` reads, near `e p`, as the constant form of `σ`,
and `L` a linear isomorphism of the model space with `ℂᵏ × ℂᵐ` carrying `σ` to the form
`Im ⟪·, ·⟫_ℂ ⊕ Im ⟪·, ·⟫_ℂ` of the standard handle. Then for `0 < a`, `0 < b` and `ε > 0` there
are a compact `K ⊆ U` and a Weinstein homotopy `(ω, X t, f t)` with the form fixed such that

* it starts at `(X, f)` and equals it at every time outside `K`;
* `p` is the only zero of each `X t` in `U`;
* near `p`, `X 1` reads in `e` as `z ↦ L⁻¹ (modelHandleField k m (L (z - e p)))`, and `f 1` is
  `f p + modelHandle k m a b (L (e x - e p))`;
* every `f t` maps `K` into `(f p - ε, f p + ε)`, and every regular value of `f` outside that
  interval is a regular value of every `f t`. -/
theorem exists_isWeinsteinHomotopy_eq_modelHandle_nhds [T2Space M]
    (hW : IsWeinsteinStructure ω X f) {p : M}
    (hpf : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {k m : ℕ}
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = k) {U : TopologicalSpace.Opens M} (hp : p ∈ U)
    (h0 : ∀ x ∈ U, X x = 0 → x = p) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (⊤ : ℕ∞) M) (hpe : p ∈ e.source)
    {σ : SymplecticForm E}
    (hσ : ∀ᶠ z in 𝓝 (e p),
      mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm ω.val z = σ.constSmooth.val z)
    (L : E ≃L[ℝ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
    (hσL : ∀ u v, σ u v =
      (imInnerSymplecticForm _).prod (imInnerSymplecticForm _) (L u) (L v))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧
      ∃ (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
        IsWeinsteinHomotopy (fun _ ↦ ω) Xt ft ∧ Xt 0 = X ∧ ft 0 = f ∧
        (∀ t, ∀ x ∉ K, Xt t x = X x ∧ ft t x = f x) ∧
        (∀ t, ∀ x ∈ U, Xt t x = 0 → x = p) ∧
        VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (Xt 1) =ᶠ[𝓝 (e p)]
          (fun z ↦ L.symm (modelHandleField k m (L (z - e p)))) ∧
        (∀ᶠ x in 𝓝 p, ft 1 x = f p + modelHandle k m a b (L (e x - e p))) ∧
        (∀ t, ft t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo (f p - ε) (f p + ε) →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c := by
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  -- The part `V` of `U` inside `e.source` where `ω` reads as the constant form of `σ`.
  obtain ⟨T, hT, hTo, hpT⟩ := eventually_nhds_iff.1 hσ
  set V : TopologicalSpace.Opens M :=
    ⟨U ∩ (e.source ∩ e ⁻¹' T), U.isOpen.inter (e.isOpen_inter_preimage hTo)⟩
  have hpV : p ∈ V := ⟨hp, hpe, hpT⟩
  have hVe : (V : Set M) ⊆ e.source := fun x hx ↦ hx.2.1
  -- The handle field and the model handle function, read in `E` through `L`.
  set A : E →L[ℝ] E :=
    L.symm.toContinuousLinearMap ∘L modelHandleField k m ∘L L.toContinuousLinearMap
  set Q : E →L[ℝ] E →L[ℝ] ℝ :=
    (modelHandleBilin k m a b).bilinearComp L.toContinuousLinearMap L.toContinuousLinearMap
  have hLA (v : E) : L (A v) = modelHandleField k m (L v) := by simp [A]
  have hA (u v : E) : σ (A u) v + σ u (A v) = σ u v := by
    rw [hσL, hσL, hσL, hLA, hLA]
    exact prod_imInnerSymplecticForm_modelHandleField_add _ _
  have hQ (u v : E) : Q u v = Q v u := by
    simp only [Q, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe]
    exact modelHandleBilin_comm a b _ _
  have hQ2 (z : E) : Q z z / 2 = modelHandle k m a b (L z) := by
    simp only [Q, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
      modelHandleBilin_apply_self]
    ring
  -- A Lyapunov constant of `A` for `Q`, moved from the model along `L`.
  have hc : 0 < min (2 * a) b / (‖L.symm.toContinuousLinearMap‖ + 1) ^ 2 :=
    div_pos (lt_min (by linarith) hb) (by positivity)
  have hcQ (v : E) :
      min (2 * a) b / (‖L.symm.toContinuousLinearMap‖ + 1) ^ 2 * ‖v‖ ^ 2 ≤ Q v (A v) := by
    refine le_of_le_of_eq (L.mul_norm_sq_le_comp
      (q := fun w ↦ fderiv ℝ (modelHandle k m a b) w (modelHandleField k m w))
      (le_min (by linarith) hb.le) (min_mul_norm_sq_le_fderiv_modelHandle_modelHandleField ha hb)
      v) ?_
    simp only [Q, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe, hLA,
      modelHandleBilin_apply]
  -- The field reading as `z ↦ A (z - e p)` on `V`, and its extension by `0`.
  set Z : (z : E) → TangentSpace 𝓘(ℝ, E) z := fun z ↦ A (z - e p)
  set X' := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : V ↦ e x) Z
  obtain ⟨hX's, hX'ω⟩ := σ.contMDiff_and_isLiouvilleVectorField_mpullback_apply_sub he hVe
    (fun x hx ↦ hT _ hx.2.2) hA (e p)
  classical
  set Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ if hx : x ∈ V then X' ⟨x, hx⟩ else 0
  have hY'X' (x : M) (hx : x ∈ V) : Y' x = X' ⟨x, hx⟩ := by
    simp only [Y', hx, ↓reduceDIte]
    -- The two proofs of `x ∈ V` agree by proof irrelevance.
    rfl
  have he₁ := IsManifold.maximalAtlas_subset_of_le (m := 1) (by simp) he
  have hY'e : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm Y' =ᶠ[𝓝 (e p)] Z :=
    VectorField.mpullback_symm_eventuallyEq_of_forall_eq_mpullback he₁ hVe Z hY'X' hpV
  -- The model function `f p + modelHandle k m a b (L (e x - e p))`, as `g ∘ ψ`.
  set ψ : M → EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) := fun x ↦ L (e x - e p)
  set g : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ :=
    fun z ↦ f p + modelHandle k m a b z
  have hψp : ψ p = 0 := by simp [ψ]
  have hY'f : IsGradientLikeAt (g ∘ ψ) Y' p := by
    have h := isGradientLikeAt_add_apply_sub_apply_sub_div_two_of_mpullback_eventuallyEq he hpe
      hQ hY'e hc hcQ (f p)
    simp only [hQ2] at h
    exact h
  have hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (g ∘ ψ) V := by
    have hq : ContDiff ℝ (⊤ : ℕ∞) fun z : E ↦ f p + modelHandle k m a b (L (z - e p)) := by
      fun_prop
    exact (hq.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he).of_le (by simp))).mono hVe
  -- `ψ` is a local diffeomorphism at `p`, so `g ∘ ψ` has a nondegenerate critical point of index
  -- `k` there.
  have hτ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      (⊤ : ℕ∞) fun z : E ↦ L (z - e p) := by
    have h := ((Diffeomorph.smulAdd (⊤ : ℕ∞) (1 : ℝ) (-e p) one_ne_zero).trans
      L.toDiffeomorph).isLocalDiffeomorph
    convert h using 1
    funext z
    simp [sub_eq_add_neg]
  have hψ : IsLocalDiffeomorphAt 𝓘(ℝ, E)
      𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (⊤ : ℕ∞) ψ p :=
    (e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hpe).comp (hg := hτ (e p))
  have hmh0 : IsNondegenerateCriticalPoint (modelHandle k m a b) 0 :=
    isManifoldNondegenerateCriticalPoint_modelSpace_iff.1
      ((isMorse_modelHandle ha hb).isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
        (by rw [criticalPoints_modelHandle ha hb]; rfl))
  have hg : IsManifoldNondegenerateCriticalPoint
      𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) g (ψ p) := by
    rw [hψp, isManifoldNondegenerateCriticalPoint_modelSpace_iff,
      show g = fun z ↦ modelHandle k m a b z + f p from funext fun z ↦ add_comm _ _]
    exact (isNondegenerateCriticalPoint_add_const_iff _).2 hmh0
  have hpf' := hψ.isManifoldNondegenerateCriticalPoint_comp (by simp) hg
  have hk' : manifoldMorseIndex 𝓘(ℝ, E) (g ∘ ψ) p = manifoldMorseIndex 𝓘(ℝ, E) f p := by
    rw [(hψ.isRegularPoint (by simp)).manifoldMorseIndex_comp
        (hg.contMDiffAt) (hψ.contMDiffAt.of_le (by simp)) hg.mem_criticalPoints, hψp,
      manifoldMorseIndex_modelSpace, morseIndex_const_add, ← manifoldMorseIndex_modelSpace,
      manifoldMorseIndex_modelHandle ha hb, hk]
  have hff' : (g ∘ ψ) p = f p := by simp [g, hψp, modelHandle_def]
  obtain ⟨K, hK, hKV, Xt, ft, hH, hX0, hf0, hKeq, hzero, hX1, him, hreg, -⟩ :=
    hW.exists_isWeinsteinHomotopy_field_function_eq_nhds hpf hpV (fun x hx ↦ h0 x hx.1) hX's
      hX'ω hY'X' hf' hpf' hff' hk' hY'f hε
  refine ⟨K, hK, hKV.trans fun x hx ↦ hx.1, Xt, ft, hH, hX0, hf0, hKeq, fun t x hx hx0 ↦ ?_,
    ?_, hX1.mono fun x hx ↦ hx.2, him, hreg⟩
  · by_cases hxK : x ∈ K
    · exact hzero t x (hKV hxK) hx0
    · rw [(hKeq t x hxK).1] at hx0
      exact h0 x hx hx0
  · refine ((VectorField.mpullback_eventuallyEq_of_tendsto (e.tendsto_symm hpe)
      (hX1.mono fun x hx ↦ hx.1)).trans hY'e).trans (Eventually.of_forall fun z ↦ ?_)
    simp [Z, A]


/-- **The normal form of a Weinstein structure at a nondegenerate critical point.** Let
`(ω, X, f)` be a Weinstein structure on a Hausdorff manifold, `p` a nondegenerate critical point
of `f`, and `U ∋ p` an open set in which `p` is the only zero of `X`. Let `ω'` be a symplectic form
on `U` whose symplectic orientation at `p` is that of `ω`, `X'` a smooth Liouville field of `ω'`,
and `f'` a smooth function on `U` with a nondegenerate critical point at `p` of value `f p` and of
the same Morse index as for `f`, with `X'` gradient-like for `f'` near `p`. Then for every `ε > 0`
there are a compact `K ⊆ U` and a Weinstein homotopy `(ω t, X t, f t)` such that

* it starts at `(ω, X, f)` and equals it at every time outside `K`;
* `p` is the only zero of each `X t` in `U`;
* `(ω 1, X 1, f 1)` equals `(ω', X', f')` near `p`;
* every `f t` maps `K` into `(f p - ε, f p + ε)`, and every regular value of `f` outside that
  interval is a regular value of every `f t`.

The orientation hypothesis is needed: on `ℝ²`, `(-ω, X, f)` with `ω = dx ∧ dy`,
`X = ½ (x ∂ₓ + y ∂_y)` and `f = x² + y²` satisfies all the others at `p = 0`, but the sign of
`(ω t)ⁿ` relative to `ωⁿ` at `p` cannot change along a Weinstein homotopy. When `ω' = ω` on `U`,
`exists_isWeinsteinHomotopy_field_function_eq_nhds` keeps the form fixed. -/
theorem exists_isWeinsteinHomotopy_eq_nhds_of_isManifoldNondegenerateCriticalPoint [T2Space M]
    (hW : IsWeinsteinStructure ω X f) {p : M}
    (hpf : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {U : TopologicalSpace.Opens M}
    (hp : p ∈ U) (h0 : ∀ x ∈ U, X x = 0 → x = p) {ω' : SmoothTwoForm 𝓘(ℝ, E) U}
    (hω' : ω'.IsSymplectic)
    (hor : (hω'.isNondegenerate.symplecticFormAt ⟨p, hp⟩).orientation (k := finrank ℝ E) rfl =
      (hW.isSymplectic.isNondegenerate.symplecticFormAt p).orientation rfl)
    {X' : (x : U) → TangentSpace 𝓘(ℝ, E) x}
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X'))
    (hX'ω' : IsLiouvilleVectorField ω'.val X') {f' : U → ℝ}
    (hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) f')
    (hpf' : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f' ⟨p, hp⟩) (hff' : f' ⟨p, hp⟩ = f p)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f' ⟨p, hp⟩ = manifoldMorseIndex 𝓘(ℝ, E) f p)
    (hX'f' : IsGradientLikeAt f' X' ⟨p, hp⟩) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧
      ∃ (ωt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
        (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
        IsWeinsteinHomotopy ωt Xt ft ∧ ωt 0 = ω ∧ Xt 0 = X ∧ ft 0 = f ∧
        (∀ t, ∀ x ∉ K, (ωt t).val x = ω.val x ∧ Xt t x = X x ∧ ft t x = f x) ∧
        (∀ t, ∀ x ∈ U, Xt t x = 0 → x = p) ∧
        (∀ᶠ y : U in 𝓝 ⟨p, hp⟩, (ωt 1).val y = ω'.val y ∧ Xt 1 y = X' y ∧ ft 1 y = f' y) ∧
        (∀ t, ft t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo (f p - ε) (f p + ε) →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c := by
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  -- A change of chart `ψ` at `p`, of positive determinant, with `ψ^* ω = ω'` on `O`.
  obtain ⟨O, hO, hpO, -, ψ, hψ, hψp, hdet, hpull⟩ :=
    hW.isSymplectic.exists_mpullback_eq_of_orientation_eq (hp := hp) hω' hor
  have hψd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ p :=
    (hψ.contMDiffAt (hO.mem_nhds hpO)).mdifferentiableAt (by simp)
  have hψl : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) (⊤ : ℕ∞) ψ p :=
    isLocalDiffeomorphAt_of_injective_mfderiv hψ hO hpO BoundarylessManifold.isInteriorPoint
      (by simp) (hψd.injective_mfderiv_of_det_fderiv_ne_zero (by rw [hψp]; exact hdet.ne')) rfl
  have hω'O : ∀ᶠ y : U in 𝓝 ⟨p, hp⟩, mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) ψ ω.val y = ω'.val y := by
    filter_upwards [(hO.preimage continuous_subtypeVal).mem_nhds hpO] with y hy using hpull y hy
  -- Push `(X', f')` forward along `ψ` to a local structure `(Y₁, f₁)` for `ω` itself.
  obtain ⟨U₁, hpU₁, X₁, hX₁, hX₁ω, Y₁, hY₁, f₁, hf₁, hpf₁, hf₁p, hk₁, hY₁f₁, hψX, hψf⟩ :=
    hX'f'.exists_isLiouvilleVectorField_of_isLocalDiffeomorphAt hψl hp hω'O hX' hX'ω' hf' hpf'
  rw [hψp] at hpU₁ hpf₁ hf₁p hk₁ hY₁f₁
  set U₂ : TopologicalSpace.Opens M := U ⊓ U₁
  have hpU₂ : p ∈ U₂ := ⟨hp, hpU₁⟩
  obtain ⟨hX₂, hX₂ω⟩ :=
    hX₁ω.contMDiff_and_mpullback_inclusion (by simp) (inf_le_right : U₂ ≤ U₁) hX₁
  -- First, with the form fixed, from `(X, f)` to `(Y₁, f₁)` near `p`.
  obtain ⟨K₁, hK₁, hK₁U₂, Xt, ft, hH, hX0, hf0, hK₁eq, hzero, hend, him, hreg, -⟩ :=
    hW.exists_isWeinsteinHomotopy_field_function_eq_nhds hpf hpU₂ (fun x hx ↦ h0 x hx.1) hX₂
      hX₂ω (fun x hx ↦ hY₁ x hx.2) (hf₁.mono fun _ hx ↦ hx.2) hpf₁ (hf₁p.trans hff')
      (hk₁.trans hk) hY₁f₁ hε
  have hp1 : ft 1 p = f p := hend.self_of_nhds.2.trans (hf₁p.trans hff')
  have hzero1 : ∀ x ∈ U, Xt 1 x = 0 → x = p := fun x hx hx0 ↦ by
    by_cases hxK : x ∈ K₁
    · exact hzero 1 x (hK₁U₂ hxK) hx0
    · rw [(hK₁eq 1 x hxK).1] at hx0
      exact h0 x hx hx0
  -- Then along `ψ`, from `(ω, Xt 1, ft 1)` to `(ω', X', f')` near `p`.
  have hψt : Tendsto (fun y : U ↦ ψ y) (𝓝 ⟨p, hp⟩) (𝓝 p) := by
    have h := (hψ.continuousOn.continuousAt (hO.mem_nhds hpO)).tendsto
    rw [hψp] at h
    exact h.comp continuous_subtypeVal.continuousAt
  have hend' := hψt.eventually hend
  obtain ⟨K₂, hK₂, hK₂U, ωt, Yt, Ft, hH₂, hω₂0, hY0, hF0, hK₂eq, hend₂, hreg₂, him₂, hzero₂⟩ :=
    (hH.isWeinsteinStructure 1).exists_isWeinsteinHomotopy_eq_nhds_of_mpullback hp hO hpO hψ hψp
      hdet hω'O (by filter_upwards [hψX, hend'] with y h1 h2 using h1.trans h2.1.symm)
      (by filter_upwards [hψf, hend'] with y h1 h2 using h2.2.trans h1) hε
  rw [hp1] at him₂
  -- Glue the two at the barriers of `f`.
  obtain ⟨hG, hGreg⟩ := hH.trans_of_isRegularValue hH₂ hω₂0.symm hY0.symm hF0.symm
    hW.isGeneralizedMorse hW.isProperMap bddAbove_Ioo hreg
    fun c hc hcI ↦ hreg₂ c (hreg c hc hcI 1)
  refine ⟨K₁ ∪ K₂, hK₁.union hK₂, union_subset (hK₁U₂.trans fun _ hx ↦ hx.1) hK₂U,
    collaredConcat (fun _ ↦ ω) ωt, collaredConcat Xt Yt, collaredConcat ft Ft, hG,
    collaredConcat_zero _ _, (collaredConcat_zero _ _).trans hX0,
    (collaredConcat_zero _ _).trans hf0, fun t x hx ↦ ?_, fun t x hx hx0 ↦ ?_, ?_, fun t ↦ ?_,
    hGreg⟩
  · have hxK₁ : x ∉ K₁ := fun h ↦ hx (.inl h)
    have hxK₂ : x ∉ K₂ := fun h ↦ hx (.inr h)
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨_, h⟩ | ⟨s, h⟩ := exists_collaredConcat_eq (fun _ ↦ ω) ωt t <;> rw [h]
      exact (hK₂eq s x hxK₂).1
    · obtain ⟨s, h⟩ | ⟨s, h⟩ := exists_collaredConcat_eq Xt Yt t <;> rw [h]
      · exact (hK₁eq s x hxK₁).1
      · rw [(hK₂eq s x hxK₂).2.1]
        exact (hK₁eq 1 x hxK₁).1
    · obtain ⟨s, h⟩ | ⟨s, h⟩ := exists_collaredConcat_eq ft Ft t <;> rw [h]
      · exact (hK₁eq s x hxK₁).2
      · rw [(hK₂eq s x hxK₂).2.2]
        exact (hK₁eq 1 x hxK₁).2
  · obtain ⟨s, h⟩ | ⟨s, h⟩ := exists_collaredConcat_eq Xt Yt t <;> rw [h] at hx0
    · by_cases hxK : x ∈ K₁
      · exact hzero s x (hK₁U₂ hxK) hx0
      · rw [(hK₁eq s x hxK).1] at hx0
        exact h0 x hx hx0
    · exact hzero₂ hzero1 s x hx hx0
  · simp only [collaredConcat_one]
    exact hend₂
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, h⟩ | ⟨s, h⟩ := exists_collaredConcat_eq ft Ft t <;> rw [h]
    · by_cases hxK : x ∈ K₁
      · exact him s ⟨x, hxK, rfl⟩
      · -- Off `K₁`, the first homotopy is `f`, and `f = ft 1 = Ft 0` maps `K₂` near `f p`.
        have h0 := him₂ 0 ⟨x, hx.resolve_left hxK, rfl⟩
        rw [hF0, (hK₁eq 1 x hxK).2] at h0
        rw [(hK₁eq s x hxK).2]
        exact h0
    · by_cases hxK₂ : x ∈ K₂
      · exact him₂ s ⟨x, hxK₂, rfl⟩
      · rw [(hK₂eq s x hxK₂).2.2]
        exact him 1 ⟨x, hx.resolve_right hxK₂, rfl⟩

end IsWeinsteinStructure

end SymplecticGeometry

end
