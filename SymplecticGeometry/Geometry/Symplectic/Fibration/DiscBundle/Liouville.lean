/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.DiscBundle.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.Flat
import SymplecticGeometry.Geometry.Symplectic.Manifold.Opens

/-!
# The Liouville field of the model primitive

Let `S` be the bundle of unitary frames of the complex line bundle `PowerBundle Q k` of weight
`k ≠ 0`, with its connection form `A_S`, and let `λ₀ = (r² / 2 - c) A_S`, for `c = (2 π k)⁻¹`,
be the model primitive `PowerBundle.spherePrimitive k hα` on `S × ℝ` of
`Geometry/Symplectic/Fibration/DiscBundle/Basic.lean`. This file gives the vector field `X₀` on
`S × ℝ` that contracts with `d λ₀` to `λ₀` off the zero section `r = 0`, and identifies it with
the field that Tau Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.interiorEquiv` assigns to `λ₀`
wherever `d λ₀` is nondegenerate.

## Main definitions

* `SymplecticGeometry.PowerBundle.sphereLiouvilleField IB k`: the vector field
  `X₀ = ((r² / 2 - c) / r) ∂_r` on `S × ℝ`, the Liouville field of `λ₀` where `r ≠ 0`.

## Main results

* `SymplecticGeometry.PowerBundle.ne_zero_of_nondegenerate_bilinFormAt_mextDerivₗ_spherePrimitive`:
  `d λ₀` is degenerate on the zero section, where it pairs `∂_r` with everything to `0`.
* `SymplecticGeometry.PowerBundle.interior_sphereLiouvilleField_mextDerivₗ_spherePrimitive`:
  under the hypotheses of `mextDerivₗ_spherePrimitive`, `ι_{X₀} d λ₀ = λ₀` where `r ≠ 0`, and
  `mfderiv_pi_mul_sq_snd_sphereLiouvilleField`: in the area coordinate `t = π r²`,
  `dt(X₀) = t - 1/k` there.
* `SymplecticGeometry.PowerBundle.interiorEquiv_symm_mpullback_subtypeVal_spherePrimitive`: on an
  open set where `d λ₀` is nondegenerate, so that `r ≠ 0` there, `X₀` is the field that Tau Ceti's
  `TauCeti.SmoothTwoForm.IsNondegenerate.interiorEquiv` gives `λ₀`;
  `isNondegenerate_mpullback_subtypeVal_mextDerivₗ_spherePrimitive` gives the nondegeneracy where
  moreover `π k r² ≠ 1`, for a nondegenerate `τ`.

## Implementation notes

The field `X₀ = f(r) ∂_r`, `f(r) = (r² / 2 - c) / r`, has no component along `S`, so paired with
`w` in `d λ₀` it leaves only `r f(r) A_S(w₁)`, which is `λ₀(w)` for `r ≠ 0`; and
`dt(X₀) = 2 π r f(r) = t - 1/k`. The flat map of a nondegenerate form is injective, so the
field of `interiorEquiv` is `X₀` wherever `X₀` contracts to `λ₀`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A.
-/

public section

noncomputable section

open Bundle Manifold TauCeti TauCeti.Lie OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (projContMDiffMap)
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact' LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

open Real

namespace SymplecticGeometry

namespace PowerBundle

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EB] [IB.Boundaryless]
  {Q : B → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] {k : ℤ} [∀ b, Nonempty (Q b)]
  {α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) ℝ 1}

variable (IB k) in
/-- The **Liouville field of the model primitive**: the vector field
`X₀ = ((r² / 2 - c) / r) ∂_r` on `S × ℝ`, for `c = (2 π k)⁻¹`, where `S` is the bundle of
unitary frames of `PowerBundle Q k` and `r` the coordinate of `ℝ`. Where `r ≠ 0` it contracts
with `d λ₀` to the model primitive `λ₀`
(`interior_sphereLiouvilleField_mextDerivₗ_spherePrimitive`); on `S × {0}` it is `0`. -/
def sphereLiouvilleField
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) :
    TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p :=
  ((0, (p.2 ^ 2 / 2 - (2 * π * k)⁻¹) / p.2) : TangentSpace (IB.prod (𝓡 1)) p.1 × ℝ)

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [IB.Boundaryless]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] [∀ b, Nonempty (Q b)] in
theorem sphereLiouvilleField_def
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) :
    sphereLiouvilleField IB k p =
      ((0, (p.2 ^ 2 / 2 - (2 * π * k)⁻¹) / p.2) : TangentSpace (IB.prod (𝓡 1)) p.1 × ℝ) :=
  (rfl)

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [IB.Boundaryless]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] [∀ b, Nonempty (Q b)] in
/-- The Liouville field of the model primitive has no component along `S`. -/
@[simp]
theorem sphereLiouvilleField_fst
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) :
    (sphereLiouvilleField IB k p).1 = 0 :=
  (rfl)

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [IB.Boundaryless]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] [∀ b, Nonempty (Q b)] in
/-- The component along `ℝ` of the Liouville field of the model primitive at `(φ, r)` is
`(r² / 2 - c) / r`, for `c = (2 π k)⁻¹`. -/
@[simp]
theorem sphereLiouvilleField_snd
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) :
    (sphereLiouvilleField IB k p).2 = (p.2 ^ 2 / 2 - (2 * π * k)⁻¹) / p.2 :=
  (rfl)

omit [∀ b, Nonempty (Q b)] in
/-- **The Liouville field of the model primitive, pointwise.** Under the hypotheses of
`mextDerivₗ_spherePrimitive`, at a point `(φ, r)` of `S × ℝ` with `r ≠ 0`, the two-form `d λ₀`
pairs the field `X₀ = sphereLiouvilleField IB k` with a tangent vector `w` to `λ₀(w)`. -/
theorem eval₂_mextDerivₗ_spherePrimitive_sphereLiouvilleField (hk : k ≠ 0)
    (hα : IsCircleConnectionForm α) {τ : SmoothForm IB B ℝ 2}
    (hcurv : (k : ℝ) • hα.curvature = -(2 * π * k) • τ)
    {p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ}
    (hp : p.2 ≠ 0) (w : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p) :
    (mextDerivₗ _ 1 (spherePrimitive k hα)).eval₂ p (sphereLiouvilleField IB k p) w =
      (spherePrimitive k hα).val p ![w] := by
  -- `X₀` has no component along `S`, so only the term `r X₀(r) A_S(w₁)` of `d λ₀` remains.
  have hA : (sphereConnectionForm hα k).val p.1 ![(sphereLiouvilleField IB k p).1] = 0 :=
    ContinuousAlternatingMap.map_coord_zero _ 0
      ((Matrix.cons_val_zero _ _).trans (sphereLiouvilleField_fst p))
  have hdp : mfderiv (IB.prod (𝓡 1)) IB
      (projContMDiffMap ∞ Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB (𝓡 1)) p.1
      (sphereLiouvilleField IB k p).1 = 0 :=
    (congrArg _ (sphereLiouvilleField_fst p)).trans (ContinuousLinearMap.map_zero _)
  refine (eval₂_mextDerivₗ_spherePrimitive hk hα hcurv p.1 p.2 _ w).trans ?_
  rw [hA, hdp, ← SmoothForm.bilinFormAt_apply, map_zero, LinearMap.zero_apply,
    spherePrimitive_apply, sphereLiouvilleField_snd]
  field_simp
  ring

omit [∀ b, Nonempty (Q b)] in
/-- **The Liouville field of the model primitive.** For `k ≠ 0`, a circle connection form `α` on
`Q` and a two-form `τ` on `B` with `k F_α = -(2 π k) τ`, the field
`X₀ = ((r² / 2 - c) / r) ∂_r` of `sphereLiouvilleField IB k`, for `c = (2 π k)⁻¹`, satisfies
`ι_{X₀} d λ₀ = λ₀` at every point `(φ, r)` of `S × ℝ` with `r ≠ 0`, for the model primitive
`λ₀ = spherePrimitive k hα`. -/
theorem interior_sphereLiouvilleField_mextDerivₗ_spherePrimitive (hk : k ≠ 0)
    (hα : IsCircleConnectionForm α) {τ : SmoothForm IB B ℝ 2}
    (hcurv : (k : ℝ) • hα.curvature = -(2 * π * k) • τ)
    {p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ}
    (hp : p.2 ≠ 0) :
    RoughForm.interior (sphereLiouvilleField IB k) (mextDerivₗ _ 1 (spherePrimitive k hα)).val p =
      (spherePrimitive k hα).val p := by
  rw [SmoothTwoForm.interior_apply_eq_ofSubsingleton_flat]
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply, SmoothTwoForm.flat_apply,
    eval₂_mextDerivₗ_spherePrimitive_sphereLiouvilleField hk hα hcurv hp]
  exact congrArg _ (funext <| Fin.forall_fin_one.2 (Matrix.cons_val_zero _ _))

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [IB.Boundaryless]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] [∀ b, Nonempty (Q b)] in
/-- **The Liouville field of the model primitive in the area coordinate.** In the coordinate
`t = π r²` of `S × ℝ`, the field `X₀ = sphereLiouvilleField IB k` has `dt(X₀) = t - 1/k` at every
point `(φ, r)` with `r ≠ 0`. -/
theorem mfderiv_pi_mul_sq_snd_sphereLiouvilleField
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ)
    (hp : p.2 ≠ 0) :
    mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) 𝓘(ℝ)
        (fun q : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ ↦
          π * q.2 ^ 2) p (sphereLiouvilleField IB k p) =
      π * p.2 ^ 2 - (k : ℝ)⁻¹ := by
  have h : HasMFDerivAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun q : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ ↦
        π * q.2 ^ 2) p _ :=
    (((hasDerivAt_pow 2 p.2).const_mul π).hasFDerivAt.hasMFDerivAt).comp p (hasMFDerivAt_snd p)
  refine ((DFunLike.congr_fun h.mfderiv _).trans <| (ContinuousLinearMap.comp_apply _ _ _).trans
    (ContinuousLinearMap.toSpanSingleton_apply (R₁ := ℝ) (M₁ := ℝ) _ _)).trans ?_
  -- `ContinuousLinearMap.snd` takes the component `(r² / 2 - c) / r` of `X₀` along `ℝ`.
  refine (congrArg (fun x : ℝ ↦ x • (π * (2 * p.2 ^ (2 - 1)) : ℝ))
    (sphereLiouvilleField_snd (IB := IB) p)).trans ?_
  rw [smul_eq_mul]
  field_simp
  ring

omit [∀ b, Nonempty (Q b)] in
/-- Under the hypotheses of `mextDerivₗ_spherePrimitive`, `d λ₀` is degenerate on the zero
section `r = 0`, where it pairs `∂_r` with every tangent vector to `0`: so `r ≠ 0` at every point
`(φ, r)` of `S × ℝ` at which `d λ₀` is nondegenerate. -/
theorem ne_zero_of_nondegenerate_bilinFormAt_mextDerivₗ_spherePrimitive (hk : k ≠ 0)
    (hα : IsCircleConnectionForm α) {τ : SmoothForm IB B ℝ 2}
    (hcurv : (k : ℝ) • hα.curvature = -(2 * π * k) • τ)
    {φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)} {r : ℝ}
    (h : ((mextDerivₗ _ 1 (spherePrimitive k hα)).bilinFormAt (φ, r)).Nondegenerate) : r ≠ 0 := by
  rintro rfl
  -- `show` types the pair `(0, 1)` as a tangent vector, so that `bilinFormAt_apply` rewrites.
  refine one_ne_zero (congrArg Prod.snd (h.1
    (show TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (φ, (0 : ℝ)) from (0, 1)) fun w ↦ ?_))
  rw [SmoothForm.bilinFormAt_apply, eval₂_mextDerivₗ_spherePrimitive hk hα hcurv]
  dsimp only
  rw [zero_mul, zero_add]
  refine mul_eq_zero_of_right _ ((congrArg (τ.eval₂ _ · _) ?_).trans (τ.eval₂_zero_left _ _))
  -- The first component of `(0, 1)` is the zero of the tangent space of `S` only by definition.
  exact ContinuousLinearMap.map_zero _

omit [∀ b, Nonempty (Q b)] in
/-- Under the hypotheses of `mextDerivₗ_spherePrimitive`, if `τ` is nondegenerate, then `d λ₀`
restricts to a nondegenerate form on every open set `U` of `S × ℝ` on which `r ≠ 0` and
`π k r² ≠ 1`, such as the set where `r > 0` and `π k r² < 1`. -/
theorem isNondegenerate_mpullback_subtypeVal_mextDerivₗ_spherePrimitive (hk : k ≠ 0)
    (hα : IsCircleConnectionForm α) {τ : SmoothForm IB B ℝ 2}
    (hcurv : (k : ℝ) • hα.curvature = -(2 * π * k) • τ) (hτ : SmoothTwoForm.IsNondegenerate τ)
    {U : TopologicalSpace.Opens
      (ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ)}
    (hU : ∀ p ∈ U, p.2 ≠ 0 ∧ π * k * p.2 ^ 2 ≠ 1) :
    SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (Subtype.val : U → _) contMDiff_subtypeVal
      (mextDerivₗ _ 1 (spherePrimitive k hα))) :=
  SmoothTwoForm.isNondegenerate_mpullback_subtypeVal_iff.2 fun p hp ↦
    nondegenerate_bilinFormAt_mextDerivₗ_spherePrimitive hk hα hcurv (hU p hp).1 (hU p hp).2
      (hτ.nondegenerate_bilinFormAt _)

omit [∀ b, Nonempty (Q b)] in
/-- **The Liouville field of the model primitive through the contraction equivalence.** Under the
hypotheses of `mextDerivₗ_spherePrimitive`, let `U` be an open set of `S × ℝ` on which `d λ₀`
restricts to a nondegenerate form, such as the set where `r > 0` and
`π k r² < 1` when `τ` is nondegenerate
(`isNondegenerate_mpullback_subtypeVal_mextDerivₗ_spherePrimitive`). Then the vector field that
Tau Ceti's `SmoothTwoForm.IsNondegenerate.interiorEquiv` assigns on `U` to the restriction of
`λ₀` is the field `X₀ = sphereLiouvilleField IB k`. -/
theorem interiorEquiv_symm_mpullback_subtypeVal_spherePrimitive (hk : k ≠ 0)
    (hα : IsCircleConnectionForm α) {τ : SmoothForm IB B ℝ 2}
    (hcurv : (k : ℝ) • hα.curvature = -(2 * π * k) • τ)
    {U : TopologicalSpace.Opens
      (ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ)}
    (hnd : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (Subtype.val : U → _)
      contMDiff_subtypeVal (mextDerivₗ _ 1 (spherePrimitive k hα)))) (x : U) :
    hnd.interiorEquiv.symm (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal
      (spherePrimitive k hα)) x = sphereLiouvilleField IB k x.val := by
  refine (hnd.interiorEquiv_symm_apply_eq_iff _).2 fun w ↦ ?_
  rw [SmoothForm.mpullback_apply_one, Manifold.mfderiv_subtype_val_apply]
  have hx := ne_zero_of_nondegenerate_bilinFormAt_mextDerivₗ_spherePrimitive hk hα hcurv
    (SmoothTwoForm.isNondegenerate_mpullback_subtypeVal_iff.1 hnd x x.property)
  exact (SmoothForm.eval₂_mpullback_subtypeVal _ x _ w).trans
    (eval₂_mextDerivₗ_spherePrimitive_sphereLiouvilleField hk hα hcurv hx w)

end PowerBundle

end SymplecticGeometry

end
