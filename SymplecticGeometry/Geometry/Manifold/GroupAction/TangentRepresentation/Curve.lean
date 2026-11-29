/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Isotropy
public import SymplecticGeometry.Geometry.Lie.LeftTrivializedCurve.Deriv

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.GroupAction.TangentRepresentation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import SymplecticGeometry.Geometry.Lie.Adjoint.Differential

/-!
# The tangent representation along a curve in the stabilizer

Let a Lie group `G` act smoothly on a manifold `M`, fixing `x`, and let `g : ℝ → G` be a curve
in the stabilizer `G_x` with left-trivialized derivative `ξ` on a set `s` of times
(`SymplecticGeometry.HasLeftTrivializedDerivOn`). At a time `t` at which `ξ t` lies in the
isotropy algebra `𝔤_x`, this file differentiates the curves of operators on `T_x M` that the
tangent representation `h ↦ d(h • ·)_x` (Tau Ceti's `TauCeti.tangentRepresentation`) makes of
`g`: in matrix notation, with `ρ` the tangent representation and `A` the linearized isotropy action
`TauCeti.isotropyLinearization`, if `g⁻¹ g' = ξ` then `(ρ g)' = ρ g ∘ A_ξ` and
`(ρ g⁻¹)' = -A_ξ ∘ ρ g⁻¹`. As a consequence, a solution of `w' = -A_ξ w` on an interval is
carried along by `ρ`: `w t = ρ ((g a)⁻¹ * g t)⁻¹ (w a)`.

## Main results

* `TauCeti.hasDerivWithinAt_mfderiv_smul_of_eq_one`: along a curve `φ` in `G_x` that passes
  through `1` at `t` with velocity `η ∈ 𝔤_x`, the curve of operators `u ↦ d(φ u • ·)_x` has
  derivative `A_η` within `s` at `t`; `TauCeti.hasDerivWithinAt_mfderiv_smul_apply_of_eq_one`
  applies it to a vector `w`.
* `SymplecticGeometry.HasLeftTrivializedDerivOn.hasDerivWithinAt_mfderiv_smul`: the curve of
  operators `t ↦ d(g t • ·)_x` has derivative `d(g t • ·)_x ∘ A_{ξ t}` within `s`;
  `SymplecticGeometry.HasLeftTrivializedDerivOn.hasDerivWithinAt_mfderiv_smul_apply` applies it
  to a vector `w`.
* `SymplecticGeometry.HasLeftTrivializedDerivOn.hasDerivWithinAt_mfderiv_inv_smul_apply`: the
  curve `t ↦ d((g t)⁻¹ • ·)_x w` has derivative `-A_{ξ t} (d((g t)⁻¹ • ·)_x w)` within `s`.
* `SymplecticGeometry.HasLeftTrivializedDerivOn.eq_mfderiv_inv_smul_apply_of_hasDerivWithinAt`:
  if `w' = -A_ξ w` on `[a, b]`, then `w t = d(((g a)⁻¹ * g t)⁻¹ • ·)_x (w a)` for
  `t ∈ [a, b]`.

## Implementation notes

Near `1`, the derivative of `h • ·` at `x`, read in the tangent coordinates of the base points
`x` and `h • x`, is a smooth map `Φ` from `G` to the operators on the model space of `M`
(Mathlib's `ContMDiffAt.mfderiv`), and on `G_x` it is the tangent representation. This
construction of `Φ`, and the proofs that it is smooth at `1` and equals `d(h • ·)_x` on `G_x`,
adapt the proof of Tau Ceti's `TauCeti.continuous_tangentRepresentation`. Its derivative
at `1` in the direction `ξ ∈ 𝔤_x` is `A_ξ`: along `t ↦ exp (t ξ)`, which stays in `G_x`, this is
Tau Ceti's `TauCeti.hasDerivAt_mfderiv_mulInvariantExp_smul_smul_isotropyLinearization`; the
argument follows the proof of `TauCeti.mfderiv_tangentRepresentation_apply_one` in
`TangentRepresentation/Smooth.lean`. At a time `t₀`, the curve `k t = (g t₀)⁻¹ * g t` passes
through `1` with derivative `ξ t₀` (`HasLeftTrivializedDerivOn.hasMFDerivWithinAt_inv_mul`), and
`TauCeti.hasDerivWithinAt_mfderiv_smul_apply_of_eq_one` gives the derivative along any curve in
`G_x` through `1`. On `s` one has `ρ (g t) = ρ (g t₀) ∘ ρ (k t)` and
`ρ (g t)⁻¹ = ρ (k t)⁻¹ ∘ ρ (g t₀)⁻¹` (Mathlib's `mfderiv_comp_apply_of_eq`), so both results
follow from it, applied to `k` and to `k⁻¹`. For the last result, by the product rule
(Mathlib's `HasDerivWithinAt.clm_apply`) the curve `t ↦ ρ (g t) (w t)` has derivative
`ρ (g t) (A_{ξ t} w t - A_{ξ t} w t) = 0`, so it is constant (Mathlib's
`constant_of_has_deriv_right_zero`), and `ρ` is a representation of `G_x` (Tau Ceti's
`TauCeti.tangentRepresentation`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapters 20
  and 21.
-/

public section

noncomputable section

open MulAction Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G] [T2Space G] [BoundarylessManifold I G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {x : M}
  {g : ℝ → G} {ξ : ℝ → GroupLieAlgebra I G} {s : Set ℝ}

/-- The derivative of `h • ·` at `x`, read in the tangent coordinates at `x` and `h • x` of the
base point `1`. Near `1` it is smooth in `h`, and on the stabilizer of `x` it is `d(h • ·)_x`. -/
private def tangentCoord (x : M) (h : G) : E' →L[ℝ] E' :=
  inTangentCoordinates I' I' (fun _ : G ↦ x) (fun k : G ↦ k • x)
    (fun k : G ↦ mfderiv I' I' (fun y : M ↦ k • y) x) 1 h

omit [TopologicalSpace G] [ChartedSpace H G] [CompleteSpace E] [LieGroup I (minSmoothness ℝ 3) G]
  [T2Space G] [BoundarylessManifold I G] [CompleteSpace E'] [I'.Boundaryless] [T2Space M]
  [ContMDiffSMul I I' ∞ G M] in
private theorem tangentCoord_of_mem {h : G} (hh : h ∈ stabilizer G x) :
    tangentCoord (I' := I') (G := G) x h = mfderiv I' I' (fun y : M ↦ h • y) x :=
  Manifold.inTangentCoordinates_eq_self_of_eq _ _ _ rfl
    ((mem_stabilizer_iff.1 hh).trans (one_smul G x).symm)

omit [CompleteSpace E] [T2Space G] [BoundarylessManifold I G] [CompleteSpace E']
  [I'.Boundaryless] [T2Space M] in
private theorem mdifferentiableAt_tangentCoord :
    MDifferentiableAt I 𝓘(ℝ, E' →L[ℝ] E') (tangentCoord (I' := I') (G := G) x) 1 := by
  have hf : ContMDiffAt (I.prod I') I' ∞ (Function.uncurry fun (k : G) (y : M) ↦ k • y)
      ((1 : G), x) :=
    (ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞) (G := G) (M := M)).contMDiffAt
  exact (ContMDiffAt.mfderiv (fun (k : G) (y : M) ↦ k • y) (fun _ ↦ x) hf
    (contMDiffAt_const (n := ∞)) (by simp)).mdifferentiableAt (by simp)

/-- The derivative at `1` of `tangentCoord x` in the direction of `ξ ∈ 𝔤_x` is `A_ξ`. -/
private theorem mfderiv_tangentCoord_one
    (ξ : (InfinitesimalAction.fundamental I G I' M).isotropy x) :
    mfderiv I 𝓘(ℝ, E' →L[ℝ] E') (tangentCoord (I' := I') (G := G) x) 1
      (ξ : GroupLieAlgebra I G) = isotropyLinearization I' x ξ := by
  refine ((mdifferentiableAt_tangentCoord (I := I) (I' := I') (G := G) (x := x)).hasMFDerivAt
    |>.hasDerivAt_comp_mulInvariantExp_smul_zero (ξ : GroupLieAlgebra I G)).unique ?_
  refine (hasDerivAt_mfderiv_mulInvariantExp_smul_smul_isotropyLinearization ξ)
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  exact tangentCoord_of_mem (mulInvariantExp_smul_mem_stabilizer ξ t)

/-- Along a curve `φ` through `1` at `t` with velocity `η ∈ 𝔤_x`, the curve
`u ↦ tangentCoord x (φ u)` has derivative `A_η` within `s` at `t`. -/
private theorem hasDerivWithinAt_tangentCoord {φ : ℝ → G} {t : ℝ}
    {η : GroupLieAlgebra I G}
    (hφ : HasMFDerivWithinAt 𝓘(ℝ) I φ s t ((1 : ℝ →L[ℝ] ℝ).smulRight η)) (hφ1 : φ t = 1)
    (hη : η ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x) :
    HasDerivWithinAt (fun u ↦ tangentCoord (I' := I') x (φ u))
      (isotropyLinearization I' x ⟨η, hη⟩) s t := by
  have hΦ : HasMFDerivAt I 𝓘(ℝ, E' →L[ℝ] E') (tangentCoord (I' := I') (G := G) x) (φ t)
      (mfderiv I 𝓘(ℝ, E' →L[ℝ] E') (tangentCoord (I' := I') (G := G) x) 1) := by
    rw [hφ1]
    exact (mdifferentiableAt_tangentCoord (I := I)).hasMFDerivAt
  have h := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (hΦ.comp_hasMFDerivWithinAt t hφ)
  refine hasDerivWithinAt_iff_hasFDerivWithinAt.2 (h.congr_fderiv ?_)
  ext1
  rw [← mfderiv_tangentCoord_one ⟨η, hη⟩]
  -- The two sides differ in the tangent space, at `φ t` or at `1`, in which `η` is read; both
  -- are the model space, so the left side is `Φ' ((1 : ℝ →L[ℝ] ℝ) 1 • η)` up to unfolding.
  exact congrArg (mfderiv I 𝓘(ℝ, E' →L[ℝ] E') (tangentCoord (I' := I') (G := G) x) 1)
    (one_smul ℝ η) |>.trans (one_smul ℝ _).symm

/-- **The tangent representation along a curve in the stabilizer through `1`.** Let `φ` take
values in the stabilizer of `x` on `s`, and pass through `1` at `t` with velocity `η` in the
isotropy algebra `𝔤_x`. Then the curve of operators `u ↦ d(φ u • ·)_x` on `T_x M` has
derivative `A_η` within `s` at `t`, where `A` is the linearized isotropy action. -/
theorem _root_.TauCeti.hasDerivWithinAt_mfderiv_smul_of_eq_one {φ : ℝ → G} {t : ℝ}
    {η : GroupLieAlgebra I G}
    (hφ : HasMFDerivWithinAt 𝓘(ℝ) I φ s t ((1 : ℝ →L[ℝ] ℝ).smulRight η)) (hφ1 : φ t = 1)
    (hφx : ∀ u ∈ s, φ u ∈ stabilizer G x)
    (hη : η ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x) :
    HasDerivWithinAt (fun u ↦ (mfderiv I' I' (fun y : M ↦ φ u • y) x : E' →L[ℝ] E'))
      (isotropyLinearization I' x ⟨η, hη⟩) s t :=
  (hasDerivWithinAt_tangentCoord hφ hφ1 hη).congr
    (fun u hu ↦ (tangentCoord_of_mem (hφx u hu)).symm)
    (tangentCoord_of_mem (hφ1 ▸ one_mem _)).symm

/-- **The tangent representation along a curve in the stabilizer through `1`, applied to a
vector.** Let `φ` take values in the stabilizer of `x` on `s`, and pass through `1` at `t` with
velocity `η` in the isotropy algebra `𝔤_x`. Then for `w ∈ T_x M` the curve
`u ↦ d(φ u • ·)_x w` has derivative `A_η w` within `s` at `t`, where `A` is the linearized
isotropy action. -/
theorem _root_.TauCeti.hasDerivWithinAt_mfderiv_smul_apply_of_eq_one {φ : ℝ → G} {t : ℝ}
    {η : GroupLieAlgebra I G}
    (hφ : HasMFDerivWithinAt 𝓘(ℝ) I φ s t ((1 : ℝ →L[ℝ] ℝ).smulRight η)) (hφ1 : φ t = 1)
    (hφx : ∀ u ∈ s, φ u ∈ stabilizer G x)
    (hη : η ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x) (w : E') :
    HasDerivWithinAt (fun u ↦ (mfderiv I' I' (fun y : M ↦ φ u • y) x : E' →L[ℝ] E') w)
      (isotropyLinearization I' x ⟨η, hη⟩ w) s t :=
  (ContinuousLinearMap.apply ℝ E' w).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_mfderiv_smul_of_eq_one hφ hφ1 hφx hη)

/-- **The tangent representation along a curve in the stabilizer.** Let `g` have
left-trivialized derivative `ξ` on `s` and take values in the stabilizer of `x` on `s`, and
let `t ∈ s` with `ξ t` in the isotropy algebra `𝔤_x`. Then the curve of operators
`u ↦ d(g u • ·)_x` on `T_x M` has derivative `d(g t • ·)_x ∘ A_{ξ t}` within `s` at `t`, where
`A` is the linearized isotropy action. -/
theorem HasLeftTrivializedDerivOn.hasDerivWithinAt_mfderiv_smul
    (hg : HasLeftTrivializedDerivOn g ξ s) (hgx : ∀ t ∈ s, g t ∈ stabilizer G x)
    {t : ℝ} (ht : t ∈ s) (hξ : ξ t ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x) :
    HasDerivWithinAt (fun u ↦ (mfderiv I' I' (fun y : M ↦ g u • y) x : E' →L[ℝ] E'))
      ((mfderiv I' I' (fun y : M ↦ g t • y) x : E' →L[ℝ] E') ∘L
        (isotropyLinearization I' x ⟨ξ t, hξ⟩ : E' →L[ℝ] E')) s t := by
  have : LieGroup I 1 G := LieGroup.of_le (n := minSmoothness ℝ 3) (by norm_num)
  have hd (h : G) : MDifferentiableAt I' I' (fun y : M ↦ h • y) x :=
    (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) h x).mdifferentiableAt (by simp)
  have hk := hasDerivWithinAt_mfderiv_smul_of_eq_one (hg.hasMFDerivWithinAt_inv_mul ht)
    (inv_mul_cancel _) (fun u hu ↦ mul_mem (inv_mem (hgx t ht)) (hgx u hu)) hξ
  let T : E' →L[ℝ] E' := mfderiv I' I' (fun y : M ↦ g t • y) x
  refine (((ContinuousLinearMap.compL ℝ E' E' E') T).hasFDerivAt.comp_hasDerivWithinAt t
    hk).congr_of_mem (fun u hu ↦ ?_) ht
  -- On `s`, `g u = g t * k u` with `k u = (g t)⁻¹ * g u` fixing `x`: the chain rule.
  have hku := mul_mem (inv_mem (hgx t ht)) (hgx u hu)
  have hcomp : (fun y : M ↦ g u • y) =
      (fun y : M ↦ g t • y) ∘ fun y : M ↦ ((g t)⁻¹ * g u) • y :=
    funext fun y ↦ by simp [smul_smul]
  -- The tangent spaces at `x` and `g u • x` are both `E'`; read the derivatives as operators
  -- on `E'`, so that the chain rule at the fixed point `x` applies.
  change (mfderiv I' I' (fun y : M ↦ g u • y) x : E' →L[ℝ] E') =
    T ∘L (mfderiv I' I' (fun y : M ↦ ((g t)⁻¹ * g u) • y) x : E' →L[ℝ] E')
  rw [hcomp]
  exact mfderiv_comp_of_apply_eq_self (hd _) (hd _) hku

/-- **The tangent representation along a curve in the stabilizer, applied to a vector.** Let `g`
have left-trivialized derivative `ξ` on `s` and take values in the stabilizer of `x` on `s`, and
let `t ∈ s` with `ξ t` in the isotropy algebra `𝔤_x`. Then for `w ∈ T_x M` the curve
`u ↦ d(g u • ·)_x w` has derivative `d(g t • ·)_x (A_{ξ t} w)` within `s` at `t`, where `A` is
the linearized isotropy action. -/
theorem HasLeftTrivializedDerivOn.hasDerivWithinAt_mfderiv_smul_apply
    (hg : HasLeftTrivializedDerivOn g ξ s) (hgx : ∀ t ∈ s, g t ∈ stabilizer G x)
    {t : ℝ} (ht : t ∈ s) (hξ : ξ t ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x)
    (w : E') :
    HasDerivWithinAt (fun u ↦ (mfderiv I' I' (fun y : M ↦ g u • y) x : E' →L[ℝ] E') w)
      ((mfderiv I' I' (fun y : M ↦ g t • y) x : E' →L[ℝ] E')
        (isotropyLinearization I' x ⟨ξ t, hξ⟩ w)) s t :=
  (ContinuousLinearMap.apply ℝ E' w).hasFDerivAt.comp_hasDerivWithinAt t
    (hg.hasDerivWithinAt_mfderiv_smul hgx ht hξ)


/-- **The inverse tangent representation along a curve in the stabilizer.** Let `g` have
left-trivialized derivative `ξ` on `s` and take values in the stabilizer of `x` on `s`, and
let `t ∈ s` with `ξ t` in the isotropy algebra `𝔤_x`. Then for `w ∈ T_x M` the curve
`u ↦ d((g u)⁻¹ • ·)_x w` has derivative `-A_{ξ t} (d((g t)⁻¹ • ·)_x w)` within `s` at `t`,
where `A` is the linearized isotropy action. -/
theorem HasLeftTrivializedDerivOn.hasDerivWithinAt_mfderiv_inv_smul_apply
    (hg : HasLeftTrivializedDerivOn g ξ s) (hgx : ∀ t ∈ s, g t ∈ stabilizer G x)
    {t : ℝ} (ht : t ∈ s) (hξ : ξ t ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x)
    (w : E') :
    HasDerivWithinAt (fun u ↦ (mfderiv I' I' (fun y : M ↦ (g u)⁻¹ • y) x : E' →L[ℝ] E') w)
      (-isotropyLinearization I' x ⟨ξ t, hξ⟩
        ((mfderiv I' I' (fun y : M ↦ (g t)⁻¹ • y) x : E' →L[ℝ] E') w)) s t := by
  have : LieGroup I 1 G := LieGroup.of_le (n := minSmoothness ℝ 3) (by norm_num)
  have hd (h : G) : MDifferentiableAt I' I' (fun y : M ↦ h • y) x :=
    (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) h x).mdifferentiableAt (by simp)
  have hφ : HasMFDerivWithinAt 𝓘(ℝ) I (fun u ↦ ((g t)⁻¹ * g u)⁻¹) s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-ξ t)) :=
    ((hg.hasMFDerivWithinAt_inv_mul ht).inv_of_eq_one (inv_mul_cancel _)).congr_mfderiv
    -- The two sides differ in the tangent space, at `g t` or at `1`, in which they are read.
    (by ext; exact (smul_neg (1 : ℝ) (ξ t)).symm)
  have hk := hasDerivWithinAt_mfderiv_smul_apply_of_eq_one hφ (by simp)
    (fun u hu ↦ inv_mem (mul_mem (inv_mem (hgx t ht)) (hgx u hu))) (neg_mem hξ)
    ((mfderiv I' I' (fun y : M ↦ (g t)⁻¹ • y) x : E' →L[ℝ] E') w)
  have hA : isotropyLinearization I' x ⟨-ξ t, neg_mem hξ⟩ =
      -isotropyLinearization I' x ⟨ξ t, hξ⟩ := by
    rw [← map_neg]
    rfl
  rw [hA] at hk
  refine hk.congr_of_mem (fun u _ ↦ ?_) ht
  -- On `s`, `(g u)⁻¹ = (k u)⁻¹ * (g t)⁻¹` with `k u = (g t)⁻¹ * g u` fixing `x`: the chain rule.
  have hcomp : (fun y : M ↦ (g u)⁻¹ • y) =
      (fun y : M ↦ ((g t)⁻¹ * g u)⁻¹ • y) ∘ fun y : M ↦ (g t)⁻¹ • y :=
    funext fun y ↦ by simp [smul_smul]
  exact (congrArg (fun f : M → M ↦ (mfderiv I' I' f x : E' →L[ℝ] E') w) hcomp).trans
    (mfderiv_comp_apply_of_eq x (hd _) (hd _) (mem_stabilizer_iff.1 (inv_mem (hgx t ht))) w)

/-- **Transport of solutions of the linearized isotropy equation.** Let `g` have
left-trivialized derivative `ξ` on `[a, b]` and take values in the stabilizer of `x` there, with
`ξ t` in the isotropy algebra `𝔤_x` for `t ∈ [a, b]`, and let `w : ℝ → T_x M` satisfy
`w' = -A_ξ w` on `[a, b]`, where `A` is the linearized isotropy action. Then for `t ∈ [a, b]`,
`w t` is the image of `w a` under the differential at `x` of `((g a)⁻¹ * g t)⁻¹ • ·`. -/
theorem HasLeftTrivializedDerivOn.eq_mfderiv_inv_smul_apply_of_hasDerivWithinAt {a b : ℝ}
    (hg : HasLeftTrivializedDerivOn g ξ (Icc a b)) (hgx : ∀ t ∈ Icc a b, g t ∈ stabilizer G x)
    (hξ : ∀ t ∈ Icc a b, ξ t ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x)
    {w : ℝ → E'} (hw : ∀ t (ht : t ∈ Icc a b),
      HasDerivWithinAt w (-(isotropyLinearization I' x ⟨ξ t, hξ t ht⟩ : E' →L[ℝ] E') (w t))
        (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    w t = (mfderiv I' I' (fun y : M ↦ ((g a)⁻¹ * g t)⁻¹ • y) x : E' →L[ℝ] E') (w a) := by
  have : LieGroup I 1 G := LieGroup.of_le (n := minSmoothness ℝ 3) (by norm_num)
  have hd : ∀ h ∈ stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ h • y) x := fun h _ ↦
    (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) h x).mdifferentiableAt (by simp)
  -- The curve `u ↦ d(g u • ·)_x (w u)` has derivative `d(g u • ·)_x (A w - A w) = 0`.
  have hF (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt
      (fun u ↦ (mfderiv I' I' (fun y : M ↦ g u • y) x : E' →L[ℝ] E') (w u)) 0 (Icc a b) u := by
    refine (HasDerivWithinAt.clm_apply (F := E') (G := E')
      (hg.hasDerivWithinAt_mfderiv_smul hgx hu (hξ u hu)) (hw u hu)).congr_deriv ?_
    let P : E' →L[ℝ] E' := mfderiv I' I' (fun y : M ↦ g u • y) x
    let A : E' →L[ℝ] E' := isotropyLinearization I' x ⟨ξ u, hξ u hu⟩
    exact (congrArg (· + P (-A (w u))) (P.comp_apply A (w u))).trans
      ((P.map_add (A (w u)) (-A (w u))).symm.trans
        ((congrArg P (add_neg_cancel (A (w u)))).trans P.map_zero))
  have hc := constant_of_has_deriv_right_zero (fun u hu ↦ (hF u hu).continuousWithinAt)
    (fun u hu ↦ (hF u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu)) t ht
  -- In the tangent representation `ρ`, `ρ ((g a)⁻¹ * g t)⁻¹ = ρ (g t)⁻¹ * ρ (g a)`.
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hρ (u : ℝ) (hu : u ∈ Icc a b) : tangentRepresentation hd ⟨g u, hgx u hu⟩ (w u) =
      (mfderiv I' I' (fun y : M ↦ g u • y) x : E' →L[ℝ] E') (w u) := by
    rw [tangentRepresentation_apply, Subgroup.coe_mk]
    -- The two sides differ only in reading the operator on `T_x M` or on the model space `E'`.
    rfl
  have hkx : ((g a)⁻¹ * g t)⁻¹ ∈ stabilizer G x :=
    inv_mem (mul_mem (inv_mem (hgx a ha)) (hgx t ht))
  have hk : (⟨((g a)⁻¹ * g t)⁻¹, hkx⟩ : stabilizer G x) =
      (⟨g t, hgx t ht⟩ : stabilizer G x)⁻¹ * ⟨g a, hgx a ha⟩ := by
    ext
    simp
  have h₁ : tangentRepresentation hd ⟨g t, hgx t ht⟩⁻¹
      (tangentRepresentation hd ⟨g t, hgx t ht⟩ (w t)) = w t := by
    simpa using ContRepresentation.apply_inv_apply (π := tangentRepresentation hd)
      (g := ⟨g t, hgx t ht⟩⁻¹) (v := w t)
  have h₂ : tangentRepresentation hd ⟨((g a)⁻¹ * g t)⁻¹, hkx⟩ (w a) =
      tangentRepresentation hd ⟨g t, hgx t ht⟩⁻¹
        (tangentRepresentation hd ⟨g a, hgx a ha⟩ (w a)) :=
    (DFunLike.congr_fun (congrArg (tangentRepresentation hd) hk) (w a)).trans
      ((DFunLike.congr_fun (map_mul _ _ _) (w a)).trans (mul_apply_eq_comp _ _ _))
  rw [tangentRepresentation_apply, Subgroup.coe_mk] at h₂
  exact h₁.symm.trans ((congrArg _ ((hρ t ht).trans (hc.trans (hρ a ha).symm))).trans h₂.symm)

end SymplecticGeometry
