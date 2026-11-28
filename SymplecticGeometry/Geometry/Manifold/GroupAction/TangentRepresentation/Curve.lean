/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Isotropy
public import SymplecticGeometry.Geometry.Lie.LeftTrivializedCurve.Deriv

import Mathlib.Analysis.Normed.Operator.NormedSpace
import SymplecticGeometry.Geometry.Manifold.GroupAction.TangentRepresentation.Smooth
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
`(ρ g⁻¹)' = -A_ξ ∘ ρ g⁻¹`.

## Main results

* `TauCeti.hasDerivWithinAt_mfderiv_smul_apply_of_eq_one`: along a curve `φ` in `G_x` that passes
  through `1` at `t` with velocity `η ∈ 𝔤_x`, the curve `u ↦ d(φ u • ·)_x w` has derivative
  `A_η w` within `s` at `t`.
* `SymplecticGeometry.HasLeftTrivializedDerivOn.hasDerivWithinAt_mfderiv_smul_apply`: the curve
  `t ↦ d(g t • ·)_x w` has derivative `d(g t • ·)_x (A_{ξ t} w)` within `s`.
* `SymplecticGeometry.HasLeftTrivializedDerivOn.hasDerivWithinAt_mfderiv_inv_smul_apply`: the
  curve `t ↦ d((g t)⁻¹ • ·)_x w` has derivative `-A_{ξ t} (d((g t)⁻¹ • ·)_x w)` within `s`.

## Implementation notes

The tangent representation read in the tangent coordinates at `1`,
`TauCeti.tangentRepresentationInCoordinates` of `TangentRepresentation/Smooth.lean`, is a map
`Φ` from `G` to the operators on the model space of `M` that is smooth at `1`, equals
`d(h • ·)_x` on `G_x`, and has derivative `A_ξ` at `1` in the direction `ξ ∈ 𝔤_x`
(`TauCeti.mfderiv_tangentRepresentationInCoordinates_one`). At a time `t₀`, the curve
`k t = (g t₀)⁻¹ * g t` passes through `1` with derivative `ξ t₀`
(`HasLeftTrivializedDerivOn.hasMFDerivWithinAt_inv_mul`), and
`TauCeti.hasDerivWithinAt_mfderiv_smul_apply_of_eq_one` gives the derivative along any curve in
`G_x` through `1`. On `s` one has `ρ (g t) = ρ (g t₀) ∘ ρ (k t)` and
`ρ (g t)⁻¹ = ρ (k t)⁻¹ ∘ ρ (g t₀)⁻¹` (Mathlib's `mfderiv_comp_apply_of_eq`), so both results
follow from it, applied to `k` and to `k⁻¹`.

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

/-- Along a curve `φ` through `1` at `t` with velocity `η ∈ 𝔤_x`, the curve
`u ↦ tangentRepresentationInCoordinates I' x 1 (φ u) w` has derivative `A_η w` within `s`
at `t`. -/
private theorem hasDerivWithinAt_tangentRepresentationInCoordinates_apply {φ : ℝ → G} {t : ℝ}
    {η : GroupLieAlgebra I G}
    (hφ : HasMFDerivWithinAt 𝓘(ℝ) I φ s t ((1 : ℝ →L[ℝ] ℝ).smulRight η)) (hφ1 : φ t = 1)
    (hη : η ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x) (w : E') :
    HasDerivWithinAt (fun u ↦ tangentRepresentationInCoordinates I' x 1 (φ u) w)
      (isotropyLinearization I' x ⟨η, hη⟩ w) s t := by
  have hΦ : HasMFDerivAt I 𝓘(ℝ, E' →L[ℝ] E')
      (tangentRepresentationInCoordinates I' x (1 : G)) (φ t)
      (mfderiv I 𝓘(ℝ, E' →L[ℝ] E') (tangentRepresentationInCoordinates I' x (1 : G)) 1) := by
    rw [hφ1]
    exact ((contMDiffAt_tangentRepresentationInCoordinates (I := I) 1).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have h := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (hΦ.comp_hasMFDerivWithinAt t hφ)
  have h' := (ContinuousLinearMap.apply ℝ (E' := E') E' w).hasFDerivAt.comp_hasFDerivWithinAt t h
  refine hasDerivWithinAt_iff_hasFDerivWithinAt.2 (h'.congr_fderiv ?_)
  ext
  rw [← mfderiv_tangentRepresentationInCoordinates_one ⟨η, hη⟩]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  -- The two sides differ in the tangent space, at `φ t` or at `1`, in which `η` is read; both
  -- are the model space, so the left side is `Φ' ((1 : ℝ →L[ℝ] ℝ) 1 • η) w` up to unfolding.
  exact congrArg (fun v : GroupLieAlgebra I G ↦
    ContinuousLinearMap.apply ℝ (E' := E') E' w
      (mfderiv I 𝓘(ℝ, E' →L[ℝ] E') (tangentRepresentationInCoordinates I' x (1 : G)) 1 v))
    (one_smul ℝ η)

/-- **The tangent representation along a curve in the stabilizer through `1`.** Let `φ` take
values in the stabilizer of `x` on `s`, and pass through `1` at `t` with velocity `η` in the
isotropy algebra `𝔤_x`. Then for `w ∈ T_x M` the curve `u ↦ d(φ u • ·)_x w` has derivative
`A_η w` within `s` at `t`, where `A` is the linearized isotropy action. -/
theorem _root_.TauCeti.hasDerivWithinAt_mfderiv_smul_apply_of_eq_one {φ : ℝ → G} {t : ℝ}
    {η : GroupLieAlgebra I G}
    (hφ : HasMFDerivWithinAt 𝓘(ℝ) I φ s t ((1 : ℝ →L[ℝ] ℝ).smulRight η)) (hφ1 : φ t = 1)
    (hφx : ∀ u ∈ s, φ u ∈ stabilizer G x)
    (hη : η ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x) (w : E') :
    HasDerivWithinAt (fun u ↦ (mfderiv I' I' (fun y : M ↦ φ u • y) x : E' →L[ℝ] E') w)
      (isotropyLinearization I' x ⟨η, hη⟩ w) s t :=
  (hasDerivWithinAt_tangentRepresentationInCoordinates_apply hφ hφ1 hη w).congr
    (fun u hu ↦ (DFunLike.congr_fun
      (tangentRepresentationInCoordinates_of_mem_stabilizer (one_mem _) (hφx u hu)) w).symm)
    (DFunLike.congr_fun (tangentRepresentationInCoordinates_of_mem_stabilizer (one_mem _)
      (hφ1 ▸ one_mem _)) w).symm

/-- **The tangent representation along a curve in the stabilizer.** Let `g` have
left-trivialized derivative `ξ` on `s` and take values in the stabilizer of `x` on `s`, and
let `t ∈ s` with `ξ t` in the isotropy algebra `𝔤_x`. Then for `w ∈ T_x M` the curve
`u ↦ d(g u • ·)_x w` has derivative `d(g t • ·)_x (A_{ξ t} w)` within `s` at `t`, where `A` is
the linearized isotropy action. -/
theorem HasLeftTrivializedDerivOn.hasDerivWithinAt_mfderiv_smul_apply
    (hg : HasLeftTrivializedDerivOn g ξ s) (hgx : ∀ t ∈ s, g t ∈ stabilizer G x)
    {t : ℝ} (ht : t ∈ s) (hξ : ξ t ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x)
    (w : E') :
    HasDerivWithinAt (fun u ↦ (mfderiv I' I' (fun y : M ↦ g u • y) x : E' →L[ℝ] E') w)
      ((mfderiv I' I' (fun y : M ↦ g t • y) x : E' →L[ℝ] E')
        (isotropyLinearization I' x ⟨ξ t, hξ⟩ w)) s t := by
  have : LieGroup I 1 G := LieGroup.of_le (n := minSmoothness ℝ 3) (by norm_num)
  have hd (h : G) : MDifferentiableAt I' I' (fun y : M ↦ h • y) x :=
    (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) h x).mdifferentiableAt (by simp)
  have hk := hasDerivWithinAt_mfderiv_smul_apply_of_eq_one (hg.hasMFDerivWithinAt_inv_mul ht)
    (inv_mul_cancel _) (fun u hu ↦ mul_mem (inv_mem (hgx t ht)) (hgx u hu)) hξ w
  let T : E' →L[ℝ] E' := mfderiv I' I' (fun y : M ↦ g t • y) x
  refine (T.hasFDerivAt.comp_hasDerivWithinAt t hk).congr_of_mem (fun u hu ↦ ?_) ht
  -- On `s`, `g u = g t * k u` with `k u = (g t)⁻¹ * g u` fixing `x`: the chain rule.
  have hku := mul_mem (inv_mem (hgx t ht)) (hgx u hu)
  have hcomp : (fun y : M ↦ g u • y) =
      (fun y : M ↦ g t • y) ∘ fun y : M ↦ ((g t)⁻¹ * g u) • y :=
    funext fun y ↦ by simp [smul_smul]
  exact (congrArg (fun f : M → M ↦ (mfderiv I' I' f x : E' →L[ℝ] E') w) hcomp).trans
    (mfderiv_comp_apply_of_eq x (hd _) (hd _) (mem_stabilizer_iff.1 hku) w)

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

end SymplecticGeometry
