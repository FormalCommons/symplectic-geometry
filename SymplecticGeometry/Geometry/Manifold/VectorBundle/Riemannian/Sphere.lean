/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Sphere

/-!
# The tangent spaces of a sphere bundle

For a `C^n` Riemannian bundle `V` over a boundaryless finite-dimensional manifold, `1 ≤ n`, and a
positive `C^n` radius `r`, Tau Ceti gives the vectors `p` of length `r p.proj` the smooth
structure `TauCeti.sphereBundleChartedSpace` of the regular level `0` of
`TauCeti.sphereBundleEquation r`, the map `p ↦ ‖p.snd‖ ^ 2 - r p.proj ^ 2`.

This file shows that the image of the derivative of the inclusion of the sphere bundle in the
total space at a point `p` is the kernel of the derivative of `TauCeti.sphereBundleEquation r`
at `p` (`TauCeti.range_mfderiv_coe_sphereBundle`). Tau Ceti does not expose the charts of
`TauCeti.sphereBundleChartedSpace`, so the proof cannot read them as those of the regular level
and apply `TauCeti.range_mfderiv_coe_regularLevel`. It follows the proof of that lemma instead:
the derivative of the inclusion is injective, since the inclusion is a smooth embedding
(`TauCeti.isSmoothEmbedding_coe_sphereBundle`), its image lies in the kernel, and the two have
the same dimension (`TauCeti.IsRegularPoint.range_mfderiv_eq_ker_mfderiv`). When `r` is not
constant, the kernel can differ from that of the derivative of the squared fibre norm alone.

## Main results

* `TauCeti.range_mfderiv_coe_sphereBundle`: the tangent space of the sphere bundle at `p`, read
  in the total space, is the kernel of the derivative of `TauCeti.sphereBundleEquation r` at `p`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013),
  Proposition 5.38 (the tangent space of a level set is the kernel of the differential).
-/

public section

open Bundle Manifold Module
open scoped Manifold ContDiff

namespace TauCeti

variable {B : Type*} {V : B → Type*} {F : Type*}
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)] [TopologicalSpace B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [I.Boundaryless] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {n : ℕ∞ω} [IsManifold I n B] [ContMDiffVectorBundle n F V I]
  [IsContMDiffRiemannianBundle I n F V]

/-- For the regular-level charts `TauCeti.sphereBundleChartedSpace` of the vectors of length
`r` in a `C^n` Riemannian bundle, `1 ≤ n`, with `r` positive and `C^n`, the image of the
derivative of the inclusion in the total space at `p` is the kernel of the derivative of
`TauCeti.sphereBundleEquation r` at `p`. -/
theorem range_mfderiv_coe_sphereBundle {r : B → ℝ} (hr : ContMDiff I 𝓘(ℝ) n r)
    (hn : 1 ≤ n) (hrpos : ∀ b, 0 < r b) (p : {p : TotalSpace F V // ‖p.snd‖ = r p.proj}) :
    letI := sphereBundleChartedSpace (F := F) (V := V) hr hn hrpos
    (mfderiv 𝓘(ℝ, Fin (finrank ℝ (E × F) - 1) → ℝ) (I.prod 𝓘(ℝ, F))
        (Subtype.val : {p : TotalSpace F V // ‖p.snd‖ = r p.proj} → TotalSpace F V) p).range =
      (mfderiv (I.prod 𝓘(ℝ, F)) 𝓘(ℝ) (sphereBundleEquation (F := F) (V := V) r) p).ker := by
  let := sphereBundleChartedSpace (F := F) (V := V) hr hn hrpos
  have : IsContMDiffRiemannianBundle I 1 F V := .of_le hn
  have hreg := (isRegularValue_sphereBundleEquation (F := F) (V := V) (hr.of_le hn)
    (fun b ↦ (hrpos b).ne')).isRegularPoint
    ((sphereBundleEquation_eq_zero_iff r p.val (hrpos _).le).2 p.property)
  have hdim := hreg.finrank_ker_mfderiv_add_finrank
  refine hreg.range_mfderiv_eq_ker_mfderiv (y := 0)
    (.of_forall fun q ↦ (sphereBundleEquation_eq_zero_iff r q.val (hrpos _).le).2 q.property)
    ((isSmoothEmbedding_coe_sphereBundle (F := F) (V := V) hr hn hrpos)
      |>.isImmersion.mfderiv_injective
      (zero_lt_one.trans_le hn).ne' p) ?_
  rw [finrank_fin_fun, finrank_self] at *
  omega

end TauCeti
