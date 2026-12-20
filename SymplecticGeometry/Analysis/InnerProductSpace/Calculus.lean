/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Topology.ContinuousOn.PuncturedNhds

/-!
# Calculus on a sphere about the origin of an inner product space

This file shows that a map whose derivative at a point `w` of a finite-dimensional real inner
product space is injective on the hyperplane `wᗮ` takes at the points of the sphere
`‖z‖ = ‖w‖` near `w` values other than its value at `w`
(`HasFDerivAt.eventually_nhdsNE_norm_eq_imp_ne`). So a zero of a map on a sphere
about `0` at which its derivative is injective on the tangent space is isolated among the zeros
on the sphere (`HasFDerivAt.eventually_nhdsNE_sphere_ne_zero`, stated for points of the subtype
`Metric.sphere 0 r`).

The proof applies Mathlib's `HasFDerivAt.eventually_ne` to `z ↦ (‖z‖ ^ 2, G z)`, whose
derivative `v ↦ (2 ⟪w, v⟫, G' v)` at `w` (Mathlib's `hasStrictFDerivAt_norm_sq`) is injective,
hence antilipschitz.
-/

public section

open Filter Metric Topology
open scoped RealInnerProductSpace

/-- Let `G` have derivative `G'` at a point `w` of a finite-dimensional real inner product space,
and assume that `G'` is injective on the orthogonal complement of `w`. Then `G z ≠ G w` for all
`z ≠ w` near `w` on the sphere `‖z‖ = ‖w‖`. In particular, a zero `w` of `G` on the unit sphere
at which `G'` is injective on the tangent space `wᗮ` is isolated among the zeros of `G` on the
sphere. -/
theorem HasFDerivAt.eventually_nhdsNE_norm_eq_imp_ne {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} {G' : E →L[ℝ] F} {w : E} (hG : HasFDerivAt G G' w)
    (hG' : ∀ v, ⟪w, v⟫ = 0 → G' v = 0 → v = 0) :
    ∀ᶠ z in 𝓝[≠] w, ‖z‖ = ‖w‖ → G z ≠ G w := by
  set H' : E →L[ℝ] ℝ × F := (2 • innerSL ℝ w).prod G'
  have hH : HasFDerivAt (fun z ↦ (‖z‖ ^ 2, G z)) H' w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt.prodMk hG
  have hker : LinearMap.ker H'.toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv ↦ hG' v ?_ ?_
    · have h := congrArg Prod.fst hv
      simpa [H'] using h
    · exact congrArg Prod.snd hv
  obtain ⟨K, -, hK⟩ := H'.toLinearMap.exists_antilipschitzWith hker
  filter_upwards [hH.eventually_ne (c := (‖w‖ ^ 2, G w)) ⟨K, hK⟩] with z hz hzw hGz
  exact hz (by rw [hzw, hGz])

/-- **A regular zero on a sphere is isolated.** Let `G` have derivative `G'` at a point `w` of the
sphere of radius `r` about `0` in a finite-dimensional real inner product space, with `G w = 0`,
and assume that `G'` kills no nonzero vector orthogonal to `w`. Then `G` has no zero on the
sphere near `w` other than `w`. -/
theorem HasFDerivAt.eventually_nhdsNE_sphere_ne_zero {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} {G' : E →L[ℝ] F} {r : ℝ} {w : sphere (0 : E) r} (hG : HasFDerivAt G G' w)
    (hw : G w = 0) (hG' : ∀ v, ⟪(w : E), v⟫ = 0 → G' v = 0 → v = 0) :
    ∀ᶠ z : sphere (0 : E) r in 𝓝[≠] w, G z ≠ 0 := by
  filter_upwards [(TauCeti.tendsto_subtype_val_nhdsNE w).eventually
    (hG.eventually_nhdsNE_norm_eq_imp_ne hG')] with z hz
  rw [← hw]
  exact hz (by simp [norm_eq_of_mem_sphere])

end
