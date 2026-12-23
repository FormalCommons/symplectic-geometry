/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

/-!
# Homogeneous coordinates on the projective line

Mathlib identifies the projective line `OnePoint K` with `ℙ K (Fin 2 → K)` by
`OnePoint.equivProjectivization`, `t ↦ [t : 1]` and `∞ ↦ [1 : 0]`. Tau Ceti charts `OnePoint K`
by its affine coordinate `OnePoint.affineChart` and its inverted coordinate `OnePoint.invChart`.
This file relates homogeneous coordinates to these two charts, with few imports, so that files
that only need these facts do not pull in the geometry of the Riemann sphere.

## Main results

* `OnePoint.equivProjectivization_symm_mk_of_ne_zero`: the point `[a : b]` with `b ≠ 0` is the
  finite point `a / b`.
* `OnePoint.equivProjectivization_symm_mk_eq_invChart_symm`: the point `[a : b]` with `a ≠ 0` is
  the inverse of the inverted chart at `b / a`.
* `OnePoint.equivProjectivization_eq_mk_invChart`: a point other than `0` has the homogeneous
  coordinates `[1 : w]`, where `w` is its inverted coordinate.
* `OnePoint.contMDiffAt_iff_of_ne_infty` and `OnePoint.contMDiffAt_iff_of_eq_infty`: a map from a
  manifold over `𝕜` to `OnePoint 𝕜'`, modelled on `𝓘(𝕜, 𝕜')`, is `C^n` at a point exactly when it
  is continuous there and `C^n` there read in the affine chart, or in the inverted chart where its
  value is `∞`. These are the `ContMDiffAt` versions of Tau Ceti's
  `OnePoint.mdifferentiableAt_iff_of_ne_infty` and `OnePoint.mdifferentiableAt_iff_of_eq_infty`,
  and their proofs are adapted from those.
* `OnePoint.exists_contMDiffAt_eventually_equivProjectivization_eq_mk_of_normedAlgebra`: a point
  of `OnePoint 𝕜'` that moves `C^n` over a manifold over a smaller field `𝕜` has, near each
  parameter, homogeneous coordinates that are `C^n` there. This is the analogue of Tau Ceti's
  `OnePoint.exists_contMDiffAt_eventually_equivProjectivization_eq_mk`, whose parameter space is
  a manifold over `𝕜'` itself; the proof reads the map in the affine chart or the inverted chart.
-/

public section

open Filter Topology
open scoped Manifold

namespace OnePoint

/-- Under Mathlib's identification of `OnePoint K` with `ℙ K (Fin 2 → K)`, the point `[a : b]`
with `b ≠ 0` is the finite point `a / b`. -/
theorem equivProjectivization_symm_mk_of_ne_zero {K : Type*} [Field K] [DecidableEq K]
    {a b : K} (h : ![a, b] ≠ 0) (hb : b ≠ 0) :
    (equivProjectivization K).symm (Projectivization.mk K ![a, b] h) =
      ((a / b : K) : OnePoint K) := by
  simp [hb, div_eq_inv_mul]

/-- Under Mathlib's identification of `OnePoint K` with `ℙ K (Fin 2 → K)`, the point `[a : b]`
with `a ≠ 0` is the value at `b / a` of the inverse of Tau Ceti's inverted chart
`OnePoint.invChart`. -/
theorem equivProjectivization_symm_mk_eq_invChart_symm {K : Type*} [NontriviallyNormedField K]
    [ProperSpace K] [DecidableEq K] {a b : K} (h : ![a, b] ≠ 0) (ha : a ≠ 0) :
    (equivProjectivization K).symm (Projectivization.mk K ![a, b] h) = invChart.symm (b / a) := by
  by_cases hb : b = 0
  · simp [hb]
  · simp [ha, hb, div_eq_inv_mul]

variable {𝕜 𝕜' E H M : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [ProperSpace 𝕜'] [DecidableEq 𝕜']

/-- A point of the projective line other than `0` has the homogeneous coordinates `[1 : w]`, where
`w` is its inverted coordinate. -/
theorem equivProjectivization_eq_mk_invChart {x : OnePoint 𝕜'}
    (hx : x ≠ ((0 : 𝕜') : OnePoint 𝕜')) :
    equivProjectivization 𝕜' x = Projectivization.mk 𝕜' ![1, invChart x] (by simp) := by
  rw [← Equiv.eq_symm_apply, equivProjectivization_symm_mk_eq_invChart_symm _ one_ne_zero, div_one,
    invChart.left_inv (by simpa using hx)]

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}

section NormedSpace

variable [NormedSpace 𝕜 𝕜']

omit [DecidableEq 𝕜'] in
/-- **Smoothness of a map into the projective line at a finite value.** A map
`f : M → OnePoint 𝕜'`, with `OnePoint 𝕜'` modelled on `𝓘(𝕜, 𝕜')`, is `C^n` at a point `x` with
`f x ≠ ∞` exactly when it is continuous at `x` and, read in the affine chart, `C^n` at `x`. This is
the `ContMDiffAt` counterpart of Tau Ceti's `OnePoint.mdifferentiableAt_iff_of_ne_infty`, with the
same proof. -/
theorem contMDiffAt_iff_of_ne_infty {f : M → OnePoint 𝕜'} {x : M} (hx : f x ≠ ∞) :
    ContMDiffAt I 𝓘(𝕜, 𝕜') n f x ↔
      ContinuousAt f x ∧ ContMDiffAt I 𝓘(𝕜, 𝕜') n (affineChart ∘ f) x := by
  obtain ⟨z, hz⟩ := ne_infty_iff_exists.1 hx
  rw [contMDiffAt_iff_target, ← hz]
  simp only [mfld_simps, chartAt_coe]

omit [DecidableEq 𝕜'] in
/-- **Smoothness of a map into the projective line at `∞`.** A map `f : M → OnePoint 𝕜'`, with
`OnePoint 𝕜'` modelled on `𝓘(𝕜, 𝕜')`, is `C^n` at a point `x` with `f x = ∞` exactly when it is
continuous at `x` and, read in the inverted chart, `C^n` at `x`. This is the `ContMDiffAt`
counterpart of Tau Ceti's `OnePoint.mdifferentiableAt_iff_of_eq_infty`, with the same proof. -/
theorem contMDiffAt_iff_of_eq_infty {f : M → OnePoint 𝕜'} {x : M} (hx : f x = ∞) :
    ContMDiffAt I 𝓘(𝕜, 𝕜') n f x ↔
      ContinuousAt f x ∧ ContMDiffAt I 𝓘(𝕜, 𝕜') n (invChart ∘ f) x := by
  rw [contMDiffAt_iff_target, hx]
  simp only [mfld_simps, chartAt_infty]

end NormedSpace

variable [NormedAlgebra 𝕜 𝕜']

/-- **Local homogeneous coordinates of a moving point of the projective line.** If
`f : M → OnePoint 𝕜'` is `C^n` at `x₀`, with `OnePoint 𝕜'` modelled on `𝓘(𝕜, 𝕜')`, then near `x₀`
the point `f x` has nonzero homogeneous coordinates that are `C^n` at `x₀`. The parameter space is
a manifold over a field `𝕜` over which `𝕜'` is a normed algebra. -/
theorem exists_contMDiffAt_eventually_equivProjectivization_eq_mk_of_normedAlgebra
    {f : M → OnePoint 𝕜'} {x₀ : M} (hf : ContMDiffAt I 𝓘(𝕜, 𝕜') n f x₀) :
    ∃ v : M → Fin 2 → 𝕜', ContMDiffAt I 𝓘(𝕜, Fin 2 → 𝕜') n v x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∃ h : v x ≠ 0,
        equivProjectivization 𝕜' (f x) = Projectivization.mk 𝕜' (v x) h := by
  rcases eq_or_ne (f x₀) ∞ with h | h
  · obtain ⟨hf, hf'⟩ := (contMDiffAt_iff_of_eq_infty h).1 hf
    refine ⟨fun x ↦ ![1, invChart (f x)], ?_, ?_⟩
    · refine contMDiffAt_pi_module_iff.2 fun i ↦ ?_
      fin_cases i
      · exact contMDiffAt_const
      · exact hf'
    · filter_upwards [hf.eventually_ne (by simp [h] : f x₀ ≠ ((0 : 𝕜') : OnePoint 𝕜'))]
        with x hx
      exact ⟨by simp, equivProjectivization_eq_mk_invChart hx⟩
  · obtain ⟨hf, hf'⟩ := (contMDiffAt_iff_of_ne_infty h).1 hf
    refine ⟨fun x ↦ ![affineChart (f x), 1], ?_, ?_⟩
    · refine contMDiffAt_pi_module_iff.2 fun i ↦ ?_
      fin_cases i
      · exact hf'
      · exact contMDiffAt_const
    · filter_upwards [hf.eventually_ne h] with x hx
      exact ⟨by simp, by rw [← equivProjectivization_apply_coe, coe_affineChart_of_ne_infty hx]⟩

end OnePoint

end
