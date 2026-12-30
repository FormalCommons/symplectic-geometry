/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Homogeneous coordinates on the projective line

Mathlib identifies the projective line `OnePoint K` with `ℙ K (Fin 2 → K)` by
`OnePoint.equivProjectivization`, `t ↦ [t : 1]` and `∞ ↦ [1 : 0]`. Tau Ceti charts `OnePoint K`
by its affine coordinate `OnePoint.affineChart` and its inverted coordinate `OnePoint.invChart`.
This file relates homogeneous coordinates to these two charts, with few imports, so that files
that only need these facts do not pull in the geometry of the Riemann sphere.

## Main definitions

* `OnePoint.chartHomogeneous a b`: homogeneous coordinates of `b` read in the chart at `a`,
  `![affineChart b, 1]` for finite `a` and `![1, invChart b]` for `a = ∞`. They are nonzero
  (`OnePoint.chartHomogeneous_ne_zero`), are coordinates of `b` on the source of the chart at `a`
  (`OnePoint.equivProjectivization_eq_mk_chartHomogeneous`), and are `C^n` in `b` wherever the
  chart at `a` is (`OnePoint.contMDiffWithinAt_chartHomogeneous_comp`), so on the source of
  that chart (`OnePoint.contMDiffOn_chartHomogeneous`).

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
* `OnePoint.exists_contMDiffAt_eventually_equivProjectivization_eq_mk_of_normedSpace`: a point
  of `OnePoint 𝕜'` that moves `C^n` over a manifold over a field `𝕜`, over which `𝕜'` is a
  normed space, has, near each parameter, homogeneous coordinates that are `C^n` there. This is
  the analogue of Tau Ceti's `OnePoint.exists_contMDiffAt_eventually_equivProjectivization_eq_mk`,
  whose parameter space is a manifold over `𝕜'` itself; its coordinates are those of the point in
  the chart at its value at the given parameter.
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

section ChartHomogeneous

omit [DecidableEq 𝕜']

open scoped Classical in
/-- **Homogeneous coordinates in the chart at `a`.** For a point `b` of `OnePoint 𝕜'`, the vector
`![affineChart b, 1]` if `a` is finite, and `![1, invChart b]` if `a = ∞`. On the source of the
chart at `a` these are homogeneous coordinates of `b`
(`OnePoint.equivProjectivization_eq_mk_chartHomogeneous`), smooth in `b`
(`OnePoint.contMDiffWithinAt_chartHomogeneous_comp`). -/
noncomputable def chartHomogeneous (a b : OnePoint 𝕜') : Fin 2 → 𝕜' :=
  if a = ∞ then ![1, invChart b] else ![affineChart b, 1]

/-- In the chart at `∞`, the homogeneous coordinates of `b` are `![1, invChart b]`. -/
@[simp]
theorem chartHomogeneous_infty (b : OnePoint 𝕜') : chartHomogeneous ∞ b = ![1, invChart b] := by
  simp [chartHomogeneous]

/-- In the chart at a finite point, the homogeneous coordinates of `b` are
`![affineChart b, 1]`. -/
@[simp]
theorem chartHomogeneous_coe (a : 𝕜') (b : OnePoint 𝕜') :
    chartHomogeneous (a : OnePoint 𝕜') b = ![affineChart b, 1] := by
  simp [chartHomogeneous]

/-- The homogeneous coordinates in a chart are nonzero. -/
theorem chartHomogeneous_ne_zero (a b : OnePoint 𝕜') : chartHomogeneous a b ≠ 0 := by
  induction a using OnePoint.rec with
  | infty => simp
  | coe a => simp

end ChartHomogeneous

/-- **The coordinates in the chart at `a` are homogeneous coordinates** of every point `b` of the
source of the chart at `a`, under Mathlib's identification of `OnePoint 𝕜'` with
`ℙ 𝕜' (Fin 2 → 𝕜')`. -/
theorem equivProjectivization_eq_mk_chartHomogeneous {a b : OnePoint 𝕜'}
    (hb : b ∈ (chartAt 𝕜' a).source) :
    equivProjectivization 𝕜' b =
      Projectivization.mk 𝕜' (chartHomogeneous a b) (chartHomogeneous_ne_zero a b) := by
  induction a using OnePoint.rec with
  | infty =>
    rw [chartAt_infty, invChart_source] at hb
    simp only [chartHomogeneous_infty]
    exact equivProjectivization_eq_mk_invChart hb
  | coe a =>
    rw [chartAt_coe, affineChart_source] at hb
    simp only [chartHomogeneous_coe]
    rw [← equivProjectivization_apply_coe, coe_affineChart_of_ne_infty hb]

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

omit [DecidableEq 𝕜'] in
/-- **Smoothness of homogeneous coordinates in a chart.** If `f : M → OnePoint 𝕜'`, read in the
chart at `a`, is `C^n` within `s` at `x`, then so are its homogeneous coordinates
`chartHomogeneous a (f y)` in that chart. Here `OnePoint 𝕜'` is modelled on `𝓘(𝕜, 𝕜')`, over a
field `𝕜` over which `𝕜'` is a normed space. -/
theorem contMDiffWithinAt_chartHomogeneous_comp {a : OnePoint 𝕜'} {f : M → OnePoint 𝕜'}
    {s : Set M} {x : M} (hf : ContMDiffWithinAt I 𝓘(𝕜, 𝕜') n (fun y ↦ chartAt 𝕜' a (f y)) s x) :
    ContMDiffWithinAt I 𝓘(𝕜, Fin 2 → 𝕜') n (fun y ↦ chartHomogeneous a (f y)) s x := by
  refine contMDiffWithinAt_pi_module_iff.2 fun i ↦ ?_
  induction a using OnePoint.rec with
  | infty =>
    rw [chartAt_infty] at hf
    fin_cases i
    · simpa using contMDiffWithinAt_const
    · simpa using hf
  | coe a =>
    rw [chartAt_coe] at hf
    fin_cases i
    · simpa using hf
    · simpa using contMDiffWithinAt_const

omit [DecidableEq 𝕜'] in
/-- **Smoothness of homogeneous coordinates in a chart.** If `f : M → OnePoint 𝕜'`, read in the
chart at `a`, is `C^n` at `x`, then so are its homogeneous coordinates `chartHomogeneous a (f y)`
in that chart. Here `OnePoint 𝕜'` is modelled on `𝓘(𝕜, 𝕜')`, over a field `𝕜` over which `𝕜'`
is a normed space. -/
theorem contMDiffAt_chartHomogeneous_comp {a : OnePoint 𝕜'} {f : M → OnePoint 𝕜'} {x : M}
    (hf : ContMDiffAt I 𝓘(𝕜, 𝕜') n (fun y ↦ chartAt 𝕜' a (f y)) x) :
    ContMDiffAt I 𝓘(𝕜, Fin 2 → 𝕜') n (fun y ↦ chartHomogeneous a (f y)) x :=
  contMDiffWithinAt_chartHomogeneous_comp hf

/-- **Local homogeneous coordinates of a moving point of the projective line.** If
`f : M → OnePoint 𝕜'` is `C^n` at `x₀`, with `OnePoint 𝕜'` modelled on `𝓘(𝕜, 𝕜')`, then near `x₀`
the point `f x` has nonzero homogeneous coordinates that are `C^n` at `x₀`; they are its
coordinates `chartHomogeneous (f x₀) (f x)` in the chart at `f x₀`. The parameter space is a
manifold over a field `𝕜` over which `𝕜'` is a normed space. -/
theorem exists_contMDiffAt_eventually_equivProjectivization_eq_mk_of_normedSpace
    {f : M → OnePoint 𝕜'} {x₀ : M} (hf : ContMDiffAt I 𝓘(𝕜, 𝕜') n f x₀) :
    ∃ v : M → Fin 2 → 𝕜', ContMDiffAt I 𝓘(𝕜, Fin 2 → 𝕜') n v x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∃ h : v x ≠ 0,
        equivProjectivization 𝕜' (f x) = Projectivization.mk 𝕜' (v x) h := by
  have hc : ContMDiffAt I 𝓘(𝕜, 𝕜') n (chartAt 𝕜' (f x₀) ∘ f) x₀ := by
    simpa only [mfld_simps] using (contMDiffAt_iff_target.1 hf).2
  refine ⟨fun x ↦ chartHomogeneous (f x₀) (f x), contMDiffAt_chartHomogeneous_comp hc, ?_⟩
  filter_upwards [hf.continuousAt (chart_source_mem_nhds 𝕜' (f x₀))] with x hx
  exact ⟨chartHomogeneous_ne_zero _ _, equivProjectivization_eq_mk_chartHomogeneous hx⟩

end NormedSpace

omit [DecidableEq 𝕜'] in
/-- **The coordinates in the chart at `a` are smooth** on the source of that chart, for every
`n`. -/
theorem contMDiffOn_chartHomogeneous (a : OnePoint 𝕜') {n : WithTop ℕ∞} :
    ContMDiffOn 𝓘(𝕜') 𝓘(𝕜', Fin 2 → 𝕜') n (chartHomogeneous a) (chartAt 𝕜' a).source :=
  fun _ hb ↦ contMDiffWithinAt_chartHomogeneous_comp (f := id) (contMDiffOn_chart _ hb)

end OnePoint

end
