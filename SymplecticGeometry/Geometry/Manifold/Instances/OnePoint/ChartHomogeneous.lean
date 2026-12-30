/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Geometry.Manifold.Instances.Sigma
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import SymplecticGeometry.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.ContMDiff.Sigma

/-!
# Homogeneous coordinates in the charts of the projective line

The map `OnePoint.toHomogeneous`, which sends `a ∈ 𝕜` to `![a, 1]` and `∞` to `![1, 0]`, is not
continuous at `∞`. Near a given point `a` of `OnePoint 𝕜`, the chart of `OnePoint 𝕜` at `a`
gives homogeneous coordinates that are smooth: `OnePoint.chartHomogeneous a b` is
`![affineChart b, 1]` for finite `a` and `![1, invChart b]` for `a = ∞`. These coordinates are
nonzero (`OnePoint.chartHomogeneous_ne_zero`), are the coordinates `toHomogeneous a` at `b = a`
(`OnePoint.chartHomogeneous_self`), give back the point `b` on the source of the chart at `a`
(`OnePoint.ofHomogeneous_chartHomogeneous`), and are `C^n` there, for every `n`
(`OnePoint.contMDiffOn_chartHomogeneous`).

`OnePoint.exists_contMDiffAt_toHomogeneous_eq_smul` gives such coordinates up to a nonzero
factor, by a choice; the coordinates here are explicit, agree with `toHomogeneous` at `a`, and are
smooth on a whole open set.

## Main definitions

* `OnePoint.chartHomogeneous a b`: homogeneous coordinates of `b` read in the chart at `a`.

## Main results

* `OnePoint.chartHomogeneous_self`: at `a`, they are `toHomogeneous a`.
* `OnePoint.ofHomogeneous_chartHomogeneous`: on the source of the chart at `a`, they are
  homogeneous coordinates of `b`.
* `OnePoint.contMDiffOn_chartHomogeneous`: they are `C^n` on the source of the chart at `a`.
* `OnePoint.eventually_eq_mk_ofHomogeneous_chartHomogeneous`: on copies of `OnePoint 𝕜`, the
  points near `⟨v, a⟩` are given by these coordinates.
-/

public section

open Set
open scoped Manifold Topology

namespace OnePoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]

open scoped Classical in
/-- **Homogeneous coordinates in the chart at `a`.** For a point `b` of `OnePoint 𝕜`, the vector
`![affineChart b, 1]` if `a` is finite, and `![1, invChart b]` if `a = ∞`. On the source of the
chart at `a` these are homogeneous coordinates of `b`
(`OnePoint.ofHomogeneous_chartHomogeneous`), smooth in `b`
(`OnePoint.contMDiffOn_chartHomogeneous`). -/
noncomputable def chartHomogeneous (a b : OnePoint 𝕜) : Fin 2 → 𝕜 :=
  if a = ∞ then ![1, invChart b] else ![affineChart b, 1]

/-- In the chart at `∞`, the homogeneous coordinates of `b` are `![1, invChart b]`. -/
@[simp]
theorem chartHomogeneous_infty (b : OnePoint 𝕜) : chartHomogeneous ∞ b = ![1, invChart b] := by
  simp [chartHomogeneous]

/-- In the chart at a finite point, the homogeneous coordinates of `b` are
`![affineChart b, 1]`. -/
@[simp]
theorem chartHomogeneous_coe (a : 𝕜) (b : OnePoint 𝕜) :
    chartHomogeneous (a : OnePoint 𝕜) b = ![affineChart b, 1] := by
  simp [chartHomogeneous]

/-- The homogeneous coordinates in a chart are nonzero. -/
theorem chartHomogeneous_ne_zero (a b : OnePoint 𝕜) : chartHomogeneous a b ≠ 0 := by
  induction a using OnePoint.rec with
  | infty => simp
  | coe a => simp

/-- At the point `a` itself, the homogeneous coordinates in the chart at `a` are the coordinates
`toHomogeneous a`. -/
@[simp]
theorem chartHomogeneous_self (a : OnePoint 𝕜) : chartHomogeneous a a = toHomogeneous a := by
  induction a using OnePoint.rec with
  | infty => simp [toHomogeneous_infty]
  | coe a => simp [toHomogeneous_coe]

/-- **The coordinates in the chart at `a` are homogeneous coordinates** of every point `b` of the
source of the chart at `a`. -/
theorem ofHomogeneous_chartHomogeneous {a b : OnePoint 𝕜} (hb : b ∈ (chartAt 𝕜 a).source) :
    ofHomogeneous (chartHomogeneous a b) = b := by
  induction a using OnePoint.rec with
  | infty =>
    rw [chartAt_infty, invChart_source] at hb
    rw [chartHomogeneous_infty]
    induction b using OnePoint.rec with
    | infty => rw [invChart_infty, ofHomogeneous_one_zero]
    | coe z =>
      have hz : z ≠ 0 := fun h ↦ hb (by rw [h]; rfl)
      rw [invChart_coe, ofHomogeneous_eq_coe_div (by simpa using hz)]
      simp
  | coe a =>
    rw [chartAt_coe, affineChart_source] at hb
    rw [chartHomogeneous_coe, ofHomogeneous_vecCons_one, coe_affineChart_of_ne_infty hb]

/-- **The coordinates in the chart at `a` are smooth** on the source of that chart, for every
`n`. -/
theorem contMDiffOn_chartHomogeneous (a : OnePoint 𝕜) {n : WithTop ℕ∞} :
    ContMDiffOn 𝓘(𝕜) 𝓘(𝕜, Fin 2 → 𝕜) n (chartHomogeneous a) (chartAt 𝕜 a).source := by
  have hc : ContMDiffOn 𝓘(𝕜) 𝓘(𝕜) n (chartAt 𝕜 a) (chartAt 𝕜 a).source := contMDiffOn_chart
  refine contMDiffOn_pi_module_iff.2 fun i ↦ ?_
  induction a using OnePoint.rec with
  | infty =>
    rw [chartAt_infty] at hc ⊢
    fin_cases i
    · simpa using contMDiffOn_const
    · simpa using hc
  | coe a =>
    rw [chartAt_coe] at hc ⊢
    fin_cases i
    · simpa using hc
    · simpa using contMDiffOn_const


/-- **The coordinates in a chart on copies of the projective line.** On a disjoint union of
copies of `OnePoint 𝕜'`, the map `z ↦ chartHomogeneous a z.2` is `C^n` for the models over any
field `𝕜` over which `𝕜'` is a normed algebra, such as `ℝ` for `𝕜' = ℂ`, at every point `z` with
`z.2` in the source of the chart at `a`. -/
theorem contMDiffAt_chartHomogeneous_snd (𝕜 : Type*) {𝕜' : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜'] [ProperSpace 𝕜'] [NormedAlgebra 𝕜 𝕜'] {ι : Type*}
    {a : OnePoint 𝕜'} {z : Σ _ : ι, OnePoint 𝕜'} (hz : z.2 ∈ (chartAt 𝕜' a).source)
    {n : WithTop ℕ∞} :
    ContMDiffAt 𝓘(𝕜, 𝕜') 𝓘(𝕜, Fin 2 → 𝕜') n
      (fun z : Σ _ : ι, OnePoint 𝕜' ↦ chartHomogeneous a z.2) z := by
  obtain ⟨i, b⟩ := z
  rw [TauCeti.contMDiffAt_sigma_iff]
  exact ((contMDiffOn_chartHomogeneous a).restrictScalars' 𝕜).contMDiffAt
    ((chartAt 𝕜' a).open_source.mem_nhds hz)

/-- **Points of copies of the projective line near `⟨v, a⟩`.** On a disjoint union of copies of
`OnePoint 𝕜`, every point `z` near `⟨v, a⟩` is the point `ofHomogeneous (chartHomogeneous a z.2)`
of the copy `v`. -/
theorem eventually_eq_mk_ofHomogeneous_chartHomogeneous {ι : Type*} (v : ι) (a : OnePoint 𝕜) :
    ∀ᶠ z in 𝓝 (⟨v, a⟩ : Σ _ : ι, OnePoint 𝕜),
      z = ⟨v, ofHomogeneous (chartHomogeneous a z.2)⟩ := by
  filter_upwards [(isOpenMap_sigmaMk _ (chartAt 𝕜 a).open_source).mem_nhds
    ⟨a, mem_chart_source 𝕜 a, rfl⟩] with z hz
  obtain ⟨b, hb, rfl⟩ := hz
  exact congrArg _ (ofHomogeneous_chartHomogeneous hb).symm

end OnePoint

end
