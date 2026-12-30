/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Projectivization
public import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Geometry.Manifold.Instances.Sigma
import SymplecticGeometry.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.ContMDiff.Sigma

/-!
# Homogeneous coordinates in the charts of the projective line

The map `OnePoint.toHomogeneous`, which sends `a ∈ 𝕜` to `![a, 1]` and `∞` to `![1, 0]`, is not
continuous at `∞`. Near a given point `a` of `OnePoint 𝕜`, the chart of `OnePoint 𝕜` at `a`
gives homogeneous coordinates that are smooth: `OnePoint.chartHomogeneous a b`, defined with its
basic lemmas in `SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Projectivization`, is
`![affineChart b, 1]` for finite `a` and `![1, invChart b]` for `a = ∞`. This file shows that
these coordinates are the coordinates `toHomogeneous a` at `b = a`
(`OnePoint.chartHomogeneous_self`), give back the point `b` on the source of the chart at `a`
(`OnePoint.ofHomogeneous_chartHomogeneous`), and are `C^n` there on disjoint unions of copies of
the projective line and over a smaller field of scalars
(`OnePoint.contMDiffAt_chartHomogeneous_snd`). That they are `C^n` on the source of the chart at
`a` itself is `OnePoint.contMDiffOn_chartHomogeneous`, in the file that defines them.

`OnePoint.exists_contMDiffAt_toHomogeneous_eq_smul` gives such coordinates up to a nonzero
factor, by a choice; the coordinates here are explicit, agree with `toHomogeneous` at `a`, and are
smooth on a whole open set.

## Main results

* `OnePoint.chartHomogeneous_self`: at `a`, they are `toHomogeneous a`.
* `OnePoint.ofHomogeneous_chartHomogeneous`: on the source of the chart at `a`, they are
  homogeneous coordinates of `b`.
* `OnePoint.contMDiffAt_chartHomogeneous_snd`: on disjoint unions of copies of the projective
  line, and over a smaller field of scalars, they are `C^n` at each point whose second component
  is in the source of the chart at `a`.
* `OnePoint.eventually_fst_eq_and_snd_mem_chartAt_source`: on copies of `OnePoint 𝕜`, the points
  near `⟨v, a⟩` lie on the copy `v`, in the source of the chart at `a`.
* `OnePoint.eventually_eq_mk_ofHomogeneous_chartHomogeneous`: on copies of `OnePoint 𝕜`, the
  points near `⟨v, a⟩` are given by these coordinates.
-/

public section

open Set
open scoped Manifold Topology

namespace OnePoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]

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
  classical
  rw [ofHomogeneous_eq_symm_mk (chartHomogeneous_ne_zero a b), Equiv.symm_apply_eq]
  exact (equivProjectivization_eq_mk_chartHomogeneous hb).symm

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

/-- On a disjoint union of copies of `OnePoint 𝕜`, every point `z` near `⟨v, a⟩` lies on the copy
`v`, in the source of the chart at `a`. -/
theorem eventually_fst_eq_and_snd_mem_chartAt_source {ι : Type*} (v : ι) (a : OnePoint 𝕜) :
    ∀ᶠ z in 𝓝 (⟨v, a⟩ : Σ _ : ι, OnePoint 𝕜), z.1 = v ∧ z.2 ∈ (chartAt 𝕜 a).source := by
  rw [Sigma.nhds_mk, Filter.eventually_map]
  filter_upwards [(chartAt 𝕜 a).open_source.mem_nhds (mem_chart_source 𝕜 a)] with b hb
  exact ⟨rfl, hb⟩

/-- **Points of copies of the projective line near `⟨v, a⟩`.** On a disjoint union of copies of
`OnePoint 𝕜`, every point `z` near `⟨v, a⟩` is the point `ofHomogeneous (chartHomogeneous a z.2)`
of the copy `v`. -/
theorem eventually_eq_mk_ofHomogeneous_chartHomogeneous {ι : Type*} (v : ι) (a : OnePoint 𝕜) :
    ∀ᶠ z in 𝓝 (⟨v, a⟩ : Σ _ : ι, OnePoint 𝕜),
      z = ⟨v, ofHomogeneous (chartHomogeneous a z.2)⟩ := by
  filter_upwards [eventually_fst_eq_and_snd_mem_chartAt_source v a] with z ⟨h1, h2⟩
  rw [ofHomogeneous_chartHomogeneous h2]
  exact Sigma.ext h1 HEq.rfl

end OnePoint

end
