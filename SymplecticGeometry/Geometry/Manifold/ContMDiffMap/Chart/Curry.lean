/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Jet
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Chart jets of the slices of a family

Let `F : E' × M → F'` be a `C^n` map, with `E'` a normed space of parameters, and let
`ContMDiffMap.manifoldWeakWhitneyCurry F s` be its slice `x ↦ F (s, x)` as a `C^n` map on `M`.
In the chart of `E' × M` at a point `a`, which is the identity on `E'` and the chart of `M` at
`a.2` on `M`, the chart jet of the slice at `w` is the chart jet of `F` at `(s, w)` restricted to
the directions of `M`, that is, precomposed with `ContinuousLinearMap.inr` in every argument
(`ContMDiffMap.chartIteratedFDeriv_manifoldWeakWhitneyCurry`). The computation in coordinates is
Tau Ceti's `ContDiffOn.iteratedFDerivWithin_prod_right`.

The file has the name of Tau Ceti's `Geometry/Manifold/ContMDiffMap/Chart/Curry.lean`, which
treats the same slices, so that the two can join.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 2, §1
-/

public section

open Set TauCeti
open scoped Manifold ContDiff

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞} [IsManifold I n M]

/-- The chart jet of order `m` of the slice `x ↦ F (s, x)` of a `C^n` map `F : E' × M → F` at a
point `w` of the chart target of `M` at `a.2` is the chart jet of `F` at `(s, w)`, in the chart
of `E' × M` at `a`, precomposed with `ContinuousLinearMap.inr` in every argument. -/
theorem chartIteratedFDeriv_manifoldWeakWhitneyCurry
    (F : C^n⟮𝓘(𝕜, E').prod I, E' × M; 𝓘(𝕜, F), F⟯) (a : E' × M) (m : ℕ) (hm : m ≤ n)
    {s : E'} {w : E} (hw : w ∈ (extChartAt I a.2).target)
    (hsw : (s, w) ∈ (extChartAt (𝓘(𝕜, E').prod I) a).target) :
    chartIteratedFDeriv (manifoldWeakWhitneyCurry F s) a.2 m hm ⟨w, hw⟩ =
      (chartIteratedFDeriv F a m hm ⟨(s, w), hsw⟩).compContinuousLinearMap
        fun _ ↦ ContinuousLinearMap.inr 𝕜 E' E := by
  have htarget : (extChartAt (𝓘(𝕜, E').prod I) a).target =
      univ ×ˢ (extChartAt I a.2).target := by
    rw [extChartAt_prod_target, extChartAt_model_space_eq_id, PartialEquiv.refl_target]
  have hF : ContDiffOn 𝕜 n (fun u : E' × E ↦ F (u.1, (extChartAt I a.2).symm u.2))
      (univ ×ˢ (extChartAt I a.2).target) := by
    rw [← comp_extChartAt_modelSpace_prod_symm, ← htarget]
    exact (F.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).contDiffOn
  have hU : UniqueDiffOn 𝕜 (univ ×ˢ (extChartAt I a.2).target : Set (E' × E)) :=
    htarget ▸ uniqueDiffOn_extChartAt_target a
  have hslice : manifoldWeakWhitneyCurry F s ∘ (extChartAt I a.2).symm =
      fun y ↦ F (s, (extChartAt I a.2).symm y) := by
    funext y
    simp only [Function.comp_apply, manifoldWeakWhitneyCurry_apply]
  have h := hF.iteratedFDerivWithin_prod_right hU m hm (mem_univ s) hw
  rw [chartIteratedFDeriv_self_target_apply, chartIteratedFDeriv_self_target_apply, hslice,
    comp_extChartAt_modelSpace_prod_symm, Subtype.coe_mk, Subtype.coe_mk, htarget]
  exact h

end ContMDiffMap

end
