/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# The cut-off displacement from a point of a manifold

For a manifold `M` modelled on a finite-dimensional real normed space `E` and a point `p : M`,
the displacement of a point `q` from `p` is the difference `extChartAt I p q - extChartAt I p p`
of their coordinates in the extended chart at `p`. It is a smooth map on the source of that chart
only; multiplied by a smooth bump function at `p`, it becomes a smooth map `M → E` that agrees
with the coordinate difference near `p`.

## Main definitions

* `SymplecticGeometry.chartBump I p`: a smooth bump function of `M` at `p`, chosen once and
  for all, so that it depends on `p` only.
* `SymplecticGeometry.chartDisplacement I p`: the map `q ↦ chartBump I p q • (extChartAt I p q -
  extChartAt I p p)`.

## Main results

* `SymplecticGeometry.chartDisplacement_self`: the displacement vanishes at `p`.
* `SymplecticGeometry.hasMFDerivAt_chartDisplacement`: at `p` its derivative is the identity of
  `E`, since near `p` the bump is `1` and the extended chart at `p` has the identity as
  derivative there (Tau Ceti's `TauCeti.hasMFDerivAt_extChartAt_self`).
* `SymplecticGeometry.hasMFDerivAt_chartDisplacement_comp`: so, after a map `g` that is
  differentiable at `x` with `g x = p`, it has the derivative of `g` at `x`.
* `SymplecticGeometry.contMDiff_chartDisplacement`: it is smooth on all of `M`, by Mathlib's
  `SmoothBumpFunction.contMDiff_smul`.
-/

public noncomputable section

open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {E H M N EN HN : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth bump function of `M` at the point `p`, chosen once and for all: it is `1` near `p`
and supported in the source of the chart at `p`. -/
def chartBump (p : M) : SmoothBumpFunction I p :=
  Classical.arbitrary _

omit [FiniteDimensional ℝ E] in
theorem chartBump_def (p : M) : chartBump I p = Classical.arbitrary (SmoothBumpFunction I p) :=
  (rfl)

/-- **The cut-off displacement from a point `p` of `M`**: for a point `q` of `M`, the difference
of `q` and `p` in the extended chart of `M` at `p`, multiplied by the bump function
`chartBump I p`. -/
def chartDisplacement (p q : M) : E :=
  chartBump I p q • (extChartAt I p q - extChartAt I p p)

theorem chartDisplacement_def (p q : M) :
    chartDisplacement I p q = chartBump I p q • (extChartAt I p q - extChartAt I p p) :=
  (rfl)

/-- The cut-off displacement from `p` vanishes at `p`. -/
@[simp]
theorem chartDisplacement_self (p : M) : chartDisplacement I p p = 0 := by
  rw [chartDisplacement_def, sub_self, smul_zero]

/-- Near `p`, the cut-off displacement from `p` is the difference in the extended chart at `p`,
since the bump function is `1` there. -/
theorem chartDisplacement_eventuallyEq (p : M) :
    chartDisplacement I p =ᶠ[𝓝 p] fun q ↦ extChartAt I p q - extChartAt I p p := by
  filter_upwards [(chartBump I p).eventuallyEq_one] with q hq
  rw [chartDisplacement_def, hq, Pi.one_apply, one_smul]

/-- **The cut-off displacement from `p` has the identity as derivative at `p`.** -/
theorem hasMFDerivAt_chartDisplacement (p : M) :
    HasMFDerivAt I 𝓘(ℝ, E) (chartDisplacement I p) p (ContinuousLinearMap.id ℝ E) := by
  have h := (TauCeti.hasMFDerivAt_extChartAt_self (I := I) p).sub
    (hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, E)) (extChartAt I p p) p)
  -- `TangentSpace I p` is `E` by definition, which `sub_zero` and the `_abuse` lemma use.
  exact (h.congr_mfderiv (sub_zero _)).congr_of_eventuallyEq_abuse
    (chartDisplacement_eventuallyEq I p)

variable [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]

/-- **The cut-off displacement after a map.** If `g : N → M` is differentiable at `x` and
`g x = p`, then `q ↦ chartDisplacement I p (g q)` has at `x` the derivative of `g` at `x`, read
as a linear map to `E`. -/
theorem hasMFDerivAt_chartDisplacement_comp {g : N → M} {x : N} {p : M}
    (hg : MDifferentiableAt J I g x) (hp : g x = p) :
    HasMFDerivAt J 𝓘(ℝ, E) (fun q ↦ chartDisplacement I p (g q)) x (mfderiv J I g x) := by
  subst hp
  exact ((hasMFDerivAt_chartDisplacement I (g x)).comp x hg.hasMFDerivAt).congr_mfderiv
    (ContinuousLinearMap.id_comp _)

variable [T2Space M] [IsManifold I ∞ M]

/-- The cut-off displacement from `p` is a smooth map on `M`. -/
theorem contMDiff_chartDisplacement (p : M) :
    ContMDiff I 𝓘(ℝ, E) ∞ (chartDisplacement I p) :=
  (chartBump I p).contMDiff_smul (contMDiffOn_extChartAt.sub contMDiffOn_const)

end SymplecticGeometry

end
