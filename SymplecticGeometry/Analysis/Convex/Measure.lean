/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology

/-!
# Maps that agree almost everywhere on a convex set

Let `s` be a convex set with nonempty interior in a real normed space. For a measure `μ` that
charges every nonempty open set, two maps continuous on `s` that agree `μ`-almost everywhere on `s`
agree on all of `s`, since `s` lies in the closure of its interior. For an additive Haar measure
`μ` on a finite-dimensional space, their derivatives then agree `μ`-almost everywhere on `s`:
they agree on the interior, whose complement in `s` lies in the frontier, which is `μ`-null
(`Convex.addHaar_frontier`).

## Main results

* `Convex.eqOn_of_ae_eq_restrict`: two maps continuous on `s` that agree almost everywhere on `s`
  agree on `s`.
* `Convex.fderiv_ae_eq_of_ae_eq_restrict`: their derivatives agree almost everywhere on `s`.
-/

public section

open MeasureTheory Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {s : Set E}

namespace Convex

/-- Two maps continuous on a convex set `s` with nonempty interior that agree almost everywhere
on `s`, for a measure that charges every nonempty open set, agree on `s`. -/
theorem eqOn_of_ae_eq_restrict [TopologicalSpace F] [T2Space F] (μ : Measure E)
    [μ.IsOpenPosMeasure] (hs : Convex ℝ s) (hs' : (interior s).Nonempty) {f g : E → F}
    (h : f =ᵐ[μ.restrict s] g) (hf : ContinuousOn f s) (hg : ContinuousOn g s) : EqOn f g s :=
  Measure.eqOn_of_ae_eq h hf hg <| by
    rw [hs.closure_interior_eq_closure_of_nonempty_interior hs']
    exact subset_closure

variable [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Two maps continuous on a convex set `s` with nonempty interior that agree almost everywhere
on `s`, for an additive Haar measure, have derivatives that agree almost everywhere on `s`. -/
theorem fderiv_ae_eq_of_ae_eq_restrict (hs : Convex ℝ s) (hs' : (interior s).Nonempty)
    {f g : E → F} (h : f =ᵐ[μ.restrict s] g) (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    fderiv ℝ f =ᵐ[μ.restrict s] fderiv ℝ g := by
  have hfg := hs.eqOn_of_ae_eq_restrict μ hs' h hf hg
  rw [← Measure.restrict_congr_set (interior_ae_eq_of_null_frontier (hs.addHaar_frontier μ))]
  filter_upwards [ae_restrict_mem measurableSet_interior] with z hz
  exact Filter.EventuallyEq.fderiv_eq
    (Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hz) (hfg.mono interior_subset))

end Convex
