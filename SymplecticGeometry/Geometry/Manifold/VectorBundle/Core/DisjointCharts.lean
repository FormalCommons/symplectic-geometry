/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import SymplecticGeometry.Topology.VectorBundle.Core.DisjointCharts
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Core.TwoChart

/-!
# Smoothness of vector bundle cores with an outer chart and pairwise disjoint charts

The core `SymplecticGeometry.Bundle.disjointChartsCore U₀ U ρ g`, glued from an outer chart over
`U₀` and pairwise disjoint charts over the sets `U i` along the maps `x ↦ ρ (g i x)`, is a `C^n`
vector bundle core as soon as each `x ↦ ρ (g i x)` is `C^n` on `U₀ ∩ U i`
(`SymplecticGeometry.Bundle.isContMDiff_disjointChartsCore`). The proof follows
`SymplecticGeometry.Bundle.isContMDiff_twoChartCore`: over `U₀ ∩ U i`, the coordinate changes
between the outer chart and the chart `i` are those of `twoChartCore` for `g i`, which are `C^n`
by `SymplecticGeometry.Bundle.contMDiffOn_twoChartCocycle`.
-/

public section

open Function Set
open scoped Manifold

namespace SymplecticGeometry

namespace Bundle

variable {𝕜 B F G ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [CompleteSpace F] [Group G] {EB : Type*} [NormedAddCommGroup EB]
  [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] {n : WithTop ℕ∞}

/-- If each `x ↦ ρ (g i x)` is `C^n` on `U₀ ∩ U i` and the sets `U i` are pairwise disjoint, then
the coordinate change `x ↦ ρ (disjointChartsCocycle g a b x)` is `C^n` where both charts are
defined. -/
theorem contMDiffOn_disjointChartsCocycle {U₀ : Set B} {U : ι → Set B}
    (hdisj : Pairwise (Disjoint on U)) (ρ : G →* (F →L[𝕜] F)) {g : ι → B → G}
    (hg : ∀ i, ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (fun x ↦ ρ (g i x)) (U₀ ∩ U i))
    (a b : Option ι) :
    ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (fun x ↦ ρ (disjointChartsCocycle g a b x))
      (a.elim U₀ U ∩ b.elim U₀ U) := by
  rcases a with _ | i <;> rcases b with _ | j
  · simpa using contMDiffOn_const
  · simpa using hg j
  · simpa [inter_comm] using contMDiffOn_twoChartCocycle ρ (hg i) true false
  · obtain rfl | hij := eq_or_ne i j
    · simpa using contMDiffOn_const
    · simp [(hdisj hij).inter_eq]

/-- **Smoothness of the bundle of an outer chart and pairwise disjoint charts.** If each
`x ↦ ρ (g i x)` is `C^n` on `U₀ ∩ U i`, then the core `disjointChartsCore U₀ U ρ g` is `C^n`. -/
theorem isContMDiff_disjointChartsCore {U₀ : Set B} {U : ι → Set B} (ρ : G →* (F →L[𝕜] F))
    {g : ι → B → G} (hU₀ : IsOpen U₀) (hU : ∀ i, IsOpen (U i))
    (hdisj : Pairwise (Disjoint on U)) (hcover : U₀ ∪ ⋃ i, U i = univ)
    (hg : ∀ i, ContinuousOn (fun x ↦ ρ (g i x)) (U₀ ∩ U i))
    (hg' : ∀ i, ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (fun x ↦ ρ (g i x)) (U₀ ∩ U i)) :
    (disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).IsContMDiff IB n where
  contMDiffOn_coordChange a b := by
    rw [baseSet_disjointChartsCore, baseSet_disjointChartsCore]
    exact (contMDiffOn_disjointChartsCocycle hdisj ρ hg' a b).congr fun x _ ↦
      coordChange_disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg a b x

end Bundle

end SymplecticGeometry

end
