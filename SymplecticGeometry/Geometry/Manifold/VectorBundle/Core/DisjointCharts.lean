/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import SymplecticGeometry.Topology.VectorBundle.Core.DisjointCharts
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Core.Coboundary

/-!
# Smoothness of vector bundle cores with an outer chart and pairwise disjoint charts

The core `SymplecticGeometry.Bundle.disjointChartsCore U₀ U ρ g`, glued from an outer chart over
`U₀` and pairwise disjoint charts over the sets `U i` along the maps `x ↦ ρ (g i x)`, is a `C^n`
vector bundle core as soon as each `x ↦ ρ (g i x)` is `C^n` on `U₀ ∩ U i`
(`SymplecticGeometry.Bundle.isContMDiff_disjointChartsCore`). The core is a coboundary core
(`SymplecticGeometry.Bundle.disjointChartsCore_eq_coboundaryCore`), so this is
`SymplecticGeometry.Bundle.isContMDiff_coboundaryCore`.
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

/-- **Smoothness of the bundle of an outer chart and pairwise disjoint charts.** If each
`x ↦ ρ (g i x)` is `C^n` on `U₀ ∩ U i`, then the core `disjointChartsCore U₀ U ρ g` is `C^n`. -/
theorem isContMDiff_disjointChartsCore {U₀ : Set B} {U : ι → Set B} (ρ : G →* (F →L[𝕜] F))
    {g : ι → B → G} (hU₀ : IsOpen U₀) (hU : ∀ i, IsOpen (U i))
    (hdisj : Pairwise (Disjoint on U)) (hcover : U₀ ∪ ⋃ i, U i = univ)
    (hg : ∀ i, ContinuousOn (fun x ↦ ρ (g i x)) (U₀ ∩ U i))
    (hg' : ∀ i, ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (fun x ↦ ρ (g i x)) (U₀ ∩ U i)) :
    (disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).IsContMDiff IB n := by
  have hh (a b : Option ι) (hab : a ≠ b) :
      ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (fun x ↦ ρ (a.elim 1 (g · x)))
        (a.elim U₀ U ∩ b.elim U₀ U) := by
    rcases a with _ | i <;> rcases b with _ | j
    · exact absurd rfl hab
    · simpa using contMDiffOn_const
    · simpa [inter_comm] using hg' i
    · simp [(hdisj (Option.some_injective _ |>.ne_iff.mp hab)).inter_eq]
  let Z := disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg
  rw [disjointChartsCore_eq_coboundaryCore (hh := fun a b hab ↦ (hh a b hab).continuousOn)
    (hV := fun a ↦ baseSet_disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg a ▸
      Z.isOpen_baseSet a)
    (hm := fun x ↦ by
      simpa only [Z, indexAt_disjointChartsCore, baseSet_disjointChartsCore] using
        Z.mem_baseSet_at x)]
  exact isContMDiff_coboundaryCore _ _ ρ _ hh

end Bundle

end SymplecticGeometry

end
