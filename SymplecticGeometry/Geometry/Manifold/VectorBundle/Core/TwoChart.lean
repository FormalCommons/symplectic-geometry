/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import SymplecticGeometry.Topology.VectorBundle.Core.TwoChart
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Core.Coboundary

/-!
# Smoothness of vector bundle cores with two charts

The core `SymplecticGeometry.Bundle.twoChartCore U₁ U₂ ρ g`, glued from two charts over `U₁` and
`U₂` along `x ↦ ρ (g x)`, is a `C^n` vector bundle core as soon as `x ↦ ρ (g x)` is `C^n` on
`U₁ ∩ U₂` (`SymplecticGeometry.Bundle.isContMDiff_twoChartCore`). Its coordinate changes are
those of a coboundary, which are `C^n` by
`SymplecticGeometry.Bundle.contMDiffOn_coboundaryCocycle`.
-/

public section

open Set
open scoped Manifold

namespace SymplecticGeometry

namespace Bundle

variable {𝕜 B F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [CompleteSpace F] [Group G] {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] {n : WithTop ℕ∞}

/-- **Smoothness of the bundle of two charts.** If `x ↦ ρ (g x)` is `C^n` on `U₁ ∩ U₂`, then the
core `twoChartCore U₁ U₂ ρ g` is `C^n`. -/
theorem isContMDiff_twoChartCore {U₁ U₂ : Set B} (ρ : G →* (F →L[𝕜] F)) {g : B → G}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hU : U₁ ∪ U₂ = univ)
    (hg : ContinuousOn (fun x ↦ ρ (g x)) (U₁ ∩ U₂))
    (hg' : ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (fun x ↦ ρ (g x)) (U₁ ∩ U₂)) :
    (twoChartCore U₁ U₂ ρ g hU₁ hU₂ hU hg).IsContMDiff IB n where
  contMDiffOn_coordChange i j := by
    have hh (a b : Bool) (hab : a ≠ b) :
        ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (fun x ↦ ρ (bif a then g x else 1))
          ((bif a then U₁ else U₂) ∩ (bif b then U₁ else U₂)) := by
      cases a <;> cases b
      · exact absurd rfl hab
      · simpa using contMDiffOn_const
      · simpa using hg'
      · exact absurd rfl hab
    rw [baseSet_twoChartCore, baseSet_twoChartCore]
    exact (contMDiffOn_coboundaryCocycle ρ hh i j).congr fun x _ ↦ by
      rw [coordChange_twoChartCore, twoChartCocycle_def]

end Bundle

end SymplecticGeometry

end
