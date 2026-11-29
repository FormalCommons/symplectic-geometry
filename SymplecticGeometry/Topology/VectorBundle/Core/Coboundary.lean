/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Topology.VectorBundle.Basic
import SymplecticGeometry.Algebra.GroupWithZero.Units.Lemmas
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Vector bundle cores glued along a coboundary

Let `V : ι → Set B` be an open cover of a topological space `B` with a preferred chart
`indexAt x` at each point, `G` a group, `ρ : G →* (F →L[𝕜] F)` a representation of `G` on a
complete normed space `F`, and `h : ι → B → G` maps such that `x ↦ ρ (h a x)` is continuous on
`V a ∩ V b` for all distinct charts `a` and `b`. The coordinate changes
`x ↦ ρ (h b x * (h a x)⁻¹)` then glue the trivial bundles `V a × F` into a vector bundle. The
cocycle `h b x * (h a x)⁻¹` is defined at every point, so the cocycle condition holds everywhere,
not only on triple overlaps.

The map `h a` need not be continuous on all of `V a`, only on its overlaps with the other charts.
The continuity of the coordinate changes comes from that of `Ring.inverse` at the units of the
complete normed ring `F →L[𝕜] F` (`ContinuousAt.ringInverse`), since
`ρ (h a x)⁻¹ = Ring.inverse (ρ (h a x))` (`map_inv_eq_ringInverse`).

`SymplecticGeometry.Bundle.twoChartCore` and `SymplecticGeometry.Bundle.disjointChartsCore` are
built in this way.

## Main definitions

* `SymplecticGeometry.Bundle.coboundaryCocycle h a b x`: the element `h b x * (h a x)⁻¹` of `G`.
* `SymplecticGeometry.Bundle.coboundaryCore V indexAt ρ h`: the vector bundle core with fibre
  `F`, a chart over each `V a`, and coordinate change `ρ (h b x * (h a x)⁻¹)` from the chart `a`
  to the chart `b`.

Its smoothness over a manifold, `SymplecticGeometry.Bundle.isContMDiff_coboundaryCore`, is in
`SymplecticGeometry/Geometry/Manifold/VectorBundle/Core/Coboundary.lean`.
-/

public section

noncomputable section

open Set

namespace SymplecticGeometry

namespace Bundle

/-! ### The cocycle -/

section Cocycle

variable {X G ι : Type*} [Group G] (h : ι → X → G)

/-- The coboundary of the maps `h a`: from the chart `a` to the chart `b` at `x`, the element
`h b x * (h a x)⁻¹`. -/
def coboundaryCocycle (a b : ι) (x : X) : G :=
  h b x * (h a x)⁻¹

theorem coboundaryCocycle_def (a b : ι) (x : X) :
    coboundaryCocycle h a b x = h b x * (h a x)⁻¹ :=
  (rfl)

@[simp]
theorem coboundaryCocycle_self (a : ι) (x : X) : coboundaryCocycle h a a x = 1 :=
  mul_inv_cancel _

/-- The cocycle condition: from `a` to `b`, then from `b` to `c`, is from `a` to `c`. -/
theorem coboundaryCocycle_mul (a b c : ι) (x : X) :
    coboundaryCocycle h b c x * coboundaryCocycle h a b x = coboundaryCocycle h a c x := by
  simp only [coboundaryCocycle_def, mul_assoc, inv_mul_cancel_left]

end Cocycle

/-! ### The core -/

section Core

variable {𝕜 B F G ι : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] [Group G]

/-- If `x ↦ ρ (h a x)` is continuous on `V a ∩ V b` for all distinct `a` and `b`, then the
coordinate change `x ↦ ρ (coboundaryCocycle h a b x)` is continuous on `V a ∩ V b` for all `a`
and `b`. -/
theorem continuousOn_coboundaryCocycle {V : ι → Set B} (ρ : G →* (F →L[𝕜] F)) {h : ι → B → G}
    (hh : ∀ a b, a ≠ b → ContinuousOn (fun x ↦ ρ (h a x)) (V a ∩ V b)) (a b : ι) :
    ContinuousOn (fun x ↦ ρ (coboundaryCocycle h a b x)) (V a ∩ V b) := by
  obtain rfl | hab := eq_or_ne a b
  · simpa using continuousOn_const
  have hinv : ContinuousOn (fun x ↦ ρ (h a x)⁻¹) (V a ∩ V b) := by
    simp only [map_inv_eq_ringInverse]
    refine fun x hx ↦ ContinuousAt.comp_continuousWithinAt (g := Ring.inverse) ?_ (hh a b hab x hx)
    exact continuousAt_id.ringInverse ((Group.isUnit (h a x)).map ρ)
  simp only [coboundaryCocycle_def, map_mul, ContinuousLinearMap.mul_def]
  exact ((hh b a hab.symm).mono (inter_comm _ _).subset).clm_comp hinv

variable (V : ι → Set B) (hV : ∀ a, IsOpen (V a)) (indexAt : B → ι)
  (mem_indexAt : ∀ x, x ∈ V (indexAt x)) (ρ : G →* (F →L[𝕜] F)) (h : ι → B → G)
  (hh : ∀ a b, a ≠ b → ContinuousOn (fun x ↦ ρ (h a x)) (V a ∩ V b))

/-- **The bundle glued along a coboundary.** Over an open cover `V` of `B` with preferred charts
`indexAt`, the vector bundle core with fibre `F` and a chart over each `V a`, whose coordinate
change from the chart `a` to the chart `b` is `ρ (h b x * (h a x)⁻¹)`. -/
def coboundaryCore : VectorBundleCore 𝕜 B F ι where
  baseSet := V
  isOpen_baseSet := hV
  indexAt := indexAt
  mem_baseSet_at := mem_indexAt
  coordChange a b x := ρ (coboundaryCocycle h a b x)
  coordChange_self a x _ v := by simp
  continuousOn_coordChange := continuousOn_coboundaryCocycle ρ hh
  coordChange_comp a b c x _ v := by
    rw [← mul_apply_eq_comp, ← map_mul, coboundaryCocycle_mul]

/-- The base set of the chart `a` is `V a`. -/
theorem baseSet_coboundaryCore (a : ι) :
    (coboundaryCore V hV indexAt mem_indexAt ρ h hh).baseSet a = V a :=
  (rfl)

/-- The chart `a` lies over `V a`. -/
@[simp]
theorem baseSet_localTriv_coboundaryCore (a : ι) :
    ((coboundaryCore V hV indexAt mem_indexAt ρ h hh).localTriv a).baseSet = V a :=
  (rfl)

/-- The preferred chart at `x` is `indexAt x`. -/
@[simp]
theorem indexAt_coboundaryCore (x : B) :
    (coboundaryCore V hV indexAt mem_indexAt ρ h hh).indexAt x = indexAt x :=
  (rfl)

/-- The coordinate change from the chart `a` to the chart `b` is
`ρ (coboundaryCocycle h a b x)`. -/
@[simp]
theorem coordChange_coboundaryCore (a b : ι) (x : B) :
    (coboundaryCore V hV indexAt mem_indexAt ρ h hh).coordChange a b x =
      ρ (coboundaryCocycle h a b x) :=
  (rfl)

end Core

end Bundle

end SymplecticGeometry

end

end
