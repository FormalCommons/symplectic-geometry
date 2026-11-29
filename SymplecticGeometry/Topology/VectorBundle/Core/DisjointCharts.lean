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
# Vector bundle cores with an outer chart and pairwise disjoint charts

Let `U₀` be an open set and `U : ι → Set B` pairwise disjoint open sets that together with `U₀`
cover a topological space `B`, `G` a group, `ρ : G →* (F →L[𝕜] F)` a representation of `G` on a
complete normed space `F`, and `g : ι → B → G` maps such that each `x ↦ ρ (g i x)` is continuous
on `U₀ ∩ U i`. This file glues the trivial bundles `U₀ × F` and `U i × F` along the maps
`ρ ∘ g i`: the vector `v` over `x` in the chart of `U₀` is the vector `ρ (g i x) v` in the chart
of `U i`. This is the companion, for many charts, of
`SymplecticGeometry.Bundle.twoChartCore`; it describes, for instance, a bundle over a surface
clutched along the boundaries of finitely many disjoint discs.

The charts are indexed by `Option ι`, `none` for `U₀` and `some i` for `U i`. Writing
`h none x = 1` and `h (some i) x = g i x`, the coordinate change from the chart `a` to the chart
`b` is `ρ (h b x * (h a x)⁻¹)` (`disjointChartsCocycle`). It is defined at every point, so that
the cocycle condition holds everywhere and not only on the overlaps. As for `twoChartCore`, the
continuity of the coordinate change from `some i` to `none` comes from that of `Ring.inverse` at
the units of the complete normed ring `F →L[𝕜] F` (`ContinuousAt.ringInverse`), since
`ρ (g i x)⁻¹ = Ring.inverse (ρ (g i x))` (`map_inv_eq_ringInverse`).

## Main definitions

* `SymplecticGeometry.Bundle.disjointChartsCocycle g a b x`: the element `h b x * (h a x)⁻¹` of
  `G`, where `h none x = 1` and `h (some i) x = g i x`.
* `SymplecticGeometry.Bundle.disjointChartsCore U₀ U ρ g`: the vector bundle core with fibre `F`,
  an outer chart over `U₀`, a chart over each `U i`, and coordinate change `ρ (g i x)` from the
  outer chart to the chart over `U i`.
-/

public section

noncomputable section

open Function Set

namespace SymplecticGeometry

namespace Bundle

/-! ### The cocycle -/

section Cocycle

variable {X G ι : Type*} [Group G] (g : ι → X → G)

/-- The cocycle of an outer chart glued to the charts `i` along `g i`: from the chart `a` to the
chart `b` at `x`, the element `h b x * (h a x)⁻¹`, where `h none x = 1` and
`h (some i) x = g i x`. -/
def disjointChartsCocycle (a b : Option ι) (x : X) : G :=
  b.elim 1 (g · x) * (a.elim 1 (g · x))⁻¹

theorem disjointChartsCocycle_def (a b : Option ι) (x : X) :
    disjointChartsCocycle g a b x = b.elim 1 (g · x) * (a.elim 1 (g · x))⁻¹ :=
  (rfl)

@[simp]
theorem disjointChartsCocycle_self (a : Option ι) (x : X) : disjointChartsCocycle g a a x = 1 :=
  mul_inv_cancel _

/-- From the outer chart to the chart `i`, the cocycle is `g i`. -/
@[simp]
theorem disjointChartsCocycle_none_some (i : ι) (x : X) :
    disjointChartsCocycle g none (some i) x = g i x := by
  simp [disjointChartsCocycle_def]

/-- From the chart `i` to the outer chart, the cocycle is `(g i)⁻¹`. -/
@[simp]
theorem disjointChartsCocycle_some_none (i : ι) (x : X) :
    disjointChartsCocycle g (some i) none x = (g i x)⁻¹ := by
  simp [disjointChartsCocycle_def]

/-- From the chart `i` to the chart `j`, the cocycle is `g j * (g i)⁻¹`. -/
theorem disjointChartsCocycle_some_some (i j : ι) (x : X) :
    disjointChartsCocycle g (some i) (some j) x = g j x * (g i x)⁻¹ :=
  (rfl)

/-- The cocycle condition: from `a` to `b`, then from `b` to `c`, is from `a` to `c`. -/
theorem disjointChartsCocycle_mul (a b c : Option ι) (x : X) :
    disjointChartsCocycle g b c x * disjointChartsCocycle g a b x =
      disjointChartsCocycle g a c x := by
  simp only [disjointChartsCocycle_def, mul_assoc, inv_mul_cancel_left]

end Cocycle

/-! ### The core -/

section Core

variable {𝕜 B F G ι : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] [Group G]

/-- If each `x ↦ ρ (g i x)` is continuous on `U₀ ∩ U i` and the sets `U i` are pairwise
disjoint, then the coordinate change `x ↦ ρ (disjointChartsCocycle g a b x)` is continuous where
both charts are defined. -/
theorem continuousOn_disjointChartsCocycle {U₀ : Set B} {U : ι → Set B}
    (hdisj : Pairwise (Disjoint on U)) (ρ : G →* (F →L[𝕜] F)) {g : ι → B → G}
    (hg : ∀ i, ContinuousOn (fun x ↦ ρ (g i x)) (U₀ ∩ U i)) (a b : Option ι) :
    ContinuousOn (fun x ↦ ρ (disjointChartsCocycle g a b x))
      (a.elim U₀ U ∩ b.elim U₀ U) := by
  rcases a with _ | i <;> rcases b with _ | j
  · simpa using continuousOn_const
  · simpa using hg j
  · rw [Option.elim_some, Option.elim_none, inter_comm]
    simp only [disjointChartsCocycle_some_none, map_inv_eq_ringInverse]
    refine fun x hx ↦ ContinuousAt.comp_continuousWithinAt (g := Ring.inverse) ?_
      (hg i x hx)
    exact continuousAt_id.ringInverse ((Group.isUnit (g i x)).map ρ)
  · obtain rfl | hij := eq_or_ne i j
    · simpa using continuousOn_const
    · simp [(hdisj hij).inter_eq]

variable (U₀ : Set B) (U : ι → Set B) (ρ : G →* (F →L[𝕜] F)) (g : ι → B → G)
  (hU₀ : IsOpen U₀) (hU : ∀ i, IsOpen (U i)) (hdisj : Pairwise (Disjoint on U))
  (hcover : U₀ ∪ ⋃ i, U i = univ) (hg : ∀ i, ContinuousOn (fun x ↦ ρ (g i x)) (U₀ ∩ U i))

open scoped Classical in
/-- **The bundle of an outer chart glued to pairwise disjoint charts along `ρ ∘ g i`.** Over an
open set `U₀` and pairwise disjoint open sets `U i` that together cover `B`, the vector bundle
core with fibre `F`, the chart `none` over `U₀` and the chart `some i` over `U i`, whose
coordinate change from the chart `a` to the chart `b` is `ρ (disjointChartsCocycle g a b x)`; from
the outer chart to the chart `i`, it is `ρ (g i x)`. The preferred chart at `x` is the chart `i`
when `x ∈ U i`, and the outer one when `x` lies in no `U i`. -/
def disjointChartsCore : VectorBundleCore 𝕜 B F (Option ι) where
  baseSet a := a.elim U₀ U
  isOpen_baseSet a := by rcases a with _ | i; exacts [hU₀, hU i]
  indexAt x := if h : ∃ i, x ∈ U i then some h.choose else none
  mem_baseSet_at x := by
    by_cases h : ∃ i, x ∈ U i
    · simpa [h] using h.choose_spec
    · have hx := hcover.symm ▸ mem_univ x
      simp only [mem_union, mem_iUnion] at hx
      simpa [h] using hx.resolve_right h
  coordChange a b x := ρ (disjointChartsCocycle g a b x)
  coordChange_self a x _ v := by simp
  continuousOn_coordChange a b := continuousOn_disjointChartsCocycle hdisj ρ hg a b
  coordChange_comp a b c x _ v := by
    rw [← mul_apply_eq_comp, ← map_mul, disjointChartsCocycle_mul]

/-- The base set of the chart `a` is `U₀` for `a = none` and `U i` for `a = some i`. -/
theorem baseSet_disjointChartsCore (a : Option ι) :
    (disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).baseSet a = a.elim U₀ U :=
  (rfl)

/-- The base set of the outer chart is `U₀`. -/
theorem baseSet_disjointChartsCore_none :
    (disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).baseSet none = U₀ :=
  (rfl)

/-- The base set of the chart `i` is `U i`. -/
theorem baseSet_disjointChartsCore_some (i : ι) :
    (disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).baseSet (some i) = U i :=
  (rfl)

/-- The outer chart lies over `U₀`. -/
@[simp]
theorem baseSet_localTriv_disjointChartsCore_none :
    ((disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).localTriv none).baseSet = U₀ :=
  (rfl)

/-- The chart `i` lies over `U i`. -/
@[simp]
theorem baseSet_localTriv_disjointChartsCore_some (i : ι) :
    ((disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).localTriv (some i)).baseSet = U i :=
  (rfl)

open scoped Classical in
/-- The preferred chart at `x` is a chart `i` with `x ∈ U i` if there is one, and the outer chart
otherwise. -/
theorem indexAt_disjointChartsCore (x : B) :
    (disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).indexAt x =
      if h : ∃ i, x ∈ U i then some h.choose else none :=
  (rfl)

/-- The preferred chart at a point of `U i` is the chart `i`. -/
theorem indexAt_disjointChartsCore_of_mem {i : ι} {x : B} (hx : x ∈ U i) :
    (disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).indexAt x = some i := by
  have h : ∃ j, x ∈ U j := ⟨i, hx⟩
  simp only [indexAt_disjointChartsCore, h, dite_true, Option.some_inj]
  by_contra hne
  exact (hdisj hne).ne_of_mem h.choose_spec hx rfl

/-- The preferred chart at a point of no `U i` is the outer chart. -/
theorem indexAt_disjointChartsCore_of_notMem {x : B} (hx : x ∉ ⋃ i, U i) :
    (disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).indexAt x = none := by
  simpa [indexAt_disjointChartsCore] using hx

/-- The coordinate change from the chart `a` to the chart `b` is
`ρ (disjointChartsCocycle g a b x)`. -/
theorem coordChange_disjointChartsCore (a b : Option ι) (x : B) :
    (disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).coordChange a b x =
      ρ (disjointChartsCocycle g a b x) :=
  (rfl)

/-- The coordinate change from a chart to itself is the identity. -/
@[simp]
theorem coordChange_disjointChartsCore_self (a : Option ι) (x : B) :
    (disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).coordChange a a x = 1 := by
  rw [coordChange_disjointChartsCore, disjointChartsCocycle_self, map_one]

/-- The coordinate change from the outer chart to the chart `i` is `ρ (g i x)`. -/
@[simp]
theorem coordChange_disjointChartsCore_none_some (i : ι) (x : B) :
    (disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).coordChange none (some i) x =
      ρ (g i x) := by
  rw [coordChange_disjointChartsCore, disjointChartsCocycle_none_some]

/-- The coordinate change from the chart `i` to the outer chart is `ρ (g i x)⁻¹`. -/
@[simp]
theorem coordChange_disjointChartsCore_some_none (i : ι) (x : B) :
    (disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).coordChange (some i) none x =
      ρ (g i x)⁻¹ := by
  rw [coordChange_disjointChartsCore, disjointChartsCocycle_some_none]

end Core

end Bundle

end SymplecticGeometry

end

end
