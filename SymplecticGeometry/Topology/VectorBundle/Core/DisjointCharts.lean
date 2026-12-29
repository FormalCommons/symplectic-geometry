/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Data.Set.Pairwise.Index
public import SymplecticGeometry.Topology.VectorBundle.Core.Coboundary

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

The charts are indexed by `Option ι`, `none` for `U₀` and `some i` for `U i`. The core is
`SymplecticGeometry.Bundle.coboundaryCore` for the maps `h none x = 1` and `h (some i) x = g i x`,
so the coordinate change from the chart `a` to the chart `b` is `ρ (h b x * (h a x)⁻¹)`
(`disjointChartsCocycle`). It is defined at every point, so that the cocycle condition holds
everywhere and not only on the overlaps. Two distinct charts `some i` and `some j` do not meet,
so only the continuity of each `x ↦ ρ (g i x)` on `U₀ ∩ U i` is needed.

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

/-- The cocycle of an outer chart glued to the charts `i` along `g i`: the coboundary of the maps
`h none x = 1` and `h (some i) x = g i x`, so that from the chart `a` to the chart `b` at `x` it
is `h b x * (h a x)⁻¹`. -/
def disjointChartsCocycle (a b : Option ι) (x : X) : G :=
  coboundaryCocycle (fun a x ↦ a.elim 1 (g · x)) a b x

theorem disjointChartsCocycle_def (a b : Option ι) (x : X) :
    disjointChartsCocycle g a b x = coboundaryCocycle (fun a x ↦ a.elim 1 (g · x)) a b x :=
  (rfl)

@[simp]
theorem disjointChartsCocycle_self (a : Option ι) (x : X) : disjointChartsCocycle g a a x = 1 :=
  coboundaryCocycle_self _ a x

/-- From the outer chart to the chart `i`, the cocycle is `g i`. -/
@[simp]
theorem disjointChartsCocycle_none_some (i : ι) (x : X) :
    disjointChartsCocycle g none (some i) x = g i x := by
  simp [disjointChartsCocycle_def, coboundaryCocycle_def]

/-- From the chart `i` to the outer chart, the cocycle is `(g i)⁻¹`. -/
@[simp]
theorem disjointChartsCocycle_some_none (i : ι) (x : X) :
    disjointChartsCocycle g (some i) none x = (g i x)⁻¹ := by
  simp [disjointChartsCocycle_def, coboundaryCocycle_def]

/-- From the chart `i` to the chart `j`, the cocycle is `g j * (g i)⁻¹`. -/
theorem disjointChartsCocycle_some_some (i j : ι) (x : X) :
    disjointChartsCocycle g (some i) (some j) x = g j x * (g i x)⁻¹ :=
  coboundaryCocycle_def ..

/-- The cocycle condition: from `a` to `b`, then from `b` to `c`, is from `a` to `c`. -/
theorem disjointChartsCocycle_mul (a b c : Option ι) (x : X) :
    disjointChartsCocycle g b c x * disjointChartsCocycle g a b x =
      disjointChartsCocycle g a c x :=
  coboundaryCocycle_mul _ a b c x

end Cocycle

/-! ### The core -/

section Core

variable {𝕜 B F G ι : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] [Group G]

variable (U₀ : Set B) (U : ι → Set B) (ρ : G →* (F →L[𝕜] F)) (g : ι → B → G)
  (hU₀ : IsOpen U₀) (hU : ∀ i, IsOpen (U i)) (hdisj : Pairwise (Disjoint on U))
  (hcover : U₀ ∪ ⋃ i, U i = univ) (hg : ∀ i, ContinuousOn (fun x ↦ ρ (g i x)) (U₀ ∩ U i))

/-- **The bundle of an outer chart glued to pairwise disjoint charts along `ρ ∘ g i`.** Over an
open set `U₀` and pairwise disjoint open sets `U i` that together cover `B`, the vector bundle
core with fibre `F`, the chart `none` over `U₀` and the chart `some i` over `U i`, whose
coordinate change from the chart `a` to the chart `b` is `ρ (disjointChartsCocycle g a b x)`; from
the outer chart to the chart `i`, it is `ρ (g i x)`. The preferred chart at `x` is the chart `i`
when `x ∈ U i`, and the outer one when `x` lies in no `U i`: the chart
`PEquiv.ofRelFun (fun x i ↦ x ∈ U i) x`. -/
def disjointChartsCore : VectorBundleCore 𝕜 B F (Option ι) :=
  coboundaryCore (fun a ↦ a.elim U₀ U) (fun a ↦ by rcases a with _ | i; exacts [hU₀, hU i])
    (PEquiv.ofRelFun fun x i ↦ x ∈ U i)
    (fun x ↦ by
      rcases h : PEquiv.ofRelFun (fun x i ↦ x ∈ U i) x with _ | i
      · exact (hcover.symm ▸ mem_univ x : x ∈ U₀ ∪ ⋃ i, U i).resolve_right
          fun hx ↦ (mem_iUnion.1 hx).elim (PEquiv.ofRelFun_eq_none_iff.1 h)
      · exact PEquiv.rel_of_ofRelFun_eq_some (r := fun x i ↦ x ∈ U i) h)
    ρ (fun a x ↦ a.elim 1 (g · x))
    (fun a b hab ↦ by
      rcases a with _ | i <;> rcases b with _ | j
      · exact absurd rfl hab
      · simpa using continuousOn_const
      · simpa [inter_comm] using hg i
      · simp [(hdisj (Option.some_injective _ |>.ne_iff.mp hab)).inter_eq])

/-- The core of disjoint charts is the core glued along the coboundary of `h none x = 1` and
`h (some i) x = g i x`, over the cover `V none = U₀`, `V (some i) = U i`, whose preferred chart
at `x` is `PEquiv.ofRelFun (fun x i ↦ x ∈ U i) x`: a chart `i` with `x ∈ U i` if there is one,
and the outer chart otherwise. -/
theorem disjointChartsCore_eq_coboundaryCore (hV : ∀ a : Option ι, IsOpen (a.elim U₀ U))
    (hm : ∀ x, x ∈ (PEquiv.ofRelFun (fun x i ↦ x ∈ U i) x).elim U₀ U)
    (hh : ∀ a b : Option ι, a ≠ b → ContinuousOn (fun x ↦ ρ (a.elim 1 (g · x)))
      (a.elim U₀ U ∩ b.elim U₀ U)) :
    disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg =
      coboundaryCore (fun a ↦ a.elim U₀ U) hV
        (PEquiv.ofRelFun fun x i ↦ x ∈ U i) hm ρ
        (fun a x ↦ a.elim 1 (g · x)) hh :=
  (rfl)

/-- The base set of the chart `a` is `U₀` for `a = none` and `U i` for `a = some i`. -/
theorem baseSet_disjointChartsCore (a : Option ι) :
    (disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).baseSet a = a.elim U₀ U :=
  baseSet_coboundaryCore ..

/-- The base set of the outer chart is `U₀`. -/
theorem baseSet_disjointChartsCore_none :
    (disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).baseSet none = U₀ :=
  baseSet_disjointChartsCore ..

/-- The base set of the chart `i` is `U i`. -/
theorem baseSet_disjointChartsCore_some (i : ι) :
    (disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).baseSet (some i) = U i :=
  baseSet_disjointChartsCore ..

/-- The outer chart lies over `U₀`. -/
@[simp]
theorem baseSet_localTriv_disjointChartsCore_none :
    ((disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).localTriv none).baseSet = U₀ :=
  baseSet_disjointChartsCore_none ..

/-- The chart `i` lies over `U i`. -/
@[simp]
theorem baseSet_localTriv_disjointChartsCore_some (i : ι) :
    ((disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).localTriv (some i)).baseSet = U i :=
  baseSet_disjointChartsCore_some ..

/-- The preferred chart at `x` is `PEquiv.ofRelFun (fun x i ↦ x ∈ U i) x`: a chart `i` with
`x ∈ U i` if there is one, and the outer chart otherwise. -/
theorem indexAt_disjointChartsCore (x : B) :
    (disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).indexAt x =
      PEquiv.ofRelFun (fun x i ↦ x ∈ U i) x :=
  indexAt_coboundaryCore ..

/-- The preferred chart at a point of `U i` is the chart `i`. -/
theorem indexAt_disjointChartsCore_of_mem {i : ι} {x : B} (hx : x ∈ U i) :
    (disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).indexAt x = some i := by
  rw [indexAt_disjointChartsCore, (PEquiv.ofRelFun_mem_eq_some_iff hdisj).2 hx]

/-- The preferred chart at a point of no `U i` is the outer chart. -/
theorem indexAt_disjointChartsCore_of_notMem {x : B} (hx : x ∉ ⋃ i, U i) :
    (disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).indexAt x = none := by
  rw [indexAt_disjointChartsCore,
    PEquiv.ofRelFun_eq_none_iff.2 fun i hi ↦ hx (mem_iUnion.2 ⟨i, hi⟩)]

/-- The coordinate change from the chart `a` to the chart `b` is
`ρ (disjointChartsCocycle g a b x)`. -/
theorem coordChange_disjointChartsCore (a b : Option ι) (x : B) :
    (disjointChartsCore U₀ U ρ g hU₀ hU hdisj hcover hg).coordChange a b x =
      ρ (disjointChartsCocycle g a b x) :=
  coordChange_coboundaryCore ..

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
