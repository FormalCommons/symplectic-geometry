/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.VectorBundle.Core.Coboundary

/-!
# Vector bundle cores with two charts

Let `U₁` and `U₂` be open sets that cover a topological space `B`, `G` a group,
`ρ : G →* (F →L[𝕜] F)` a representation of `G` on a complete normed space `F`, and `g : B → G` a
map such that `x ↦ ρ (g x)` is continuous on `U₁ ∩ U₂`. This file glues the trivial bundles
`U₁ × F` and `U₂ × F` along `ρ ∘ g`: the vector `v` over `x` in the chart of `U₂` is the vector
`ρ (g x) v` in the chart of `U₁`. Such bundles arise by clutching, for instance over a surface
cut along a circle.

The charts are indexed by `Bool`, `true` for `U₁` and `false` for `U₂`. The core is
`SymplecticGeometry.Bundle.coboundaryCore` for the maps `h true = g` and `h false = 1`, so the
coordinate change from the chart `i` to the chart `j` is `ρ (g x ^ (j - i))`
(`twoChartCocycle`), defined at every point, not only on `U₁ ∩ U₂`.

## Main definitions

* `SymplecticGeometry.Bundle.twoChartCocycle g i j x`: the element `g x ^ (j - i)` of `G`.
* `SymplecticGeometry.Bundle.twoChartCore U₁ U₂ ρ g`: the vector bundle core with fibre `F`, two
  charts over `U₁` and `U₂`, and coordinate change `ρ (g x)` from the second to the first.

The identification of its fibres with `F` is `VectorBundleCore.fiberEquiv`, under which the
inverse of the chart `i` at `x` is the coordinate change `ρ (g x ^ (indexAt x - i))`
(`VectorBundleCore.fiberEquiv_localTriv_symm`).
-/

public section

noncomputable section

open Set

namespace SymplecticGeometry

namespace Bundle

/-! ### The cocycle -/

section Cocycle

variable {X G : Type*} [Group G] (g : X → G)

/-- The cocycle of two charts glued along `g`: the coboundary of the maps `h true = g` and
`h false = 1`. From the chart `i` to the chart `j` at `x`, it is `g x ^ (j - i)`, where `true`
counts as `1` and `false` as `0`. -/
def twoChartCocycle (i j : Bool) (x : X) : G :=
  coboundaryCocycle (fun b x ↦ bif b then g x else 1) i j x

theorem twoChartCocycle_def (i j : Bool) (x : X) :
    twoChartCocycle g i j x = coboundaryCocycle (fun b x ↦ bif b then g x else 1) i j x :=
  (rfl)

@[simp]
theorem twoChartCocycle_self (i : Bool) (x : X) : twoChartCocycle g i i x = 1 :=
  coboundaryCocycle_self _ i x

/-- From the chart `false` to the chart `true`, the cocycle is `g`. -/
@[simp]
theorem twoChartCocycle_false_true (x : X) : twoChartCocycle g false true x = g x := by
  simp [twoChartCocycle_def, coboundaryCocycle_def]

/-- From the chart `true` to the chart `false`, the cocycle is `g⁻¹`. -/
@[simp]
theorem twoChartCocycle_true_false (x : X) : twoChartCocycle g true false x = (g x)⁻¹ := by
  simp [twoChartCocycle_def, coboundaryCocycle_def]

/-- The cocycle condition: from `i` to `j`, then from `j` to `l`, is from `i` to `l`. -/
theorem twoChartCocycle_mul (i j l : Bool) (x : X) :
    twoChartCocycle g j l x * twoChartCocycle g i j x = twoChartCocycle g i l x :=
  coboundaryCocycle_mul _ i j l x

/-- The cocycle is `g x ^ (j - i)`, where `true` counts as `1` and `false` as `0`. -/
theorem twoChartCocycle_eq_zpow (i j : Bool) (x : X) :
    twoChartCocycle g i j x = g x ^ ((j.toNat : ℤ) - i.toNat) := by
  cases i <;> cases j <;> simp

end Cocycle

/-! ### The core -/

section Core

variable {𝕜 B F G : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] [Group G]

variable (U₁ U₂ : Set B) (ρ : G →* (F →L[𝕜] F)) (g : B → G) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
  (hU : U₁ ∪ U₂ = univ) (hg : ContinuousOn (fun x ↦ ρ (g x)) (U₁ ∩ U₂))

open scoped Classical in
/-- **The bundle of two charts glued along `ρ ∘ g`.** Over open sets `U₁` and `U₂` covering `B`,
the vector bundle core with fibre `F` and two charts, `true` over `U₁` and `false` over `U₂`,
whose coordinate change from the chart `i` to the chart `j` is `ρ (g x ^ (j - i))`; from the
second chart to the first, it is `ρ (g x)`. The preferred chart at `x` is the first one when
`x ∈ U₁`. -/
def twoChartCore : VectorBundleCore 𝕜 B F Bool :=
  coboundaryCore (fun b ↦ bif b then U₁ else U₂) (fun b ↦ by cases b <;> assumption)
    (fun x ↦ decide (x ∈ U₁))
    (fun x ↦ by
      by_cases hx : x ∈ U₁
      · simp [hx]
      · simpa [hx] using (hU.symm ▸ mem_univ x : x ∈ U₁ ∪ U₂).resolve_left hx)
    ρ (fun b x ↦ bif b then g x else 1)
    (fun a b hab ↦ by
      cases a <;> cases b
      · exact absurd rfl hab
      · simpa using continuousOn_const
      · simpa using hg
      · exact absurd rfl hab)

open scoped Classical in
/-- The two-chart core is the core glued along the coboundary of `h true = g` and `h false = 1`,
over the cover `V true = U₁`, `V false = U₂`, with preferred chart `true` exactly on `U₁`. -/
theorem twoChartCore_eq_coboundaryCore (hV : ∀ b : Bool, IsOpen (bif b then U₁ else U₂))
    (hm : ∀ x, x ∈ (bif decide (x ∈ U₁) then U₁ else U₂))
    (hh : ∀ a b : Bool, a ≠ b → ContinuousOn (fun x ↦ ρ (bif a then g x else 1))
      ((bif a then U₁ else U₂) ∩ (bif b then U₁ else U₂))) :
    twoChartCore U₁ U₂ ρ g hU₁ hU₂ hU hg =
      coboundaryCore _ hV (fun x ↦ decide (x ∈ U₁)) hm ρ (fun b x ↦ bif b then g x else 1) hh :=
  (rfl)

/-- The base set of the chart `b` is `U₁` for `b = true` and `U₂` for `b = false`. -/
theorem baseSet_twoChartCore (b : Bool) :
    (twoChartCore U₁ U₂ ρ g hU₁ hU₂ hU hg).baseSet b = bif b then U₁ else U₂ :=
  baseSet_coboundaryCore ..

/-- The base set of the first chart is `U₁`. -/
theorem baseSet_twoChartCore_true : (twoChartCore U₁ U₂ ρ g hU₁ hU₂ hU hg).baseSet true = U₁ :=
  baseSet_twoChartCore ..

/-- The base set of the second chart is `U₂`. -/
theorem baseSet_twoChartCore_false : (twoChartCore U₁ U₂ ρ g hU₁ hU₂ hU hg).baseSet false = U₂ :=
  baseSet_twoChartCore ..

/-- The first chart lies over `U₁`. -/
@[simp]
theorem baseSet_localTriv_twoChartCore_true :
    ((twoChartCore U₁ U₂ ρ g hU₁ hU₂ hU hg).localTriv true).baseSet = U₁ :=
  baseSet_twoChartCore_true ..

/-- The second chart lies over `U₂`. -/
@[simp]
theorem baseSet_localTriv_twoChartCore_false :
    ((twoChartCore U₁ U₂ ρ g hU₁ hU₂ hU hg).localTriv false).baseSet = U₂ :=
  baseSet_twoChartCore_false ..

open scoped Classical in
/-- The preferred chart at `x` is the first one exactly when `x ∈ U₁`. -/
@[simp]
theorem indexAt_twoChartCore (x : B) :
    (twoChartCore U₁ U₂ ρ g hU₁ hU₂ hU hg).indexAt x = decide (x ∈ U₁) :=
  indexAt_coboundaryCore ..

/-- The coordinate change from the chart `i` to the chart `j` is `ρ (g x ^ (j - i))`. -/
@[simp]
theorem coordChange_twoChartCore (i j : Bool) (x : B) :
    (twoChartCore U₁ U₂ ρ g hU₁ hU₂ hU hg).coordChange i j x = ρ (twoChartCocycle g i j x) :=
  coordChange_coboundaryCore ..

end Core

end Bundle

end SymplecticGeometry

end

end
