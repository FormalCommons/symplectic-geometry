/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module


public import Mathlib.Topology.Maps.Basic
public import Mathlib.Order.Filter.CountablyGenerated
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Lifting convergent sequences along open maps

Let `f : X → Y` be an open map that is continuous at a point `c` with a countable neighbourhood
base. A sequence `x` in `Y` tends to `f c` exactly when, for large `ν`, it is the image under `f` of
a sequence that tends to `c` (`IsOpenMap.tendsto_nhds_iff_exists_lift`).

The fibres of an open map vary lower hemicontinuously with the point of `Y`
(`isOpenMap_iff_lowerHemicontinuous`), and lower hemicontinuity of the fibres at `f c` lets a
sequence that tends to `f c` be followed by points of its fibres that tend to `c`
(`LowerHemicontinuousAt.exists_seq_tendsto`). The converse is continuity of `f` at `c`.
-/

public section

open Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Sequential lifting along an open map.** Let `f` be an open map that is continuous at `c`,
where `c` has a countable neighbourhood base. A sequence `x` tends to `f c` exactly when there is
a sequence `d` that tends to `c` with `f (d ν) = x ν` for large `ν`. -/
theorem IsOpenMap.tendsto_nhds_iff_exists_lift {f : X → Y} (hf : IsOpenMap f) {c : X}
    (hc : ContinuousAt f c) [(𝓝 c).IsCountablyGenerated] {x : ℕ → Y} :
    Tendsto x atTop (𝓝 (f c)) ↔
      ∃ d : ℕ → X, (∀ᶠ ν in atTop, f (d ν) = x ν) ∧ Tendsto d atTop (𝓝 c) :=
  ⟨fun hx ↦ LowerHemicontinuousAt.exists_seq_tendsto
      (isOpenMap_iff_lowerHemicontinuous.1 hf (f c)) hx rfl,
    fun ⟨_, hdx, hdc⟩ ↦ (hc.tendsto.comp hdc).congr' hdx⟩

end
