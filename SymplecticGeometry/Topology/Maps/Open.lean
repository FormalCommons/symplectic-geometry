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

A map is open as soon as each point `x` has a map back that is continuous at `f x`, sends `f x` to
`x`, and is a right inverse of `f` near `f x` (`IsOpenMap.of_sections_nhds`). Its proof adapts
Mathlib's `IsOpenMap.of_sections`, which asks for a global right inverse.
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

/-- **Open maps from local sections.** A map `f` is open if each point `x` has a map `g` that is
continuous at `f x`, sends `f x` to `x`, and satisfies `f (g y) = y` for `y` near `f x`. This is
`IsOpenMap.of_sections` with the right inverse asked for only near `f x`. -/
theorem IsOpenMap.of_sections_nhds {f : X → Y}
    (h : ∀ x, ∃ g : Y → X, ContinuousAt g (f x) ∧ g (f x) = x ∧ ∀ᶠ y in 𝓝 (f x), f (g y) = y) :
    IsOpenMap f :=
  of_nhds_le fun x ↦
    let ⟨g, hgc, hgx, hgf⟩ := h x
    calc
      𝓝 (f x) = map f (map g (𝓝 (f x))) := by
        rw [map_map, Filter.map_congr (m₁ := f ∘ g) (m₂ := id) hgf, map_id]
      _ ≤ map f (𝓝 (g (f x))) := map_mono hgc
      _ = map f (𝓝 x) := by rw [hgx]

end
