/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module


public import Mathlib.Topology.Maps.Basic
public import Mathlib.Order.Filter.CountablyGenerated
public import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Open maps: a criterion, and lifting convergent sequences

Let `f : X → Y` be an open map that is continuous at a point `c` with a countable neighbourhood
base. A sequence `x` in `Y` tends to `f c` exactly when, for large `ν`, it is the image under `f` of
a sequence that tends to `c` (`IsOpenMap.tendsto_nhds_iff_exists_lift`).

The fibres of an open map vary lower hemicontinuously with the point of `Y`
(`isOpenMap_iff_lowerHemicontinuous`), and lower hemicontinuity of the fibres at `f c` lets a
sequence that tends to `f c` be followed by points of its fibres that tend to `c`
(`LowerHemicontinuousAt.exists_seq_tendsto`). The converse is continuity of `f` at `c`.

A map `f : X → Y` is open when it induces the topology of `X` together with a second map
`g : X → Z`, and `f` sends the preimage under `g` of each neighbourhood of `g x` to a neighbourhood
of `f x` (`IsOpenMap.of_isInducing_prodMk`). One way to meet the last condition is to lift the
points of `Y` near `f x` to points of `X` whose image under `g` is near `g x`
(`IsOpenMap.of_isInducing_prodMk_of_exists_lift`). There the lifting is given by a map
`p : Z → W` and a continuous map `q : Y → W`: `p` sends neighbourhoods of `g x`, cut down to a set
`T`, to neighbourhoods of `q (f x)`, and every `y : Y` and `z ∈ T` with `p z = q y` are the images
of one point of `X`.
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

/-- **A criterion for open maps.** Let `f : X → Y` and `g : X → Z` be such that
`x ↦ (f x, g x)` is inducing. If, for every `x`, the image under `f` of the preimage under `g` of
each neighbourhood of `g x` is a neighbourhood of `f x`, then `f` is an open map. -/
theorem IsOpenMap.of_isInducing_prodMk {Z : Type*} [TopologicalSpace Z] {f : X → Y} {g : X → Z}
    (hfg : IsInducing fun x ↦ (f x, g x))
    (h : ∀ x, ∀ s ∈ 𝓝 (g x), f '' (g ⁻¹' s) ∈ 𝓝 (f x)) : IsOpenMap f := by
  refine IsOpenMap.of_nhds_le fun x ↦ le_map fun U hU ↦ ?_
  rw [hfg.nhds_eq_comap, mem_comap] at hU
  obtain ⟨t, ht, htU⟩ := hU
  obtain ⟨V, hV, S, hS, hVS⟩ := mem_nhds_prod_iff.1 ht
  refine mem_of_superset (inter_mem hV (h x S hS)) ?_
  rintro y ⟨hyV, x', hx', rfl⟩
  exact ⟨x', htU (hVS ⟨hyV, hx'⟩), rfl⟩

/-- **A criterion for open maps by lifting.** Let `f : X → Y` and `g : X → Z` be such that
`x ↦ (f x, g x)` is inducing, and let `p : Z → W` and a continuous `q : Y → W` be such that, for
every `x`, `p` sends each neighbourhood of `g x`, intersected with `T`, to a neighbourhood of
`q (f x)`. If for every `y : Y` and every `z ∈ T` with `p z = q y` there is `x` with `f x = y`
and `g x = z`, then `f` is an open map. -/
theorem IsOpenMap.of_isInducing_prodMk_of_exists_lift {Z W : Type*} [TopologicalSpace Z]
    [TopologicalSpace W] {f : X → Y} {g : X → Z} {p : Z → W} {q : Y → W} {T : Set Z}
    (hfg : IsInducing fun x ↦ (f x, g x)) (hq : Continuous q)
    (hp : ∀ x, ∀ s ∈ 𝓝 (g x), p '' (s ∩ T) ∈ 𝓝 (q (f x)))
    (hlift : ∀ y, ∀ z ∈ T, p z = q y → ∃ x, f x = y ∧ g x = z) : IsOpenMap f :=
  .of_isInducing_prodMk hfg fun x s hs ↦ mem_of_superset (hq.continuousAt (hp x s hs))
    fun y ⟨z, ⟨hzs, hzT⟩, hzy⟩ ↦ by
      obtain ⟨x', rfl, rfl⟩ := hlift y z hzT hzy
      exact ⟨x', hzs, rfl⟩

end
