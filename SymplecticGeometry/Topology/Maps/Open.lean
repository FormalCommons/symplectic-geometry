/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Maps.Basic
public import Mathlib.Order.Filter.CountablyGenerated
import TauCeti.Topology.LiftTendstoCofinite

/-!
# Lifting convergent sequences along open maps

Let `f : X → Y` be an open map that is continuous at a point `c` with a countable neighbourhood
base. A sequence `x` in `Y` tends to `f c` exactly when, for large `ν`, it is the image under `f` of
a sequence that tends to `c` (`IsOpenMap.tendsto_nhds_iff_exists_lift`).

Being open and continuous at `c`, the map `f` carries the neighbourhood filter of `c` onto that of
`f c` (`IsOpenMap.map_nhds_eq`). Tau Ceti's `TauCeti.exists_lift_tendsto_cofinite_nhds` then lifts
a convergent sequence that lies in the range of `f` to a convergent one. A sequence that tends to
`f c` lies, for large `ν`, in the range of `f`, which is an open neighbourhood of `f c`; replacing
its other terms by `f c` gives a sequence in the range, and the cofinite filter on `ℕ` is `atTop`
(`Nat.cofinite_eq_atTop`).
-/

public section

open Set Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Sequential lifting along an open map.** Let `f` be an open map that is continuous at `c`,
where `c` has a countable neighbourhood base. A sequence `x` tends to `f c` exactly when there is
a sequence `d` that tends to `c` with `f (d ν) = x ν` for large `ν`. -/
theorem IsOpenMap.tendsto_nhds_iff_exists_lift {f : X → Y} (hf : IsOpenMap f) {c : X}
    (hc : ContinuousAt f c) [(𝓝 c).IsCountablyGenerated] {x : ℕ → Y} :
    Tendsto x atTop (𝓝 (f c)) ↔
      ∃ d : ℕ → X, (∀ᶠ ν in atTop, f (d ν) = x ν) ∧ Tendsto d atTop (𝓝 c) := by
  refine ⟨fun hx ↦ ?_, fun ⟨d, hdx, hdc⟩ ↦ (hc.tendsto.comp hdc).congr' hdx⟩
  -- Replace `x` by a sequence in the range of `f`, equal to `x` for large `ν`.
  classical
  let g : ℕ → Y := fun ν ↦ if x ν ∈ range f then x ν else f c
  have hgx : ∀ᶠ ν in atTop, g ν = x ν :=
    (hx.eventually_mem (hf.isOpen_range.mem_nhds (mem_range_self c))).mono
      fun ν h ↦ ite_eq_left h
  have hg : ∀ ν, g ν ∈ range f := fun ν ↦ by
    simp only [g]
    split_ifs with h
    exacts [h, mem_range_self c]
  obtain ⟨d, hd, hdc⟩ := TauCeti.exists_lift_tendsto_cofinite_nhds f (hf.map_nhds_eq hc).ge g hg
    (by rw [Nat.cofinite_eq_atTop]; exact hx.congr' (hgx.mono fun _ h ↦ h.symm))
  rw [Nat.cofinite_eq_atTop] at hdc
  exact ⟨d, hgx.mono fun ν h ↦ (hd ν).trans h, hdc⟩

end
