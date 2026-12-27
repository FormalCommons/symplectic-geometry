/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Restricting a homeomorphism to a set and the whole preimage of another

Let `f : X → Y` be a homeomorphism that maps `s` into `t`, where `s` is the whole preimage of `t`.
Then `Set.MapsTo.restrict f s t : s → t` is a homeomorphism (`IsHomeomorph.mapsToRestrict`): it is
the map underlying Mathlib's `Homeomorph.subtype` of `f`. This is the analogue for homeomorphisms
of Mathlib's `IsOpenMap.mapsToRestrict` and `IsClosedMap.mapsToRestrict`.

## Main results

* `IsHomeomorph.mapsToRestrict`: for a homeomorphism `f` with `Set.MapsTo f s t` and
  `f ⁻¹' t ⊆ s`, the restriction `s → t` of `f` is a homeomorphism.
-/

public section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism `f` that maps `s` into `t`, with `s` the whole preimage of `t`, restricts to a
homeomorphism from `s` to `t`. -/
theorem IsHomeomorph.mapsToRestrict {f : X → Y} (hf : IsHomeomorph f) {s : Set X} {t : Set Y}
    (h : Set.MapsTo f s t) (hs : f ⁻¹' t ⊆ s) : IsHomeomorph (h.restrict f s t) := by
  have he : ⇑((hf.homeomorph f).subtype fun x ↦ ⟨fun hx ↦ h hx, fun hx ↦ hs hx⟩) =
      h.restrict f s t :=
    funext fun x ↦ Subtype.ext (by simp)
  exact he ▸ Homeomorph.isHomeomorph _

end
