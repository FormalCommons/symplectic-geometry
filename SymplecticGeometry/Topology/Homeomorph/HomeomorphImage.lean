/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Topology.Homeomorph.IsEmbedding

/-!
# The inverse of the homeomorphism onto the image of an embedding

For an embedding `f : X → Y` and a set `s` of `X`, Mathlib's
`Topology.IsEmbedding.homeomorphImage` is the homeomorphism `s ≃ₜ f '' s` given by `f`. This file
states how its inverse acts on points: `Topology.IsEmbedding.apply_homeomorphImage_symm_apply`,
which follows from Tau Ceti's `Topology.IsEmbedding.homeomorphImage_apply_coe`.

## Main results

* `Topology.IsEmbedding.apply_homeomorphImage_symm_apply`:
  `f ((hf.homeomorphImage s).symm y) = y`.
-/

public section

namespace Topology.IsEmbedding

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- The inverse of the homeomorphism `s ≃ₜ f '' s` of an embedding `f` sends a point `y` of
`f '' s` to a point of `s` that `f` maps to `y`. -/
theorem apply_homeomorphImage_symm_apply (hf : IsEmbedding f) (s : Set X) (y : f '' s) :
    f ((hf.homeomorphImage s).symm y) = y := by
  rw [← hf.homeomorphImage_apply_coe s, Homeomorph.apply_symm_apply]

end Topology.IsEmbedding

end
