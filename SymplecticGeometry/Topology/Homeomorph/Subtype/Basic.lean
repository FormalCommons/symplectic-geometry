/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# A homeomorphism onto a subset, followed by the inclusion

Let `e : X ≃ₜ A` be a homeomorphism onto a subset `A` of a topological space `M`. This file
studies the map `fun x ↦ (e x : M)`, that is `e` followed by the inclusion of `A` into `M`: its
range is `A` (`Homeomorph.range_coe_subtype`), and it is a closed embedding when `A` is closed
(`Homeomorph.isClosedEmbedding_coe_subtype`) and an open embedding when `A` is open
(`Homeomorph.isOpenEmbedding_coe_subtype`).

## Main results

* `Homeomorph.range_coe_subtype`: `range (fun x ↦ (e x : M)) = A`.
* `Homeomorph.isClosedEmbedding_coe_subtype`: for closed `A`, `fun x ↦ (e x : M)` is a closed
  embedding.
* `Homeomorph.isOpenEmbedding_coe_subtype`: for open `A`, `fun x ↦ (e x : M)` is an open
  embedding.
-/

public section

open Set Topology

namespace Homeomorph

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {A : Set M}

/-- The range of a homeomorphism `e : X ≃ₜ A` onto a subset `A` of `M`, followed by the inclusion
of `A` into `M`, is `A`. -/
@[simp]
theorem range_coe_subtype (e : X ≃ₜ A) : range (fun x ↦ (e x : M)) = A :=
  (e.surjective.range_comp Subtype.val).trans Subtype.range_coe

/-- A homeomorphism `e : X ≃ₜ A` onto a closed subset `A` of `M`, followed by the inclusion of `A`
into `M`, is a closed embedding. -/
theorem isClosedEmbedding_coe_subtype (e : X ≃ₜ A) (hA : IsClosed A) :
    IsClosedEmbedding (fun x ↦ (e x : M)) :=
  hA.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding

/-- A homeomorphism `e : X ≃ₜ A` onto an open subset `A` of `M`, followed by the inclusion of `A`
into `M`, is an open embedding. -/
theorem isOpenEmbedding_coe_subtype (e : X ≃ₜ A) (hA : IsOpen A) :
    IsOpenEmbedding (fun x ↦ (e x : M)) :=
  hA.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

end Homeomorph

end
