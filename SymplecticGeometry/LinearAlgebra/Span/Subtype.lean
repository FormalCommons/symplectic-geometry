/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic

/-!
# An element of a submodule that spans it

An element `z` of a submodule `p` spans `p` as a module in its own right exactly when its image
in the ambient module spans `p` there (`Submodule.span_singleton_eq_top_iff_span_coe`). The proof
pushes the span forward along the inclusion `p.subtype`, which is injective, with Mathlib's
`Submodule.map_subtype_span_singleton` and `Submodule.map_subtype_top`.
-/

public section

namespace Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {p : Submodule R M}

/-- An element `z` of a submodule `p` spans `p` as a module exactly when, as an element of the
ambient module, it spans the submodule `p`. -/
theorem span_singleton_eq_top_iff_span_coe (z : p) :
    span R {z} = ⊤ ↔ span R {(z : M)} = p := by
  rw [← map_subtype_span_singleton, ← (map_injective_of_injective p.injective_subtype).eq_iff,
    map_subtype_top]

end Submodule

end
