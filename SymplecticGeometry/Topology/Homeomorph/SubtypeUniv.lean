/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Defs

/-!
# A subtype of a predicate that always holds

If a predicate `p` on a topological space `X` holds at every point, the subspace `{x // p x}`
is homeomorphic to `X` by the inclusion (`Homeomorph.subtypeUnivEquiv`). This is the
homeomorphism version of Mathlib's `Equiv.subtypeUnivEquiv`, on which it is built. For a set
`s` with `s = univ`, it applies with `Set.eq_univ_iff_forall`, and so replaces the composite
of `Homeomorph.setCongr` with `Homeomorph.Set.univ`.

## Main definitions

* `Homeomorph.subtypeUnivEquiv`: for `h : ∀ x, p x`, the homeomorphism `Subtype p ≃ₜ X`.
-/

public section

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X] {p : X → Prop}

/-- If a predicate `p` holds at every point of `X`, the subspace `{x // p x}` is homeomorphic to
`X`, by the map that sends a point to itself. -/
@[expose]
def subtypeUnivEquiv (h : ∀ x, p x) : Subtype p ≃ₜ X where
  toEquiv := Equiv.subtypeUnivEquiv h
  continuous_toFun := continuous_subtypeVal
  continuous_invFun := continuous_id.subtype_mk h

@[simp]
theorem subtypeUnivEquiv_toEquiv (h : ∀ x, p x) :
    (subtypeUnivEquiv h).toEquiv = Equiv.subtypeUnivEquiv h :=
  (rfl)

@[simp]
theorem subtypeUnivEquiv_apply (h : ∀ x, p x) (x : Subtype p) : subtypeUnivEquiv h x = x :=
  (rfl)

@[simp]
theorem subtypeUnivEquiv_symm_apply (h : ∀ x, p x) (x : X) :
    (subtypeUnivEquiv h).symm x = ⟨x, h x⟩ :=
  (rfl)

end Homeomorph

end
